/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptionPricingMSARJ.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Tactic

/-!
# Theorem 1.1: Geometric-Tail-Summed Log-Trapezoid Rough Kernel Lift

Pure-kernel Lean 4 formalization of **Theorem 1.1** for the Multi-Scale Affine Rough-Jump
(`MS-ARJ`) option pricing framework:

Given $H \in (0, 1/2)$, $\beta = 1/2 - H \in (0, 1/2)$, mode count $K \ge 2$, and log-grid
parameters $(s_0, h)$ with $h > 0$ (including $(u_{\min}, u_{\max})$ via `LiftGridSpec.ofBounds`
and the exact rational specifications `specK3`, `specK4`, `specK5`), the deterministic lift map
$H \mapsto \{(c_j(H), \lambda_j(H))\}_{j=0}^{K-1}$ defined by
$$c_0(H) = \frac{\sin(\pi\beta)}{\pi}\,\frac{h e^{\beta s_0}}{1 - e^{-\beta h}}, \qquad
  \lambda_0(H) = e^{s_0}\,\frac{1 - e^{-\beta h}}{1 - e^{-(\beta+1)h}},$$
$$c_j(H) = \frac{\sin(\pi\beta)}{\pi}\,h e^{\beta(s_0 + jh)}, \qquad
  \lambda_j(H) = e^{s_0 + jh} \qquad (j \ge 1),$$
with $K_H^{(K)}(t) = \sum_{j=0}^{K-1} c_j(H) e^{-\lambda_j(H) t}$ satisfies unconditionally:

1. **Exact geometric left-tail moment matching** (`liftWeight_zero_hasSum`,
   `liftWeight_mul_rate_zero_hasSum`) matching the 0th and 1st Laplace moments of the semi-infinite
   left tail $m \le 0$.
2. **Unconditional strict positivity & rate ordering** (`liftWeight_pos`, `liftRate_pos`,
   `liftRate_strictMono`, `kernelLift_pos`) for every $H \in (0, 1/2)$, $h > 0$, and $K \ge 1$.
3. **Strict complete monotonicity** (`iteratedDeriv_kernelLift`,
   `kernel_lift_completely_monotone_eq`, `kernel_lift_completely_monotone`):
   for every order $m \in \mathbb{N}$ and every $t \in \mathbb{R}$ (in particular $t > 0$),
   $(-1)^m \frac{d^m}{dt^m} K_H^{(K)}(t) = \sum_{j=0}^{K-1} c_j \lambda_j^m e^{-\lambda_j t} > 0$,
   proved directly via Mathlib `iteratedDeriv`.
4. **Exact continuous Heston boundary limit as $H \to (1/2)^-$** (`liftWeight_zero_tendsto_one`,
   `liftRate_zero_tendsto_zero`, `liftWeight_succ_tendsto_zero`, `kernel_lift_limit_half`,
   `kernel_lift_uniform_bound`, `kernel_lift_uniform_limit_half`):
   $c_0 \to 1$, $\lambda_0 \to 0$, $c_j \to 0$ ($j \ge 1$), and $K_H^{(K)}(t) \to 1$ both pointwise
   for every $t > 0$ and uniformly on every compact $[0, T]$.
5. **Euler reflection removable-pole cancellation** (`gamma_reflection_pole_cancel`) and
   **Exact $L^1([0,1])$ 3-way split inequality** (`exactKernel_head_integral`,
   `kernelLift_head_integral_exact`, `kernelLift_head_integral_le`,
   `kernel_lift_l1_three_way_split`, `kernel_lift_l1_three_way_closed_head`) with closed-form
   head integrals on $[0, \varepsilon]$.
-/

@[expose] public section

namespace OptionPricingMSARJ

open Filter Topology Finset MeasureTheory

/-! ### Core Definitions (primary lift definitions in `Defs.lean`) -/

/-- Convenience evaluation of `kernelLift` on a bundled `LiftGridSpec`. -/
noncomputable def kernelLiftSpec (spec : LiftGridSpec) (H t : ℝ) : ℝ :=
  kernelLift spec.K spec.s0 spec.h H t

/-! ### Basic Exponent & Positivity Lemmas -/

theorem betaOfH_pos {H : ℝ} (hH : H < 1 / 2) : 0 < betaOfH H := by
  unfold betaOfH
  linarith

theorem betaOfH_lt_half {H : ℝ} (hH : 0 < H) : betaOfH H < 1 / 2 := by
  unfold betaOfH
  linarith

theorem sin_pi_beta_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    0 < Real.sin (Real.pi * betaOfH H) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos Real.pi_pos (betaOfH_pos hH1)
  · have hb : betaOfH H < 1 := by linarith [betaOfH_lt_half hH0]
    nlinarith [Real.pi_pos]

/-- Strict positivity of every weight $c_j(H) > 0$ for all $H \in (0, 1/2)$ and $h > 0$. -/
theorem liftWeight_pos (s0 : ℝ) {h H : ℝ} (hh : 0 < h) (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (j : ℕ) : 0 < liftWeight s0 h H j := by
  have hβ : 0 < betaOfH H := betaOfH_pos hH1
  have hsin : 0 < Real.sin (Real.pi * betaOfH H) := sin_pi_beta_pos hH0 hH1
  have hpref : 0 < Real.sin (Real.pi * betaOfH H) / Real.pi := div_pos hsin Real.pi_pos
  cases j with
  | zero =>
      simp only [liftWeight]
      have hden : 0 < 1 - Real.exp (-(betaOfH H) * h) := by
        have hbh : 0 < betaOfH H * h := mul_pos hβ hh
        have hneg : -(betaOfH H) * h = -(betaOfH H * h) := by ring
        rw [hneg]
        exact one_sub_exp_neg_pos hbh
      exact mul_pos hpref (div_pos (mul_pos hh (Real.exp_pos _)) hden)
  | succ k =>
      simp only [liftWeight]
      exact mul_pos (mul_pos hpref hh) (Real.exp_pos _)

/-- Strict positivity of every mean-reversion rate $\lambda_j(H) > 0$ for all $H \in (0, 1/2)$
and $h > 0$. -/
theorem liftRate_pos (s0 : ℝ) {h H : ℝ} (hh : 0 < h) (hH1 : H < 1 / 2) (j : ℕ) :
    0 < liftRate s0 h H j := by
  have hβ : 0 < betaOfH H := betaOfH_pos hH1
  cases j with
  | zero =>
      simp only [liftRate]
      have hnum : 0 < 1 - Real.exp (-(betaOfH H) * h) := by
        have hneg : -(betaOfH H) * h = -(betaOfH H * h) := by ring
        rw [hneg]
        exact one_sub_exp_neg_pos (mul_pos hβ hh)
      have hden : 0 < 1 - Real.exp (-(betaOfH H + 1) * h) := by
        have hneg : -(betaOfH H + 1) * h = -((betaOfH H + 1) * h) := by ring
        rw [hneg]
        exact one_sub_exp_neg_pos (mul_pos (by linarith) hh)
      exact mul_pos (Real.exp_pos s0) (div_pos hnum hden)
  | succ k =>
      simp only [liftRate]
      exact Real.exp_pos _

/-- The collapsed slow-tail rate satisfies $\lambda_0(H) < e^{s_0}$ strictly. -/
theorem liftRate_zero_lt_exp_s0 (s0 : ℝ) {h H : ℝ} (hh : 0 < h) (hH1 : H < 1 / 2) :
    liftRate s0 h H 0 < Real.exp s0 := by
  have hβ : 0 < betaOfH H := betaOfH_pos hH1
  simp only [liftRate]
  have hden : 0 < 1 - Real.exp (-(betaOfH H + 1) * h) := by
    have hneg : -(betaOfH H + 1) * h = -((betaOfH H + 1) * h) := by ring
    rw [hneg]
    exact one_sub_exp_neg_pos (mul_pos (by linarith) hh)
  have hexp : Real.exp (-(betaOfH H + 1) * h) < Real.exp (-(betaOfH H) * h) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hfrac : (1 - Real.exp (-(betaOfH H) * h)) / (1 - Real.exp (-(betaOfH H + 1) * h)) < 1 := by
    rw [div_lt_one hden]
    linarith
  nlinarith [Real.exp_pos s0]

/-- Mean-reversion rates are strictly increasing: $\lambda_0 < \lambda_1 < \lambda_2 < \dots$. -/
theorem liftRate_strictMono (s0 : ℝ) {h H : ℝ} (hh : 0 < h) (hH1 : H < 1 / 2) :
    StrictMono (liftRate s0 h H) := by
  refine strictMono_nat_of_lt_succ (fun j => ?_)
  cases j with
  | zero =>
      calc
        liftRate s0 h H 0 < Real.exp s0 := liftRate_zero_lt_exp_s0 s0 hh hH1
        _ < Real.exp (s0 + ((1 : ℕ) : ℝ) * h) := by
            apply Real.exp_lt_exp.mpr
            simp only [Nat.cast_one, one_mul]
            linarith
        _ = liftRate s0 h H 1 := rfl
  | succ k =>
      simp only [liftRate]
      apply Real.exp_lt_exp.mpr
      push_cast
      nlinarith

/-- Strict positivity of the lifted kernel $K_H^{(K)}(t) > 0$ for all $K \ge 1$, $H \in (0, 1/2)$,
$h > 0$, and $t \in \mathbb{R}$. -/
theorem kernelLift_pos {K : ℕ} (hK : 1 ≤ K) (s0 : ℝ) {h H : ℝ}
    (hh : 0 < h) (hH0 : 0 < H) (hH1 : H < 1 / 2) (t : ℝ) :
    0 < kernelLift K s0 h H t := by
  unfold kernelLift
  have hnonempty : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos
    (fun j _ => mul_pos (liftWeight_pos s0 hh hH0 hH1 j.1) (Real.exp_pos _))
    hnonempty

/-- Strict positivity of `kernelLiftSpec` for any `LiftGridSpec` (including $K \ge 2$ with
endpoints $u_{\min} < u_{\max}$ and the exact rational specs `specK3`, `specK4`, `specK5`). -/
theorem kernelLiftSpec_pos (spec : LiftGridSpec) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (t : ℝ) : 0 < kernelLiftSpec spec H t :=
  kernelLift_pos (by have := spec.hK; omega) spec.s0 spec.hh hH0 hH1 t

/-- Upper bound $K_H^{(K)}(t) \le \sum_{j=0}^{K-1} c_j(H)$ for all $t \ge 0$. -/
theorem kernelLift_le_sum_weights (K : ℕ) (s0 : ℝ) {h H t : ℝ}
    (hh : 0 < h) (hH0 : 0 < H) (hH1 : H < 1 / 2) (ht : 0 ≤ t) :
    kernelLift K s0 h H t ≤ ∑ j : Fin K, liftWeight s0 h H j.1 := by
  unfold kernelLift
  apply Finset.sum_le_sum
  intro j _
  have hw : 0 < liftWeight s0 h H j.1 := liftWeight_pos s0 hh hH0 hH1 j.1
  have hr : 0 < liftRate s0 h H j.1 := liftRate_pos s0 hh hH1 j.1
  have hexp : Real.exp (-(liftRate s0 h H j.1) * t) ≤ 1 := by
    have hneg : -(liftRate s0 h H j.1) * t = -(liftRate s0 h H j.1 * t) := by ring
    rw [hneg]
    exact exp_neg_le_one (mul_nonneg hr.le ht)
  nlinarith

/-! ### Exact Geometric Left-Tail Summation & Moment-Matching Identities -/

/-- Exact 0th-moment geometric tail summation identity:
$c_0(H) = \sum_{n=0}^{\infty} \frac{\sin(\pi\beta)}{\pi} h e^{\beta(s_0 - n h)}$. -/
theorem liftWeight_zero_hasSum (s0 : ℝ) {h H : ℝ} (hh : 0 < h) (hH1 : H < 1 / 2) :
    HasSum
      (fun n : ℕ =>
        (Real.sin (Real.pi * betaOfH H) / Real.pi) * h *
          Real.exp (betaOfH H * (s0 - (n : ℝ) * h)))
      (liftWeight s0 h H 0) := by
  have hβ : 0 < betaOfH H := betaOfH_pos hH1
  set r : ℝ := Real.exp (-(betaOfH H) * h)
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt_one : r < 1 := by
    have hneg : -(betaOfH H) * h = -(betaOfH H * h) := by ring
    simpa only [r, hneg] using exp_neg_lt_one (mul_pos hβ hh)
  have hgeom : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ :=
    hasSum_geometric_of_lt_one hr_nonneg hr_lt_one
  set a : ℝ := (Real.sin (Real.pi * betaOfH H) / Real.pi) * h * Real.exp (betaOfH H * s0)
  have hval : a * (1 - r)⁻¹ = liftWeight s0 h H 0 := by
    simp only [a, r, liftWeight, div_eq_mul_inv]
    ring
  rw [← hval]
  refine (hgeom.mul_left a).congr_fun (fun n => ?_)
  have hexp : Real.exp (betaOfH H * s0) * r ^ n =
      Real.exp (betaOfH H * (s0 - (n : ℝ) * h)) := by
    rw [show r ^ n = Real.exp ((n : ℝ) * (-(betaOfH H) * h)) from (Real.exp_nat_mul _ n).symm,
        ← Real.exp_add]
    congr 1
    ring
  symm
  calc
    a * r ^ n = (Real.sin (Real.pi * betaOfH H) / Real.pi) * h *
        (Real.exp (betaOfH H * s0) * r ^ n) := by simp only [a]; ring
    _ = (Real.sin (Real.pi * betaOfH H) / Real.pi) * h *
        Real.exp (betaOfH H * (s0 - (n : ℝ) * h)) := by rw [hexp]

/-- Exact 1st-moment geometric tail summation identity:
$c_0(H) \lambda_0(H) = \sum_{n=0}^{\infty} w_{-n} x_{-n}$. -/
theorem liftWeight_mul_rate_zero_hasSum (s0 : ℝ) {h H : ℝ} (hh : 0 < h) (hH1 : H < 1 / 2) :
    HasSum
      (fun n : ℕ =>
        ((Real.sin (Real.pi * betaOfH H) / Real.pi) * h *
            Real.exp (betaOfH H * (s0 - (n : ℝ) * h))) *
          Real.exp (s0 - (n : ℝ) * h))
      (liftWeight s0 h H 0 * liftRate s0 h H 0) := by
  have hβ : 0 < betaOfH H := betaOfH_pos hH1
  set r : ℝ := Real.exp (-(betaOfH H + 1) * h)
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt_one : r < 1 := by
    have hneg : -(betaOfH H + 1) * h = -((betaOfH H + 1) * h) := by ring
    simpa only [r, hneg] using exp_neg_lt_one (mul_pos (by linarith) hh)
  have hgeom : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ :=
    hasSum_geometric_of_lt_one hr_nonneg hr_lt_one
  set a : ℝ :=
    (Real.sin (Real.pi * betaOfH H) / Real.pi) * h * Real.exp ((betaOfH H + 1) * s0)
  have hden0 : 1 - Real.exp (-(betaOfH H) * h) ≠ 0 := by
    have hneg : -(betaOfH H) * h = -(betaOfH H * h) := by ring
    rw [hneg]
    exact (one_sub_exp_neg_pos (mul_pos hβ hh)).ne'
  have hden1 : 1 - r ≠ 0 := by linarith
  have hval : a * (1 - r)⁻¹ = liftWeight s0 h H 0 * liftRate s0 h H 0 := by
    have hexp : Real.exp ((betaOfH H + 1) * s0) = Real.exp (betaOfH H * s0) * Real.exp s0 := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [a, liftWeight, liftRate, hexp]
    change (Real.sin (Real.pi * betaOfH H) / Real.pi) * h *
        (Real.exp (betaOfH H * s0) * Real.exp s0) * (1 - r)⁻¹ =
      (Real.sin (Real.pi * betaOfH H) / Real.pi) *
        (h * Real.exp (betaOfH H * s0) / (1 - Real.exp (-betaOfH H * h))) *
        (Real.exp s0 * ((1 - Real.exp (-betaOfH H * h)) / (1 - r)))
    have hden0' : 1 - Real.exp (-(betaOfH H * h)) ≠ 0 := by simpa [neg_mul] using hden0
    field_simp [hden0, hden0', hden1]
  rw [← hval]
  refine (hgeom.mul_left a).congr_fun (fun n => ?_)
  have hexp :
      Real.exp ((betaOfH H + 1) * s0) * r ^ n =
        Real.exp (betaOfH H * (s0 - (n : ℝ) * h)) * Real.exp (s0 - (n : ℝ) * h) := by
    rw [show r ^ n = Real.exp ((n : ℝ) * (-(betaOfH H + 1) * h)) from (Real.exp_nat_mul _ n).symm,
        ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  symm
  calc
    a * r ^ n = (Real.sin (Real.pi * betaOfH H) / Real.pi) * h *
        (Real.exp ((betaOfH H + 1) * s0) * r ^ n) := by simp only [a]; ring
    _ = ((Real.sin (Real.pi * betaOfH H) / Real.pi) * h *
          Real.exp (betaOfH H * (s0 - (n : ℝ) * h))) *
        Real.exp (s0 - (n : ℝ) * h) := by rw [hexp]; ring

/-! ### Strict Complete Monotonicity via Mathlib `iteratedDeriv` -/

/-- Exact $m$-th derivative of any finite exponential sum via `iteratedDeriv`. -/
theorem iteratedDeriv_exp_sum {ι : Type*} (s : Finset ι) (c lam : ι → ℝ) :
    ∀ m : ℕ,
      iteratedDeriv m (fun t : ℝ => ∑ j ∈ s, c j * Real.exp (-(lam j) * t)) =
        fun t : ℝ => ∑ j ∈ s, (-1 : ℝ) ^ m * (c j * (lam j) ^ m * Real.exp (-(lam j) * t))
  | 0 => by
      ext t
      simp [iteratedDeriv_zero]
  | m + 1 => by
      rw [iteratedDeriv_succ, iteratedDeriv_exp_sum s c lam m]
      ext t
      have hterm : ∀ j ∈ s,
          HasDerivAt
            (fun x : ℝ => (-1 : ℝ) ^ m * (c j * (lam j) ^ m * Real.exp (-(lam j) * x)))
            ((-1 : ℝ) ^ (m + 1) * (c j * (lam j) ^ (m + 1) * Real.exp (-(lam j) * t))) t := by
        intro j _
        have hlin : HasDerivAt (fun x : ℝ => -(lam j) * x) (-(lam j)) t := by
          simpa using (hasDerivAt_id t).const_mul (-(lam j))
        have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(lam j) * x))
            (Real.exp (-(lam j) * t) * (-(lam j))) t := hlin.exp
        have hmul := hexp.const_mul ((-1 : ℝ) ^ m * (c j * (lam j) ^ m))
        convert hmul using 1
        · ext x; ring
        · rw [pow_succ, pow_succ]; ring
      have hsum : HasDerivAt
          (fun x : ℝ => ∑ j ∈ s, (-1 : ℝ) ^ m * (c j * (lam j) ^ m * Real.exp (-(lam j) * x)))
          (∑ j ∈ s, (-1 : ℝ) ^ (m + 1) * (c j * (lam j) ^ (m + 1) * Real.exp (-(lam j) * t))) t :=
        HasDerivAt.fun_sum hterm
      exact hsum.deriv

/-- Closed-form $m$-th derivative of $K_H^{(K)}(t)$. -/
theorem iteratedDeriv_kernelLift (K : ℕ) (s0 h H : ℝ) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (kernelLift K s0 h H) t =
      ∑ j : Fin K,
        (-1 : ℝ) ^ m *
          (liftWeight s0 h H j.1 * (liftRate s0 h H j.1) ^ m *
            Real.exp (-(liftRate s0 h H j.1) * t)) := by
  have heq : kernelLift K s0 h H =
      fun x : ℝ => ∑ j : Fin K, liftWeight s0 h H j.1 * Real.exp (-(liftRate s0 h H j.1) * x) := rfl
  rw [heq]
  exact congr_fun (iteratedDeriv_exp_sum Finset.univ
    (fun j : Fin K => liftWeight s0 h H j.1)
    (fun j : Fin K => liftRate s0 h H j.1) m) t

/-- Exact alternating-sign identity for every order $m \in \mathbb{N}$:
$(-1)^m \frac{d^m}{dt^m} K_H^{(K)}(t) = \sum_{j=0}^{K-1} c_j \lambda_j^m e^{-\lambda_j t}$. -/
theorem kernel_lift_completely_monotone_eq (K : ℕ) (s0 h H : ℝ) (m : ℕ) (t : ℝ) :
    (-1 : ℝ) ^ m * iteratedDeriv m (kernelLift K s0 h H) t =
      ∑ j : Fin K,
        liftWeight s0 h H j.1 * (liftRate s0 h H j.1) ^ m *
          Real.exp (-(liftRate s0 h H j.1) * t) := by
  rw [iteratedDeriv_kernelLift, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m *
        (liftWeight s0 h H j.1 * liftRate s0 h H j.1 ^ m *
          Real.exp (-(liftRate s0 h H j.1) * t)))
        = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
            (liftWeight s0 h H j.1 * liftRate s0 h H j.1 ^ m *
              Real.exp (-(liftRate s0 h H j.1) * t)) := by ring
    _ = liftWeight s0 h H j.1 * liftRate s0 h H j.1 ^ m *
          Real.exp (-(liftRate s0 h H j.1) * t) := by rw [hsq, one_mul]

/-- **Theorem 1.1 (Strict Complete Monotonicity):** For every $K \ge 1$ (in particular $K \ge 2$),
$H \in (0, 1/2)$, $h > 0$, derivative order $m \in \mathbb{N}$, and $t \in \mathbb{R}$ (in
particular $t > 0$), $(-1)^m \frac{d^m}{dt^m} K_H^{(K)}(t) > 0$. -/
theorem kernel_lift_completely_monotone {K : ℕ} (hK : 1 ≤ K) (s0 : ℝ) {h H : ℝ}
    (hh : 0 < h) (hH0 : 0 < H) (hH1 : H < 1 / 2) (m : ℕ) (t : ℝ) :
    0 < (-1 : ℝ) ^ m * iteratedDeriv m (kernelLift K s0 h H) t := by
  rw [kernel_lift_completely_monotone_eq]
  have hnonempty : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine Finset.sum_pos (fun j _ => ?_) hnonempty
  have hw := liftWeight_pos s0 hh hH0 hH1 j.1
  have hr := liftRate_pos s0 hh hH1 j.1
  exact mul_pos (mul_pos hw (pow_pos hr m)) (Real.exp_pos _)

/-- Bundled strict complete monotonicity for any `LiftGridSpec` (covering `LiftGridSpec.ofBounds`
for $K \ge 2, u_{\min} < u_{\max}$ as well as `specK3`, `specK4`, `specK5`). -/
theorem kernel_lift_completely_monotone_spec (spec : LiftGridSpec) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (m : ℕ) (t : ℝ) :
    0 < (-1 : ℝ) ^ m * iteratedDeriv m (kernelLiftSpec spec H) t :=
  kernel_lift_completely_monotone (by have := spec.hK; omega) spec.s0 spec.hh hH0 hH1 m t

/-! ### Exact Continuous Heston Boundary Limit ($H \to (1/2)^-$) -/

theorem tendsto_betaOfH_zero_right :
    Tendsto betaOfH (𝓝[<] (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : ContinuousAt betaOfH (1 / 2 : ℝ) :=
      (continuous_const.sub continuous_id).continuousAt
    have hval : betaOfH (1 / 2 : ℝ) = 0 := by unfold betaOfH; norm_num
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with H hH
    exact betaOfH_pos hH

theorem tendsto_sin_pi_div_pi_mul :
    Tendsto (fun β : ℝ => Real.sin (Real.pi * β) / (Real.pi * β)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hderiv : HasDerivAt (fun x : ℝ => Real.sin (Real.pi * x)) Real.pi 0 := by
    have h1 : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul Real.pi
    have h2 := h1.sin
    simpa [Real.cos_zero] using h2
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : Tendsto (fun β : ℝ => (Real.sin (Real.pi * β) / β) / Real.pi)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / Real.pi)) := by
    refine Tendsto.div_const ?_ Real.pi
    refine (hslope.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β hβ
    simp [slope_def_field, Real.sin_zero, div_eq_mul_inv, mul_comm]
  rw [div_self hpi] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  field_simp [hpi, hβ0]

theorem tendsto_one_sub_exp_neg_div {h : ℝ} (hh : 0 < h) :
    Tendsto (fun β : ℝ => (1 - Real.exp (-β * h)) / (β * h)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hderiv : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x * h)) h 0 := by
    have hlin : HasDerivAt (fun x : ℝ => -x * h) (-h) 0 := by
      have := (hasDerivAt_id (0 : ℝ)).neg.mul_const h
      simpa using this
    have hexp := hlin.exp
    have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hexp
    convert hsub using 1
    simp [Real.exp_zero]
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  have hh0 : h ≠ 0 := hh.ne'
  have h1 : Tendsto (fun β : ℝ => ((1 - Real.exp (-β * h)) / β) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (h / h)) := by
    refine Tendsto.div_const ?_ h
    refine (hslope.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β hβ
    simp [slope_def_field, Real.exp_zero, div_eq_mul_inv, mul_comm]
  rw [div_self hh0] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  field_simp [hh0, hβ0]

/-- As $H \to (1/2)^-$, the collapsed geometric tail weight satisfies $c_0(H) \to 1$. -/
theorem liftWeight_zero_tendsto_one (s0 : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun H : ℝ => liftWeight s0 h H 0) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hsin := tendsto_sin_pi_div_pi_mul.comp tendsto_betaOfH_zero_right
  have hexp_den := (tendsto_one_sub_exp_neg_div hh).comp tendsto_betaOfH_zero_right
  have hexp_s0 : Tendsto (fun H : ℝ => Real.exp (betaOfH H * s0)) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hcont : Continuous (fun β : ℝ => Real.exp (β * s0)) :=
      Real.continuous_exp.comp (continuous_id.mul continuous_const)
    have h0 : Tendsto (fun β : ℝ => Real.exp (β * s0)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
    exact h0.comp tendsto_betaOfH_zero_right
  have hquot : Tendsto
      (fun H : ℝ =>
        (Real.sin (Real.pi * betaOfH H) / (Real.pi * betaOfH H)) /
          ((1 - Real.exp (-(betaOfH H) * h)) / (betaOfH H * h)) *
          Real.exp (betaOfH H * s0))
      (𝓝[<] (1 / 2 : ℝ)) (𝓝 (1 / 1 * 1)) :=
    (hsin.div hexp_den one_ne_zero).mul hexp_s0
  rw [div_one, mul_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with H hH
  have hβ : 0 < betaOfH H := betaOfH_pos hH
  have hβ0 : betaOfH H ≠ 0 := hβ.ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hh0 : h ≠ 0 := hh.ne'
  have hden0 : 1 - Real.exp (-(betaOfH H) * h) ≠ 0 := by
    have hneg : -(betaOfH H) * h = -(betaOfH H * h) := by ring
    rw [hneg]
    exact (one_sub_exp_neg_pos (mul_pos hβ hh)).ne'
  simp only [liftWeight]
  field_simp [hβ0, hpi0, hh0, hden0]

/-- As $H \to (1/2)^-$, the slow-tail rate satisfies $\lambda_0(H) \to 0$. -/
theorem liftRate_zero_tendsto_zero (s0 : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun H : ℝ => liftRate s0 h H 0) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hnum : Tendsto (fun β : ℝ => 1 - Real.exp (-β * h)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hcont : Continuous (fun β : ℝ => 1 - Real.exp (-β * h)) :=
      continuous_const.sub (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))
    have h0 : Tendsto (fun β : ℝ => 1 - Real.exp (-β * h))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 - Real.exp (-0 * h))) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using h0
  have hden : Tendsto (fun β : ℝ => 1 - Real.exp (-(β + 1) * h))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 - Real.exp (-h))) := by
    have hcont : Continuous (fun β : ℝ => 1 - Real.exp (-(β + 1) * h)) :=
      continuous_const.sub
        (Real.continuous_exp.comp (((continuous_id.add continuous_const).neg).mul continuous_const))
    have h0 : Tendsto (fun β : ℝ => 1 - Real.exp (-(β + 1) * h))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 - Real.exp (-(0 + 1) * h))) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using h0
  have hden_ne : 1 - Real.exp (-h) ≠ 0 := (one_sub_exp_neg_pos hh).ne'
  have hlim : Tendsto
      (fun β : ℝ => Real.exp s0 * ((1 - Real.exp (-β * h)) / (1 - Real.exp (-(β + 1) * h))))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp s0 * (0 / (1 - Real.exp (-h))))) :=
    tendsto_const_nhds.mul (hnum.div hden hden_ne)
  rw [zero_div, mul_zero] at hlim
  exact hlim.comp tendsto_betaOfH_zero_right

/-- As $H \to (1/2)^-$, every interior weight vanishes: $c_j(H) \to 0$ for all $j \ge 1$. -/
theorem liftWeight_succ_tendsto_zero (s0 h : ℝ) (j : ℕ) :
    Tendsto (fun H : ℝ => liftWeight s0 h H (j + 1)) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hcont : Continuous (fun β : ℝ =>
      (Real.sin (Real.pi * β) / Real.pi) * h *
        Real.exp (β * (s0 + ((j + 1 : ℕ) : ℝ) * h))) := by
    fun_prop
  have h0 : Tendsto
      (fun β : ℝ =>
        (Real.sin (Real.pi * β) / Real.pi) * h *
          Real.exp (β * (s0 + ((j + 1 : ℕ) : ℝ) * h)))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.sin (Real.pi * 0) / Real.pi) * h *
        Real.exp (0 * (s0 + ((j + 1 : ℕ) : ℝ) * h)))) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hval : (Real.sin (Real.pi * 0) / Real.pi) * h *
      Real.exp (0 * (s0 + ((j + 1 : ℕ) : ℝ) * h)) = 0 := by simp
  rw [hval] at h0
  exact h0.comp tendsto_betaOfH_zero_right

/-- **Theorem 1.1 (Pointwise Continuous Heston Boundary Limit):** For every $K \ge 1$
(in particular $K \ge 2$), $h > 0$, and every $t \in \mathbb{R}$ (in particular $t > 0$),
$\lim_{H \to (1/2)^-} K_H^{(K)}(t) = 1 = K_{1/2}(t)$. -/
theorem kernel_lift_limit_half {K : ℕ} (hK : 1 ≤ K) (s0 : ℝ) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    Tendsto (fun H : ℝ => kernelLift K s0 h H t) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (1 : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  have hsplit : ∀ H : ℝ,
      kernelLift (m + 1) s0 h H t =
        liftWeight s0 h H 0 * Real.exp (-(liftRate s0 h H 0) * t) +
          ∑ j : Fin m,
            liftWeight s0 h H (j.1 + 1) * Real.exp (-(liftRate s0 h H (j.1 + 1)) * t) := by
    intro H
    unfold kernelLift
    rw [Fin.sum_univ_succ]
    rfl
  simp_rw [hsplit]
  have harg : Tendsto (fun H : ℝ => -(liftRate s0 h H 0) * t)
      (𝓝[<] (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using ((liftRate_zero_tendsto_zero s0 hh).neg).mul_const t
  have h0_exp : Tendsto (fun H : ℝ => Real.exp (-(liftRate s0 h H 0) * t))
      (𝓝[<] (1 / 2 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hcomp := (Real.continuous_exp.tendsto 0).comp harg
    rw [Real.exp_zero] at hcomp
    exact hcomp
  have h0 : Tendsto (fun H : ℝ => liftWeight s0 h H 0 * Real.exp (-(liftRate s0 h H 0) * t))
      (𝓝[<] (1 / 2 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using (liftWeight_zero_tendsto_one s0 hh).mul h0_exp
  have htail : Tendsto
      (fun H : ℝ =>
        ∑ j : Fin m,
          liftWeight s0 h H (j.1 + 1) * Real.exp (-(liftRate s0 h H (j.1 + 1)) * t))
      (𝓝[<] (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin m)) (fun j _ =>
      (liftWeight_succ_tendsto_zero s0 h j.1).mul_const
        (Real.exp (-(Real.exp (s0 + ((j.1 + 1 : ℕ) : ℝ) * h)) * t)))
    simpa [liftRate] using hsum
  simpa using h0.add htail

/-- Explicit uniform envelope on $[0, T]$ for Theorem 1.1:
$|K_H^{(K)}(t) - 1| \le |c_0 - 1| + c_0 (1 - e^{-\lambda_0 T}) + \sum_{j=1}^{K-1} c_j$. -/
theorem kernel_lift_uniform_bound {K : ℕ} (hK : 1 ≤ K) (s0 : ℝ) {h H T t : ℝ}
    (hh : 0 < h) (hH0 : 0 < H) (hH1 : H < 1 / 2) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    |kernelLift K s0 h H t - 1| ≤
      |liftWeight s0 h H 0 - 1| +
        liftWeight s0 h H 0 * (1 - Real.exp (-(liftRate s0 h H 0) * T)) +
        ∑ j : Fin (K - 1), liftWeight s0 h H (j.1 + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  change |kernelLift (m + 1) s0 h H t - 1| ≤
      |liftWeight s0 h H 0 - 1| +
        liftWeight s0 h H 0 * (1 - Real.exp (-(liftRate s0 h H 0) * T)) +
        ∑ j : Fin m, liftWeight s0 h H (j.1 + 1)
  have hsplit :
      kernelLift (m + 1) s0 h H t - 1 =
        (liftWeight s0 h H 0 - 1) -
          liftWeight s0 h H 0 * (1 - Real.exp (-(liftRate s0 h H 0) * t)) +
          ∑ j : Fin m,
            liftWeight s0 h H (j.1 + 1) * Real.exp (-(liftRate s0 h H (j.1 + 1)) * t) := by
    unfold kernelLift
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    ring
  rw [hsplit]
  have hc0 : 0 < liftWeight s0 h H 0 := liftWeight_pos s0 hh hH0 hH1 0
  have hl0 : 0 < liftRate s0 h H 0 := liftRate_pos s0 hh hH1 0
  have hexp_t : Real.exp (-(liftRate s0 h H 0) * t) ≤ 1 := by
    have hneg : -(liftRate s0 h H 0) * t = -(liftRate s0 h H 0 * t) := by ring
    rw [hneg]
    exact exp_neg_le_one (mul_nonneg hl0.le ht0)
  have hexp_mono : Real.exp (-(liftRate s0 h H 0) * T) ≤ Real.exp (-(liftRate s0 h H 0) * t) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hmid_nn : 0 ≤ liftWeight s0 h H 0 * (1 - Real.exp (-(liftRate s0 h H 0) * t)) :=
    mul_nonneg hc0.le (by linarith)
  have hmid_le :
      liftWeight s0 h H 0 * (1 - Real.exp (-(liftRate s0 h H 0) * t)) ≤
        liftWeight s0 h H 0 * (1 - Real.exp (-(liftRate s0 h H 0) * T)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0.le
  have htail_nn :
      0 ≤ ∑ j : Fin m,
        liftWeight s0 h H (j.1 + 1) * Real.exp (-(liftRate s0 h H (j.1 + 1)) * t) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (liftWeight_pos s0 hh hH0 hH1 _).le (Real.exp_pos _).le)
  have htail_le :
      ∑ j : Fin m,
        liftWeight s0 h H (j.1 + 1) * Real.exp (-(liftRate s0 h H (j.1 + 1)) * t) ≤
      ∑ j : Fin m, liftWeight s0 h H (j.1 + 1) := by
    apply Finset.sum_le_sum
    intro j _
    have hw := liftWeight_pos s0 hh hH0 hH1 (j.1 + 1)
    have hr := liftRate_pos s0 hh hH1 (j.1 + 1)
    have he : Real.exp (-(liftRate s0 h H (j.1 + 1)) * t) ≤ 1 := by
      have hneg : -(liftRate s0 h H (j.1 + 1)) * t = -(liftRate s0 h H (j.1 + 1) * t) := by ring
      rw [hneg]
      exact exp_neg_le_one (mul_nonneg hr.le ht0)
    nlinarith
  have htri1 := abs_add_le
    ((liftWeight s0 h H 0 - 1) -
      liftWeight s0 h H 0 * (1 - Real.exp (-(liftRate s0 h H 0) * t)))
    (∑ j : Fin m, liftWeight s0 h H (j.1 + 1) * Real.exp (-(liftRate s0 h H (j.1 + 1)) * t))
  have htri2 := abs_sub (liftWeight s0 h H 0 - 1)
    (liftWeight s0 h H 0 * (1 - Real.exp (-(liftRate s0 h H 0) * t)))
  rw [abs_of_nonneg hmid_nn] at htri2
  rw [abs_of_nonneg htail_nn] at htri1
  linarith

/-- **Theorem 1.1 (Uniform Continuous Heston Boundary Limit on $[0, T]$):**
$K_H^{(K)} \to 1$ uniformly on $[0, T]$ as $H \to (1/2)^-$ for every $T \ge 0$. -/
theorem kernel_lift_uniform_limit_half {K : ℕ} (hK : 1 ≤ K) (s0 : ℝ) {h T : ℝ}
    (hh : 0 < h) :
    TendstoUniformlyOn (fun H t => kernelLift K s0 h H t) (fun _ => (1 : ℝ))
      (𝓝[<] (1 / 2 : ℝ)) (Set.Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let env : ℝ → ℝ := fun H =>
    |liftWeight s0 h H 0 - 1| +
      liftWeight s0 h H 0 * (1 - Real.exp (-(liftRate s0 h H 0) * T)) +
      ∑ j : Fin (K - 1), liftWeight s0 h H (j.1 + 1)
  have henv : Tendsto env (𝓝[<] (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun H => |liftWeight s0 h H 0 - 1|) (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) := by
      simpa using ((liftWeight_zero_tendsto_one s0 hh).sub_const (1 : ℝ)).abs
    have h2 : Tendsto (fun H => liftWeight s0 h H 0 * (1 - Real.exp (-(liftRate s0 h H 0) * T)))
        (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) := by
      have harg : Tendsto (fun H : ℝ => -(liftRate s0 h H 0) * T)
          (𝓝[<] (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using ((liftRate_zero_tendsto_zero s0 hh).neg).mul_const T
      have hexp0 : Tendsto (fun H : ℝ => Real.exp (-(liftRate s0 h H 0) * T))
          (𝓝[<] (1 / 2 : ℝ)) (𝓝 (1 : ℝ)) := by
        have hcomp := (Real.continuous_exp.tendsto 0).comp harg
        rw [Real.exp_zero] at hcomp
        exact hcomp
      have hexp : Tendsto (fun H => 1 - Real.exp (-(liftRate s0 h H 0) * T))
          (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).sub hexp0
        simpa using this
      simpa using (liftWeight_zero_tendsto_one s0 hh).mul hexp
    have h3 : Tendsto (fun H => ∑ j : Fin (K - 1), liftWeight s0 h H (j.1 + 1))
        (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.univ : Finset (Fin (K - 1)))
        (fun j _ => liftWeight_succ_tendsto_zero s0 h j.1)
    simpa [env] using (h1.add h2).add h3
  have hev_env : ∀ᶠ H in 𝓝[<] (1 / 2 : ℝ), env H < ε :=
    henv.eventually (gt_mem_nhds hε)
  have hev_pos : ∀ᶠ H in 𝓝[<] (1 / 2 : ℝ), 0 < H :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hev_env, hev_pos, self_mem_nhdsWithin] with H hEnv hH0 hH1 t ht
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (kernel_lift_uniform_bound hK s0 hh hH0 hH1 ht.1 ht.2) hEnv

/-! ### Exact Fractional Kernel Properties, Euler Reflection, & $L^1([0,1])$ 3-Way Split -/

theorem exactKernel_eq_beta (H t : ℝ) :
    exactKernel H t = t ^ (-(betaOfH H)) / Real.Gamma (1 - betaOfH H) := by
  unfold exactKernel betaOfH
  congr 1 <;> congr 1 <;> ring

theorem exactKernel_pos {H t : ℝ} (hH0 : 0 < H) (ht : 0 < t) :
    0 < exactKernel H t := by
  unfold exactKernel
  exact div_pos (Real.rpow_pos_of_pos ht _) (Real.Gamma_pos_of_pos (by linarith))

theorem exactKernel_nonneg {H t : ℝ} (hH0 : 0 < H) (ht : 0 ≤ t) :
    0 ≤ exactKernel H t := by
  unfold exactKernel
  exact div_nonneg (Real.rpow_nonneg ht _) (Real.Gamma_pos_of_pos (by linarith)).le

/-- Exact Euler reflection removable-pole cancellation identity:
$\Gamma(1 - \beta) \frac{\sin(\pi\beta)}{\pi} = \frac{\beta}{\Gamma(\beta + 1)}$
for $\beta \in (0, 1)$. -/
theorem gamma_reflection_pole_cancel {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Real.Gamma (1 - β) * (Real.sin (Real.pi * β) / Real.pi) = β / Real.Gamma (β + 1) := by
  have href := Real.Gamma_mul_Gamma_one_sub β
  have hsin : Real.sin (Real.pi * β) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hβ0) (by nlinarith [Real.pi_pos])).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hgβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ0).ne'
  have hg1 : Real.Gamma (1 - β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsin_div : Real.sin (Real.pi * β) / Real.pi = 1 / (Real.Gamma β * Real.Gamma (1 - β)) := by
    rw [href, one_div_div]
  rw [hsin_div, Real.Gamma_add_one hβ0.ne']
  field_simp [hβ0.ne', hgβ, hg1]

theorem exactKernel_intervalIntegrable {H a b : ℝ} (hH0 : 0 < H) :
    IntervalIntegrable (exactKernel H) volume a b := by
  unfold exactKernel
  have hlt : (-1 : ℝ) < H - 1 / 2 := by linarith
  exact (intervalIntegral.intervalIntegrable_rpow' hlt).div_const (Real.Gamma (H + 1 / 2))

theorem kernelLift_continuous (K : ℕ) (s0 h H : ℝ) :
    Continuous (kernelLift K s0 h H) := by
  unfold kernelLift
  refine continuous_finsetSum Finset.univ (fun j _ => ?_)
  fun_prop

theorem kernelLift_intervalIntegrable (K : ℕ) (s0 h H a b : ℝ) :
    IntervalIntegrable (kernelLift K s0 h H) volume a b :=
  (kernelLift_continuous K s0 h H).intervalIntegrable a b

theorem kernel_diff_abs_intervalIntegrable (K : ℕ) (s0 h : ℝ) {H : ℝ} (hH0 : 0 < H) (a b : ℝ) :
    IntervalIntegrable (fun t => |kernelLift K s0 h H t - exactKernel H t|) volume a b :=
  ((kernelLift_intervalIntegrable K s0 h H a b).sub (exactKernel_intervalIntegrable hH0)).abs

/-- Exact closed-form head integral of the fractional Volterra kernel on $[0, \varepsilon]$:
$\int_0^\varepsilon K_H(t)\,dt = \frac{\varepsilon^{1-\beta}}{\Gamma(2 - \beta)}$. -/
theorem exactKernel_head_integral {H ε : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    ∫ t in (0 : ℝ)..ε, exactKernel H t =
      ε ^ (1 - betaOfH H) / Real.Gamma (2 - betaOfH H) := by
  unfold exactKernel
  rw [intervalIntegral.integral_div]
  have hlt : (-1 : ℝ) < H - 1 / 2 := by linarith
  rw [integral_rpow (Or.inl hlt)]
  have hexp : H - 1 / 2 + 1 = 1 - betaOfH H := by unfold betaOfH; ring
  have hpos : 0 < 1 - betaOfH H := by unfold betaOfH; linarith
  rw [hexp, Real.zero_rpow hpos.ne', sub_zero]
  have hgam : Real.Gamma (2 - betaOfH H) = (1 - betaOfH H) * Real.Gamma (H + 1 / 2) := by
    have h2 : 2 - betaOfH H = (H + 1 / 2) + 1 := by unfold betaOfH; ring
    have h1 : H + 1 / 2 = 1 - betaOfH H := by unfold betaOfH; ring
    rw [h2, Real.Gamma_add_one (by linarith), h1]
  rw [hgam, div_div]

/-- Exact closed-form head integral of the lifted kernel on $[0, \varepsilon]$:
$\int_0^\varepsilon K_H^{(K)}(t)\,dt = \sum_{j=0}^{K-1} \frac{c_j}{\lambda_j}(1 - e^{-\lambda_j \varepsilon})$. -/
theorem kernelLift_head_integral_exact (K : ℕ) (s0 : ℝ) {h H : ℝ}
    (hh : 0 < h) (hH1 : H < 1 / 2) (ε : ℝ) :
    ∫ t in (0 : ℝ)..ε, kernelLift K s0 h H t =
      ∑ j : Fin K,
        (liftWeight s0 h H j.1 / liftRate s0 h H j.1) *
          (1 - Real.exp (-(liftRate s0 h H j.1) * ε)) := by
  unfold kernelLift
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    have hr : 0 < liftRate s0 h H j.1 := liftRate_pos s0 hh hH1 j.1
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) ε,
        HasDerivAt
          (fun x : ℝ => -(liftWeight s0 h H j.1 / liftRate s0 h H j.1) *
            Real.exp (-(liftRate s0 h H j.1) * x))
          (liftWeight s0 h H j.1 * Real.exp (-(liftRate s0 h H j.1) * t)) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ => -(liftRate s0 h H j.1) * x)
          (-(liftRate s0 h H j.1)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(liftRate s0 h H j.1))
      have hmul := hlin.exp.const_mul (-(liftWeight s0 h H j.1 / liftRate s0 h H j.1))
      convert hmul using 1
      field_simp [hr.ne']
    have hint : IntervalIntegrable
        (fun x : ℝ => liftWeight s0 h H j.1 * Real.exp (-(liftRate s0 h H j.1) * x)) volume 0 ε :=
      (by fun_prop : Continuous _).intervalIntegrable 0 ε
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [mul_zero, Real.exp_zero, mul_one]
    ring
  · intro j _
    exact (by fun_prop : Continuous _).intervalIntegrable 0 ε

/-- Closed-form linear upper bound on the lifted kernel head integral:
$\int_0^\varepsilon K_H^{(K)}(t)\,dt \le \varepsilon \sum_{j=0}^{K-1} c_j(H)$ for $\varepsilon \ge 0$. -/
theorem kernelLift_head_integral_le (K : ℕ) (s0 : ℝ) {h H ε : ℝ}
    (hh : 0 < h) (hH0 : 0 < H) (hH1 : H < 1 / 2) (hε : 0 ≤ ε) :
    ∫ t in (0 : ℝ)..ε, kernelLift K s0 h H t ≤
      ε * ∑ j : Fin K, liftWeight s0 h H j.1 := by
  have hle :
      ∫ t in (0 : ℝ)..ε, kernelLift K s0 h H t ≤
        ∫ _ in (0 : ℝ)..ε, ∑ j : Fin K, liftWeight s0 h H j.1 := by
    refine intervalIntegral.integral_mono_on hε
      (kernelLift_intervalIntegrable K s0 h H 0 ε)
      intervalIntegrable_const (fun t ht => ?_)
    exact kernelLift_le_sum_weights K s0 hh hH0 hH1 ht.1
  simpa [intervalIntegral.integral_const, smul_eq_mul] using hle

/-- **Theorem 1.1 (Exact 3-Way $L^1([0,1])$ Decomposition Inequality):**
For $0 \le \varepsilon \le t_0 \le 1$,
$$\int_0^1 |K_H^{(K)} - K_H| \le \int_0^\varepsilon K_H + \int_0^\varepsilon K_H^{(K)}
  + \int_\varepsilon^{t_0} |K_H^{(K)} - K_H| + \int_{t_0}^1 |K_H^{(K)} - K_H|.$$ -/
theorem kernel_lift_l1_three_way_split (K : ℕ) (s0 : ℝ) {h H ε t₀ : ℝ}
    (hh : 0 < h) (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hε0 : 0 ≤ ε) (_hεt : ε ≤ t₀) (_ht1 : t₀ ≤ 1) :
    ∫ t in (0 : ℝ)..1, |kernelLift K s0 h H t - exactKernel H t| ≤
      (∫ t in (0 : ℝ)..ε, exactKernel H t) +
        (∫ t in (0 : ℝ)..ε, kernelLift K s0 h H t) +
        (∫ t in ε..t₀, |kernelLift K s0 h H t - exactKernel H t|) +
        (∫ t in t₀..1, |kernelLift K s0 h H t - exactKernel H t|) := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (kernel_diff_abs_intervalIntegrable K s0 h hH0 0 ε)
    (kernel_diff_abs_intervalIntegrable K s0 h hH0 ε t₀)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (kernel_diff_abs_intervalIntegrable K s0 h hH0 0 t₀)
    (kernel_diff_abs_intervalIntegrable K s0 h hH0 t₀ 1)
  have hsplit :
      ∫ t in (0 : ℝ)..1, |kernelLift K s0 h H t - exactKernel H t| =
        (∫ t in (0 : ℝ)..ε, |kernelLift K s0 h H t - exactKernel H t|) +
          (∫ t in ε..t₀, |kernelLift K s0 h H t - exactKernel H t|) +
          (∫ t in t₀..1, |kernelLift K s0 h H t - exactKernel H t|) := by
    rw [← h2, ← h1]
  rw [hsplit]
  have hhead :
      ∫ t in (0 : ℝ)..ε, |kernelLift K s0 h H t - exactKernel H t| ≤
        (∫ t in (0 : ℝ)..ε, exactKernel H t) + (∫ t in (0 : ℝ)..ε, kernelLift K s0 h H t) := by
    rw [← intervalIntegral.integral_add (exactKernel_intervalIntegrable hH0)
      (kernelLift_intervalIntegrable K s0 h H 0 ε)]
    refine intervalIntegral.integral_mono_on hε0
      (kernel_diff_abs_intervalIntegrable K s0 h hH0 0 ε)
      ((exactKernel_intervalIntegrable hH0).add (kernelLift_intervalIntegrable K s0 h H 0 ε))
      (fun t ht => ?_)
    have hK_nn : 0 ≤ exactKernel H t := exactKernel_nonneg hH0 ht.1
    have hL_nn : 0 ≤ kernelLift K s0 h H t := by
      unfold kernelLift
      exact Finset.sum_nonneg (fun j _ =>
        mul_nonneg (liftWeight_pos s0 hh hH0 hH1 j.1).le (Real.exp_pos _).le)
    rw [abs_le]
    constructor <;> linarith
  linarith

/-- **Theorem 1.1 (Closed-Form 3-Way $L^1([0,1])$ Bound):** Combines the 3-way split with the
exact closed-form singularity cap $\frac{\varepsilon^{1-\beta}}{\Gamma(2 - \beta)}$ and the
lifted-kernel cap $\varepsilon \sum_{j=0}^{K-1} c_j(H)$. -/
theorem kernel_lift_l1_three_way_closed_head (K : ℕ) (s0 : ℝ) {h H ε t₀ : ℝ}
    (hh : 0 < h) (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hε0 : 0 ≤ ε) (hεt : ε ≤ t₀) (ht1 : t₀ ≤ 1) :
    ∫ t in (0 : ℝ)..1, |kernelLift K s0 h H t - exactKernel H t| ≤
      ε ^ (1 - betaOfH H) / Real.Gamma (2 - betaOfH H) +
        ε * (∑ j : Fin K, liftWeight s0 h H j.1) +
        (∫ t in ε..t₀, |kernelLift K s0 h H t - exactKernel H t|) +
        (∫ t in t₀..1, |kernelLift K s0 h H t - exactKernel H t|) := by
  have h3 := kernel_lift_l1_three_way_split K s0 hh hH0 hH1 hε0 hεt ht1
  rw [exactKernel_head_integral hH0 hH1] at h3
  have hL := kernelLift_head_integral_le K s0 hh hH0 hH1 hε0
  linarith

end OptionPricingMSARJ
