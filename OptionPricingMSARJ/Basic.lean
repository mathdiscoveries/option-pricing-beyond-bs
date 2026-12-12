/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptionPricingMSARJ.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Foundational Real/Complex Helpers & Grid Specifications for `OptionPricingMSARJ`

Provides reusable pure-kernel building blocks shared across the four theorem modules of
Multi-Scale Affine Rough-Jump (`MS-ARJ`) option pricing and minimum-variance hedging:

- Elementary strict inequalities for `Real.exp` used in kernel-lift positivity/monotonicity
  and IET weight positivity & A-stability.
- Exact exponential-integrator basis functions `phi1` and `phi2`
  ($\varphi_1(z) = (1 - e^{-z})/z$, $\varphi_2(z) = (z - 1 + e^{-z})/z^2$, extended continuously
  to $\varphi_1(0) = 1$, $\varphi_2(0) = 1/2$): $0 < \varphi_2(z) < \varphi_1(z)$ for all $z \in \mathbb{R}$,
  and for $z \ge 0$ (domain proved below) $0 < \varphi_1(z) - \varphi_2(z) \le \varphi_2(z)$ (strict for $z > 0$).
- Exact closed-form complex principal square root `principalSqrtPosRe` with $\operatorname{Re} \ge 0$,
  used in the Citardauq scalar-quadratic IET step and the CIR fast-shock formula.
- Parameter-free kernel-lift rational log-grid specifications (`LiftGridSpec`, `specK3`, `specK4`,
  `specK5`, and `LiftGridSpec.ofBounds` for $(u_{\min}, u_{\max})$).
-/

@[expose] public section

namespace OptionPricingMSARJ

/-! ### Elementary Exponential Inequalities -/

theorem exp_neg_lt_one {x : ℝ} (hx : 0 < x) : Real.exp (-x) < 1 := by
  rw [Real.exp_lt_one_iff]
  linarith

theorem exp_neg_le_one {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  linarith

theorem one_sub_exp_neg_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-x) := by
  linarith [exp_neg_lt_one hx]

theorem one_sub_exp_neg_lt_self {x : ℝ} (hx : 0 < x) : 1 - Real.exp (-x) < x := by
  have h := Real.add_one_lt_exp (show (-x : ℝ) ≠ 0 by linarith)
  linarith

theorem one_add_mul_exp_neg_lt_one {x : ℝ} (hx : 0 < x) :
    (1 + x) * Real.exp (-x) < 1 := by
  have h1 : 1 + x < Real.exp x := by
    have := Real.add_one_lt_exp hx.ne'
    linarith
  have hpos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  calc
    (1 + x) * Real.exp (-x) < Real.exp x * Real.exp (-x) :=
      mul_lt_mul_of_pos_right h1 hpos
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem exp_neg_quad_aux_pos {x : ℝ} (hx : 0 < x) :
    0 < (x - 2) * Real.exp x + (x + 2) := by
  let g : ℝ → ℝ := fun t => (t - 1) * Real.exp t + 1
  let f : ℝ → ℝ := fun t => (t - 2) * Real.exp t + (t + 2)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * Real.exp t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have h2 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have h3 := (h1.mul h2).add_const (1 : ℝ)
    convert h3 using 1
    ring
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (g t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s - 2) 1 t := (hasDerivAt_id t).sub_const 2
    have h2 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have h3 : HasDerivAt (fun s : ℝ => s + 2) 1 t := (hasDerivAt_id t).add_const 2
    have h4 := (h1.mul h2).add h3
    convert h4 using 1
    simp only [g]
    ring
  have hg_mono : StrictMonoOn g (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hg_deriv t).deriv]
      exact mul_pos ht (Real.exp_pos t)
  have hg_pos : ∀ t : ℝ, 0 < t → 0 < g t := by
    intro t ht
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]
    exact hg_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) (le_of_lt ht) ht
  have hf_mono : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hf_deriv t).deriv]
      exact hg_pos t ht
  have hf0 : f 0 = 0 := by simp [f]
  change 0 < f x
  rw [← hf0]
  exact hf_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) (le_of_lt hx) hx

theorem two_mul_exp_neg_aux_pos {x : ℝ} (hx : 0 < x) :
    0 < (x - 2) + (x + 2) * Real.exp (-x) := by
  have h1 := exp_neg_quad_aux_pos hx
  have hpos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have h2 := mul_pos h1 hpos
  have hmul : ((x - 2) * Real.exp x + (x + 2)) * Real.exp (-x) =
      (x - 2) + (x + 2) * Real.exp (-x) := by
    calc
      ((x - 2) * Real.exp x + (x + 2)) * Real.exp (-x)
          = (x - 2) * (Real.exp x * Real.exp (-x)) + (x + 2) * Real.exp (-x) := by ring
      _ = (x - 2) * 1 + (x + 2) * Real.exp (-x) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ = (x - 2) + (x + 2) * Real.exp (-x) := by ring
  linarith

/-! ### Exponential-Integrator Basis Functions `phi1` and `phi2` (defined in `Defs.lean`) -/

@[simp]
theorem phi1_zero : phi1 0 = 1 := by
  simp [phi1]

@[simp]
theorem phi2_zero : phi2 0 = 1 / 2 := by
  simp [phi2]

theorem exp_neg_add_mul_phi1 (z : ℝ) : Real.exp (-z) + z * phi1 z = 1 := by
  by_cases hz : z = 0
  · subst hz; simp [phi1]
  · simp only [phi1, hz, ↓reduceIte]
    field_simp [hz]
    ring

theorem phi1_pos {z : ℝ} (hz : 0 ≤ z) : 0 < phi1 z := by
  rcases eq_or_lt_of_le hz with rfl | hpos
  · norm_num [phi1]
  · simp only [phi1, hpos.ne', ↓reduceIte]
    exact div_pos (one_sub_exp_neg_pos hpos) hpos

theorem phi2_pos {z : ℝ} (hz : 0 ≤ z) : 0 < phi2 z := by
  rcases eq_or_lt_of_le hz with rfl | hpos
  · norm_num [phi2]
  · simp only [phi2, hpos.ne', ↓reduceIte]
    have hnum : 0 < z - 1 + Real.exp (-z) := by
      linarith [one_sub_exp_neg_lt_self hpos]
    exact div_pos hnum (sq_pos_of_pos hpos)

theorem phi1_sub_phi2_pos {z : ℝ} (hz : 0 ≤ z) : 0 < phi1 z - phi2 z := by
  rcases eq_or_lt_of_le hz with rfl | hpos
  · norm_num [phi1, phi2]
  · simp only [phi1, phi2, hpos.ne', ↓reduceIte]
    have hdiff :
        (1 - Real.exp (-z)) / z - (z - 1 + Real.exp (-z)) / z ^ 2 =
          (1 - (1 + z) * Real.exp (-z)) / z ^ 2 := by
      field_simp [hpos.ne']
      ring
    rw [hdiff]
    have hnum : 0 < 1 - (1 + z) * Real.exp (-z) := by
      linarith [one_add_mul_exp_neg_lt_one hpos]
    exact div_pos hnum (sq_pos_of_pos hpos)

theorem phi2_lt_phi1 {z : ℝ} (hz : 0 ≤ z) : phi2 z < phi1 z := by
  linarith [phi1_sub_phi2_pos hz]

theorem phi1_sub_phi2_lt_phi2 {z : ℝ} (hz : 0 < z) : phi1 z - phi2 z < phi2 z := by
  simp only [phi1, phi2, hz.ne', ↓reduceIte]
  have hdiff :
      (z - 1 + Real.exp (-z)) / z ^ 2 -
          ((1 - Real.exp (-z)) / z - (z - 1 + Real.exp (-z)) / z ^ 2) =
        ((z - 2) + (z + 2) * Real.exp (-z)) / z ^ 2 := by
    field_simp [hz.ne']
    ring
  have hpos : 0 < ((z - 2) + (z + 2) * Real.exp (-z)) / z ^ 2 :=
    div_pos (two_mul_exp_neg_aux_pos hz) (sq_pos_of_pos hz)
  linarith

theorem phi1_sub_phi2_le_phi2 {z : ℝ} (hz : 0 ≤ z) : phi1 z - phi2 z ≤ phi2 z := by
  rcases eq_or_lt_of_le hz with rfl | hpos
  · norm_num [phi1, phi2]
  · exact le_of_lt (phi1_sub_phi2_lt_phi2 hpos)

theorem phi2_le_half {z : ℝ} (hz : 0 ≤ z) : phi2 z ≤ 1 / 2 := by
  rcases eq_or_lt_of_le hz with rfl | hpos
  · norm_num [phi2]
  · simp only [phi2, hpos.ne', ↓reduceIte]
    rw [div_le_iff₀ (sq_pos_of_pos hpos)]
    let f : ℝ → ℝ := fun t => (1 - t + t ^ 2 / 2) * Real.exp t
    have hf_deriv : ∀ t : ℝ, HasDerivAt f ((t ^ 2 / 2) * Real.exp t) t := by
      intro t
      have hpoly : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
            simpa using (hasDerivAt_pow 2 t)
          convert hsq.div_const 2 using 1
          ring
        exact h1.fun_add h2
      convert hpoly.fun_mul (Real.hasDerivAt_exp t) using 1
      ring
    have hf_mono : StrictMonoOn f (Set.Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hf_deriv t).deriv]
        exact mul_pos (div_pos (sq_pos_of_pos ht) (by norm_num)) (Real.exp_pos t)
    have hf_lt : 1 < f z := by
      have hf0 : f 0 = 1 := by simp [f]
      rw [← hf0]
      exact hf_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hpos.le hpos
    have hmul : Real.exp (-z) < (1 - z + z ^ 2 / 2) * (Real.exp z * Real.exp (-z)) := by
      have h1 := mul_lt_mul_of_pos_right hf_lt (Real.exp_pos (-z))
      simpa only [f, one_mul, mul_assoc] using h1
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    linarith

theorem mul_phi1_hasDerivAt (lam t : ℝ) :
    HasDerivAt (fun s : ℝ => s * phi1 (lam * s)) (Real.exp (-lam * t)) t := by
  by_cases hlam : lam = 0
  · subst hlam
    have hfun : (fun s : ℝ => s * phi1 (0 * s)) = fun s : ℝ => s := by
      ext s; simp [phi1]
    rw [hfun]
    simpa using hasDerivAt_id' t
  · have hfun : (fun s : ℝ => s * phi1 (lam * s)) =
        fun s : ℝ => (1 - Real.exp (-lam * s)) / lam := by
      ext s
      by_cases hs : s = 0
      · subst hs; simp [phi1]
      · have hls : lam * s ≠ 0 := mul_ne_zero hlam hs
        simp only [phi1, hls, ↓reduceIte]
        have hneg : -(lam * s) = -lam * s := by ring
        rw [hneg]
        field_simp [hlam, hs]
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) t := by
      simpa using (hasDerivAt_id' t).const_mul (-lam)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam)) t :=
      hlin.exp
    have hnum : HasDerivAt (fun s : ℝ => 1 - Real.exp (-lam * s))
        (-(Real.exp (-lam * t) * (-lam))) t := by
      simpa [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub hexp
    convert hnum.div_const lam using 1
    field_simp [hlam]

/-! ### Complex Principal Square Root with Non-Negative Real Part (defined in `Defs.lean`) -/

theorem principalSqrtPosRe_re_nonneg (z : ℂ) : 0 ≤ (principalSqrtPosRe z).re := by
  simp only [principalSqrtPosRe]
  exact Real.sqrt_nonneg _

theorem principalSqrtPosRe_sq (z : ℂ) : (principalSqrtPosRe z) ^ 2 = z := by
  have hr_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
  have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have h1 : 0 ≤ (‖z‖ + z.re) / 2 := by
    have := neg_abs_le z.re
    linarith
  have h2 : 0 ≤ (‖z‖ - z.re) / 2 := by
    have := le_abs_self z.re
    linarith
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hprod :
      Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2) = |z.im| / 2 := by
    rw [← Real.sqrt_mul h1]
    have hinside : (‖z‖ + z.re) / 2 * ((‖z‖ - z.re) / 2) = (|z.im| / 2) ^ 2 := by
      have : (‖z‖ + z.re) * (‖z‖ - z.re) = z.im ^ 2 := by nlinarith [hnorm_sq]
      calc
        (‖z‖ + z.re) / 2 * ((‖z‖ - z.re) / 2) = ((‖z‖ + z.re) * (‖z‖ - z.re)) / 4 := by ring
        _ = z.im ^ 2 / 4 := by rw [this]
        _ = (|z.im| / 2) ^ 2 := by rw [div_pow, sq_abs]; norm_num
    rw [hinside, Real.sqrt_sq (by positivity)]
  apply Complex.ext
  · simp only [sq, Complex.mul_re, principalSqrtPosRe]
    split_ifs <;>
      · simp only [neg_mul, mul_neg, neg_neg, Real.mul_self_sqrt h1, Real.mul_self_sqrt h2]
        ring
  · simp only [sq, Complex.mul_im, principalSqrtPosRe]
    split_ifs with him
    · have : |z.im| = z.im := abs_of_nonneg him
      nlinarith [hprod]
    · have : |z.im| = -z.im := abs_of_neg (lt_of_not_ge him)
      nlinarith [hprod]

theorem principalSqrtPosRe_zero : principalSqrtPosRe 0 = 0 := by
  apply Complex.ext <;> simp [principalSqrtPosRe]

theorem principalSqrtPosRe_sq_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    principalSqrtPosRe (w ^ 2) = w := by
  have hsq : (principalSqrtPosRe (w ^ 2)) ^ 2 = w ^ 2 := principalSqrtPosRe_sq (w ^ 2)
  have hfact : (principalSqrtPosRe (w ^ 2) - w) * (principalSqrtPosRe (w ^ 2) + w) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfact with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hre := congr_arg Complex.re hadd
    simp only [Complex.add_re, Complex.zero_re] at hre
    linarith [principalSqrtPosRe_re_nonneg (w ^ 2)]

/-! ### Kernel-Lift Log-Grid Specifications -/

/-- Deterministic log-grid specification `(K, s0, h)` for the geometric-tail-summed
log-trapezoid kernel lift ($K \ge 2$, grid step $h > 0$). -/
structure LiftGridSpec where
  K : ℕ
  s0 : ℝ
  h : ℝ
  hK : 2 ≤ K
  hh : 0 < h

/-- Construct a `LiftGridSpec` from endpoints `u_min < u_max` and node count `K ≥ 2`, setting
$s_0 = u_{\min}$ and $h = (u_{\max} - u_{\min}) / (K - 1) > 0$. -/
noncomputable def LiftGridSpec.ofBounds (K : ℕ) (u_min u_max : ℝ)
    (hK : 2 ≤ K) (hu : u_min < u_max) : LiftGridSpec where
  K := K
  s0 := u_min
  h := (u_max - u_min) / ((K - 1 : ℕ) : ℝ)
  hK := hK
  hh := by
    have hKm1 : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < K - 1 by omega)
    exact div_pos (sub_pos.mpr hu) hKm1

/-- Exact rational kernel-lift specification for $K = 3$: $(s_0, h) = (-1/5, 51/20)$. -/
noncomputable def specK3 : LiftGridSpec where
  K := 3
  s0 := -1 / 5
  h := 51 / 20
  hK := by omega
  hh := by norm_num

/-- Exact rational kernel-lift specification for $K = 4$: $(s_0, h) = (-13/10, 11/5)$. -/
noncomputable def specK4 : LiftGridSpec where
  K := 4
  s0 := -13 / 10
  h := 11 / 5
  hK := by omega
  hh := by norm_num

/-- Exact rational kernel-lift specification for $K = 5$: $(s_0, h) = (-6/5, 7/4)$. -/
noncomputable def specK5 : LiftGridSpec where
  K := 5
  s0 := -6 / 5
  h := 7 / 4
  hK := by omega
  hh := by norm_num

end OptionPricingMSARJ
