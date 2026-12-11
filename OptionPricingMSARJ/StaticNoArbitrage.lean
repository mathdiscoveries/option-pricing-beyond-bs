/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptionPricingMSARJ.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Exact Martingale Static No-Arbitrage Laws & Gatheral–Jacquier (2014) SSVI Pointwise Components

Pure-kernel Lean 4 formalization of:

1. **Exact Martingale Static No-Arbitrage Theorem (All 6 Laws over Arbitrary Probability Spaces):**
   For any probability space $(\Omega, \mathcal{F}, \mu)$ (`[IsProbabilityMeasure μ]`), any
   integrable a.e.-nonnegative forward martingale law $F_T \ge 0$ a.e. with
   $\mathbb{E}[F_T] = F_0$, and any discount factor $D = e^{-rT} > 0$:
   1. **Put–Call Parity** (`martingale_put_call_parity`, `martingale_disc_put_call_parity`):
      $C(K, T) - P(K, T) = F_0 - K$ (and $C_D - P_D = D(F_0 - K)$),
   2. **Intrinsic & Upper Bounds** (`martingale_call_bounds`):
      $\max(F_0 - K, 0) \le C(K, T) \le F_0$ (for $K \ge 0$),
   3. **Strike Monotonicity** (`martingale_strike_monotonicity`):
      $K_1 \le K_2 \implies C(K_2, T) \le C(K_1, T)$,
   4. **Call-Spread Slope Bounds** (`martingale_call_spread_slope`):
      $-1 \le \frac{C(K_2, T) - C(K_1, T)}{K_2 - K_1} \le 0$ for $K_1 < K_2$,
   5. **Butterfly Convexity** (`martingale_butterfly_convexity`, `martingale_butterfly_slope_mono`):
      $(K_3 - K_1) C(K_2, T) \le (K_3 - K_2) C(K_1, T) + (K_2 - K_1) C(K_3, T)$ for $K_1 < K_2 < K_3$,
   6. **Calendar Monotonicity** (`martingale_calendar_monotonicity`,
      `martingale_normalized_calendar_monotonicity`, `finite_martingale_calendar_monotonicity`):
      For any integrable martingale pair $(F_{T_1}, F_{T_2})$ with $F_{T_1} = \mathbb{E}[F_{T_2} \mid \mathcal{F}_{T_1}]$
      a.s., $C(K, T_1) \le C(K, T_2)$ — proved directly via `MeasureTheory.setIntegral_condExp`,
      together with the forward-normalized moneyness form and discrete Markov kernel form.

2. **Gatheral–Jacquier (2014) SSVI Derivative, Wing-Slope, and Durrleman Density Components over `ℝ`:**
   - Exact first and second log-moneyness derivatives of $w(k; \theta, \varphi, \rho)$
     (`ssviTotalVar_hasDerivAt`, `ssviTotalVarDeriv_hasDerivAt`, plus library strict-convexity
     theorem `ssviTotalVarSecondDeriv_pos` under $\theta > 0, \varphi > 0, |\rho| < 1$),
   - **Theorem 4.1 (Pointwise $\theta$-Derivative Non-Negativity Component,
     `ssvi_thm41_calendar_deriv_nonneg`, `ssvi_thm41_calendar_hasDerivAt_nonneg`):**
     Under $|\rho| < 1$ and $0 \le r$ with $\rho^2 r \le 1 + \sqrt{1 - \rho^2}$ (and, for the
     actual $\theta$-derivative `ssvi_thm41_calendar_hasDerivAt_nonneg`, additionally
     `HasDerivAt φ φ' θ` and `0 < φ θ`), $\partial_\theta w(k, \theta) \ge 0$ for all
     $k \in \mathbb{R}$ (full surface-level calendar monotonicity over maturity additionally
     requires $\theta(T)$ non-decreasing in maturity $T$),
   - **Theorem 4.2 (Wing-Slope Bound & Pointwise Durrleman Density Positivity,
     `ssvi_wing_slope_bound`, `ssvi_thm42_durrleman_pos`):**
     Under $\theta > 0, \varphi > 0, |\rho| < 1$, the hypothesis $\theta\varphi(1 + |\rho|) < 4$
     yields $|w'(k)| < 2$ (`ssvi_wing_slope_bound`), while the weak parameter inequalities
     $\theta\varphi(1 + |\rho|) \le 4$ and $\theta\varphi^2(1 + |\rho|) \le 4$ yield pointwise
     Durrleman density positivity $g(k) > 0$ for every $k \in \mathbb{R}$
     (`ssvi_thm42_durrleman_pos`; full absence of butterfly arbitrage additionally requires the
     separate option-price right-tail limit $d_+ \to -\infty$, for which Gatheral–Jacquier
     Theorem 4.2 assumes the sufficient strict condition $\theta\varphi(1 + |\rho|) < 4$).
-/

@[expose] public section

namespace OptionPricingMSARJ

open MeasureTheory Finset

/-! ### Part 1: Pointwise Option Payoff Laws (payoff definitions in `Defs.lean`) -/

theorem payoff_put_call_parity (K x : ℝ) :
    callPayoff K x - putPayoff K x = x - K := by
  unfold callPayoff putPayoff
  rcases le_total K x with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem callPayoff_nonneg (K x : ℝ) : 0 ≤ callPayoff K x :=
  le_max_right _ _

theorem sub_le_callPayoff (K x : ℝ) : x - K ≤ callPayoff K x :=
  le_max_left _ _

theorem callPayoff_le_self {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) : callPayoff K x ≤ x := by
  unfold callPayoff
  exact max_le (by linarith) hx

theorem callPayoff_antitone {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) (x : ℝ) :
    callPayoff K₂ x ≤ callPayoff K₁ x := by
  unfold callPayoff
  exact max_le_max_right 0 (by linarith)

theorem callPayoff_spread_bounds {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) (x : ℝ) :
    -(K₂ - K₁) ≤ callPayoff K₂ x - callPayoff K₁ x ∧
      callPayoff K₂ x - callPayoff K₁ x ≤ 0 := by
  refine ⟨?_, by linarith [callPayoff_antitone hK x]⟩
  unfold callPayoff
  rcases le_total (x - K₁) 0 with h1 | h1 <;> rcases le_total (x - K₂) 0 with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]; linarith
  · rw [max_eq_right h1, max_eq_left h2]; linarith
  · rw [max_eq_left h1, max_eq_right h2]; linarith
  · rw [max_eq_left h1, max_eq_left h2]; linarith

theorem callPayoff_butterfly_convex {K₁ K₂ K₃ : ℝ} (h12 : K₁ ≤ K₂) (h23 : K₂ ≤ K₃) (x : ℝ) :
    (K₃ - K₁) * callPayoff K₂ x ≤
      (K₃ - K₂) * callPayoff K₁ x + (K₂ - K₁) * callPayoff K₃ x := by
  unfold callPayoff
  rcases le_total (x - K₁) 0 with h1 | h1 <;>
    rcases le_total (x - K₂) 0 with h2 | h2 <;>
    rcases le_total (x - K₃) 0 with h3 | h3
  · rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]; nlinarith
  · rw [max_eq_right h1, max_eq_right h2, max_eq_left h3]; nlinarith
  · rw [max_eq_right h1, max_eq_left h2, max_eq_right h3]; nlinarith
  · rw [max_eq_right h1, max_eq_left h2, max_eq_left h3]; nlinarith
  · rw [max_eq_left h1, max_eq_right h2, max_eq_right h3]; nlinarith
  · rw [max_eq_left h1, max_eq_right h2, max_eq_left h3]; nlinarith
  · rw [max_eq_left h1, max_eq_left h2, max_eq_right h3]; nlinarith
  · rw [max_eq_left h1, max_eq_left h2, max_eq_left h3]; nlinarith

/-! ### Part 2: Measure-Theoretic Martingale Option Pricing & All 6 Static No-Arbitrage Laws -/

/-- Discounted European call price $C_D(K) = D \cdot \mathbb{E}_\mu[(F - K)^+]$. -/
noncomputable def discCallPrice {Ω : Type*} [MeasurableSpace Ω] (disc : ℝ)
    (μ : Measure Ω) (F : Ω → ℝ) (K : ℝ) : ℝ :=
  disc * callPrice μ F K

/-- Discounted European put price $P_D(K) = D \cdot \mathbb{E}_\mu[(K - F)^+]$. -/
noncomputable def discPutPrice {Ω : Type*} [MeasurableSpace Ω] (disc : ℝ)
    (μ : Measure Ω) (F : Ω → ℝ) (K : ℝ) : ℝ :=
  disc * putPrice μ F K

theorem integrable_callPayoff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Ω → ℝ} (hF : Integrable F μ) (K : ℝ) :
    Integrable (fun ω => callPayoff K (F ω)) μ := by
  have hsub : Integrable (fun ω => F ω - K) μ := hF.sub (integrable_const K)
  have heq : (fun ω => callPayoff K (F ω)) = fun ω => (F ω - K + |F ω - K|) / 2 := by
    ext ω
    unfold callPayoff
    rcases le_total (F ω - K) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  rw [heq]
  exact (hsub.add hsub.abs).div_const 2

theorem integrable_putPayoff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Ω → ℝ} (hF : Integrable F μ) (K : ℝ) :
    Integrable (fun ω => putPayoff K (F ω)) μ := by
  have hsub : Integrable (fun ω => K - F ω) μ := (integrable_const K).sub hF
  have heq : (fun ω => putPayoff K (F ω)) = fun ω => (K - F ω + |K - F ω|) / 2 := by
    ext ω
    unfold putPayoff
    rcases le_total (K - F ω) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  rw [heq]
  exact (hsub.add hsub.abs).div_const 2

/-- **Static No-Arbitrage Law 1 (Put–Call Parity):**
For any probability measure $\mu$ and integrable $F$ with $\mathbb{E}_\mu[F] = F_0$,
$C(K) - P(K) = F_0 - K$. -/
theorem martingale_put_call_parity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} {F₀ : ℝ}
    (hF : Integrable F μ) (hmean : ∫ ω, F ω ∂μ = F₀) (K : ℝ) :
    callPrice μ F K - putPrice μ F K = F₀ - K := by
  unfold callPrice putPrice
  rw [← integral_sub (integrable_callPayoff hF K) (integrable_putPayoff hF K)]
  simp_rw [payoff_put_call_parity]
  rw [integral_sub hF (integrable_const K), hmean, integral_const]
  simp

/-- Discounted Put–Call Parity: $C_D(K) - P_D(K) = D(F_0 - K)$. -/
theorem martingale_disc_put_call_parity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} {F₀ : ℝ}
    (hF : Integrable F μ) (hmean : ∫ ω, F ω ∂μ = F₀) (disc K : ℝ) :
    discCallPrice disc μ F K - discPutPrice disc μ F K = disc * (F₀ - K) := by
  unfold discCallPrice discPutPrice
  rw [← mul_sub, martingale_put_call_parity hF hmean K]

/-- **Static No-Arbitrage Law 2 (Intrinsic & Upper Bounds):**
For any probability measure $\mu$, integrable $F \ge 0$ a.e. with $\mathbb{E}_\mu[F] = F_0$,
and strike $K \ge 0$, $\max(F_0 - K, 0) \le C(K) \le F_0$. -/
theorem martingale_call_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} {F₀ K : ℝ}
    (hF : Integrable F μ) (hF_nn : 0 ≤ᵐ[μ] F) (hmean : ∫ ω, F ω ∂μ = F₀) (hK : 0 ≤ K) :
    max (F₀ - K) 0 ≤ callPrice μ F K ∧ callPrice μ F K ≤ F₀ := by
  have hC_int := integrable_callPayoff hF K
  refine ⟨max_le ?_ ?_, ?_⟩
  · have hsub : Integrable (fun ω => F ω - K) μ := hF.sub (integrable_const K)
    have hle := integral_mono hsub hC_int (fun ω => sub_le_callPayoff K (F ω))
    rw [integral_sub hF (integrable_const K), hmean, integral_const] at hle
    simpa [callPrice] using hle
  · unfold callPrice
    exact integral_nonneg (fun ω => callPayoff_nonneg K (F ω))
  · unfold callPrice
    rw [← hmean]
    refine integral_mono_ae hC_int hF ?_
    filter_upwards [hF_nn] with ω hω
    exact callPayoff_le_self hK hω

/-- **Static No-Arbitrage Law 3 (Strike Monotonicity):**
$K_1 \le K_2 \implies C(K_2) \le C(K_1)$. -/
theorem martingale_strike_monotonicity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Ω → ℝ} (hF : Integrable F μ) {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) :
    callPrice μ F K₂ ≤ callPrice μ F K₁ := by
  unfold callPrice
  exact integral_mono (integrable_callPayoff hF K₂) (integrable_callPayoff hF K₁)
    (fun ω => callPayoff_antitone hK (F ω))

/-- **Static No-Arbitrage Law 4 (Call-Spread Slope Bounds):**
For $K_1 < K_2$, $-1 \le \frac{C(K_2) - C(K_1)}{K_2 - K_1} \le 0$. -/
theorem martingale_call_spread_slope {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (hF : Integrable F μ) {K₁ K₂ : ℝ} (hK : K₁ < K₂) :
    -1 ≤ (callPrice μ F K₂ - callPrice μ F K₁) / (K₂ - K₁) ∧
      (callPrice μ F K₂ - callPrice μ F K₁) / (K₂ - K₁) ≤ 0 := by
  have hpos : 0 < K₂ - K₁ := sub_pos.mpr hK
  have hdiff_int : Integrable (fun ω => callPayoff K₂ (F ω) - callPayoff K₁ (F ω)) μ :=
    (integrable_callPayoff hF K₂).sub (integrable_callPayoff hF K₁)
  have hlo : -(K₂ - K₁) ≤ callPrice μ F K₂ - callPrice μ F K₁ := by
    unfold callPrice
    rw [← integral_sub (integrable_callPayoff hF K₂) (integrable_callPayoff hF K₁)]
    have hle := integral_mono (integrable_const (-(K₂ - K₁))) hdiff_int
      (fun ω => (callPayoff_spread_bounds hK.le (F ω)).1)
    simpa [integral_const] using hle
  have hhi : callPrice μ F K₂ - callPrice μ F K₁ ≤ 0 := by
    linarith [martingale_strike_monotonicity hF hK.le]
  refine ⟨?_, div_nonpos_of_nonpos_of_nonneg hhi hpos.le⟩
  rw [le_div_iff₀ hpos]
  linarith

/-- **Static No-Arbitrage Law 5 (Butterfly Convexity):**
For $K_1 < K_2 < K_3$,
$(K_3 - K_1) C(K_2) \le (K_3 - K_2) C(K_1) + (K_2 - K_1) C(K_3)$. -/
theorem martingale_butterfly_convexity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Ω → ℝ} (hF : Integrable F μ)
    {K₁ K₂ K₃ : ℝ} (h12 : K₁ < K₂) (h23 : K₂ < K₃) :
    (K₃ - K₁) * callPrice μ F K₂ ≤
      (K₃ - K₂) * callPrice μ F K₁ + (K₂ - K₁) * callPrice μ F K₃ := by
  unfold callPrice
  have hi1 := (integrable_callPayoff hF K₁).const_mul (K₃ - K₂)
  have hi2 := (integrable_callPayoff hF K₂).const_mul (K₃ - K₁)
  have hi3 := (integrable_callPayoff hF K₃).const_mul (K₂ - K₁)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi3]
  exact integral_mono hi2 (hi1.add hi3) (fun ω => callPayoff_butterfly_convex h12.le h23.le (F ω))

/-- Equivalent slope-monotonicity form of Butterfly Convexity:
$\frac{C(K_2) - C(K_1)}{K_2 - K_1} \le \frac{C(K_3) - C(K_2)}{K_3 - K_2}$. -/
theorem martingale_butterfly_slope_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Ω → ℝ} (hF : Integrable F μ)
    {K₁ K₂ K₃ : ℝ} (h12 : K₁ < K₂) (h23 : K₂ < K₃) :
    (callPrice μ F K₂ - callPrice μ F K₁) / (K₂ - K₁) ≤
      (callPrice μ F K₃ - callPrice μ F K₂) / (K₃ - K₂) := by
  have h1 : 0 < K₂ - K₁ := sub_pos.mpr h12
  have h2 : 0 < K₃ - K₂ := sub_pos.mpr h23
  have hbf := martingale_butterfly_convexity hF h12 h23
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-- **Static No-Arbitrage Law 6 (Calendar Monotonicity — Conditional Expectation Martingale Jensen):**
For any probability space $(\Omega, m_0, \mu)$, any sub-$\sigma$-algebra $m_1 \le m_0$, and any
integrable martingale pair $(F_{T_1}, F_{T_2})$ satisfying $F_{T_1} = \mathbb{E}[F_{T_2} \mid m_1]$
a.s., we have $C(K, T_1) \le C(K, T_2)$ unconditionally for every strike $K \in \mathbb{R}$. -/
theorem martingale_calendar_monotonicity {Ω : Type*} {m₁ m₀ : MeasurableSpace Ω}
    (hm : m₁ ≤ m₀) (μ : @Measure Ω m₀) [IsProbabilityMeasure μ]
    [SigmaFinite (μ.trim hm)] {F₁ F₂ : Ω → ℝ}
    (hF₂ : Integrable F₂ μ) (hmart : F₁ =ᵐ[μ] μ[F₂ | m₁]) (K : ℝ) :
    callPrice μ F₁ K ≤ callPrice μ F₂ K := by
  let G : Ω → ℝ := μ[F₂ | m₁]
  have hG_int : Integrable G μ := integrable_condExp
  have hC1_eq : callPrice μ F₁ K = callPrice μ G K := by
    unfold callPrice
    refine integral_congr_ae ?_
    filter_upwards [hmart] with ω hω
    rw [hω]
  rw [hC1_eq]
  let A : Set Ω := {ω : Ω | K ≤ G ω}
  have hA_m1 : MeasurableSet[m₁] A :=
    measurableSet_le measurable_const stronglyMeasurable_condExp.measurable
  have hA_m0 : MeasurableSet[m₀] A := hm A hA_m1
  have hind : (fun ω => callPayoff K (G ω)) = A.indicator (fun ω => G ω - K) := by
    ext ω
    unfold callPayoff
    by_cases hω : ω ∈ A
    · have hle : K ≤ G ω := hω
      rw [Set.indicator_of_mem hω, max_eq_left (by linarith)]
    · have hlt : G ω < K := lt_of_not_ge hω
      rw [Set.indicator_of_notMem hω, max_eq_right (by linarith)]
  have hstep1 : callPrice μ G K = ∫ ω in A, (G ω - K) ∂μ := by
    unfold callPrice
    rw [hind, integral_indicator hA_m0]
  have hstep2 : ∫ ω in A, (G ω - K) ∂μ = ∫ ω in A, (F₂ ω - K) ∂μ := by
    rw [integral_sub hG_int.integrableOn (integrable_const K).integrableOn,
        integral_sub hF₂.integrableOn (integrable_const K).integrableOn,
        setIntegral_condExp hm hF₂ hA_m1]
  have hstep3 : ∫ ω in A, (F₂ ω - K) ∂μ ≤ ∫ ω in A, callPayoff K (F₂ ω) ∂μ :=
    integral_mono (hF₂.sub (integrable_const K)).integrableOn
      (integrable_callPayoff hF₂ K).integrableOn
      (fun ω => sub_le_callPayoff K (F₂ ω))
  have hstep4 : ∫ ω in A, callPayoff K (F₂ ω) ∂μ ≤ callPrice μ F₂ K :=
    setIntegral_le_integral (integrable_callPayoff hF₂ K)
      (Filter.Eventually.of_forall (fun ω => callPayoff_nonneg K (F₂ ω)))
  linarith

/-- Forward-normalized calendar monotonicity at constant moneyness $m = K / F_0(T)$:
for normalized forward martingales $M_{T_1} = \mathbb{E}[M_{T_2} \mid m_1]$ a.s.,
$C(m F_1, T_1) / F_1 \le C(m F_2, T_2) / F_2$ whenever $F_1, F_2 > 0$. -/
theorem martingale_normalized_calendar_monotonicity {Ω : Type*} {m₁ m₀ : MeasurableSpace Ω}
    (hm : m₁ ≤ m₀) (μ : @Measure Ω m₀) [IsProbabilityMeasure μ]
    [SigmaFinite (μ.trim hm)] {M₁ M₂ : Ω → ℝ}
    (hM₂ : Integrable M₂ μ) (hmart : M₁ =ᵐ[μ] μ[M₂ | m₁])
    {F₁ F₂ : ℝ} (hF₁ : 0 < F₁) (hF₂ : 0 < F₂) (m : ℝ) :
    callPrice μ (fun ω => F₁ * M₁ ω) (m * F₁) / F₁ ≤
      callPrice μ (fun ω => F₂ * M₂ ω) (m * F₂) / F₂ := by
  have hscale : ∀ (F : ℝ) (hF : 0 < F) (M : Ω → ℝ),
      callPrice μ (fun ω => F * M ω) (m * F) / F = callPrice μ M m := by
    intro F hF M
    have hpt : (fun ω => callPayoff (m * F) (F * M ω)) = fun ω => F * callPayoff m (M ω) := by
      ext ω
      unfold callPayoff
      rw [show F * M ω - m * F = F * (M ω - m) by ring, mul_max_of_nonneg _ _ hF.le, mul_zero]
    unfold callPrice
    rw [hpt, integral_const_mul, mul_div_cancel_left₀ _ hF.ne']
  rw [hscale F₁ hF₁ M₁, hscale F₂ hF₂ M₂]
  exact martingale_calendar_monotonicity hm μ hM₂ hmart m

/-- Discrete finite-support martingale-kernel calendar monotonicity:
for any finite-state probability weights `p : ι → ℝ`, Markov transition kernel `q : ι → κ → ℝ`
with `∑ j, q i j = 1`, `q i j ≥ 0`, and martingale condition `∑ j, q i j * x₂ j = x₁ i`,
we have $\sum_i p_i (x_{1,i} - K)^+ \le \sum_i p_i \sum_j q_{i,j} (x_{2,j} - K)^+$. -/
theorem finite_martingale_calendar_monotonicity {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (p : ι → ℝ) (q : ι → κ → ℝ) (x₁ : ι → ℝ) (x₂ : κ → ℝ) (K : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hq_nn : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ q i j)
    (hq_sum : ∀ i ∈ s, ∑ j ∈ t, q i j = 1)
    (hmart : ∀ i ∈ s, ∑ j ∈ t, q i j * x₂ j = x₁ i) :
    ∑ i ∈ s, p i * callPayoff K (x₁ i) ≤
      ∑ i ∈ s, p i * (∑ j ∈ t, q i j * callPayoff K (x₂ j)) := by
  refine Finset.sum_le_sum (fun i hi => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (hp i hi)
  unfold callPayoff
  refine max_le ?_ ?_
  · calc
      x₁ i - K = (∑ j ∈ t, q i j * x₂ j) - (∑ j ∈ t, q i j) * K := by
        rw [hmart i hi, hq_sum i hi, one_mul]
      _ = ∑ j ∈ t, q i j * (x₂ j - K) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      _ ≤ ∑ j ∈ t, q i j * max (x₂ j - K) 0 := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hq_nn i hi j hj)
  · exact Finset.sum_nonneg (fun j hj => mul_nonneg (hq_nn i hi j hj) (le_max_right _ _))

/-- **Master 6-Law Static No-Arbitrage Package:**
Bundles all six static no-arbitrage laws for any integrable nonnegative forward martingale pair
$(F_{T_1}, F_{T_2})$ on any probability space $(\Omega, m_0, \mu)$ with sub-$\sigma$-algebra
$m_1 \le m_0$ and $F_{T_1} = \mathbb{E}[F_{T_2} \mid m_1]$ a.s. -/
theorem martingale_all_six_static_no_arbitrage_laws
    {Ω : Type*} {m₁ m₀ : MeasurableSpace Ω} (hm : m₁ ≤ m₀) (μ : @Measure Ω m₀)
    [IsProbabilityMeasure μ] [SigmaFinite (μ.trim hm)]
    {F₁ F₂ : Ω → ℝ} {F₀ : ℝ}
    (hF₂ : Integrable F₂ μ) (hF₂_nn : 0 ≤ᵐ[μ] F₂)
    (hmean₂ : ∫ ω, F₂ ω ∂μ = F₀) (hmart : F₁ =ᵐ[μ] μ[F₂ | m₁]) :
    (∀ K : ℝ, callPrice μ F₂ K - putPrice μ F₂ K = F₀ - K) ∧
    (∀ K : ℝ, 0 ≤ K → max (F₀ - K) 0 ≤ callPrice μ F₂ K ∧ callPrice μ F₂ K ≤ F₀) ∧
    (∀ K₁ K₂ : ℝ, K₁ ≤ K₂ → callPrice μ F₂ K₂ ≤ callPrice μ F₂ K₁) ∧
    (∀ K₁ K₂ : ℝ, K₁ < K₂ →
      -1 ≤ (callPrice μ F₂ K₂ - callPrice μ F₂ K₁) / (K₂ - K₁) ∧
        (callPrice μ F₂ K₂ - callPrice μ F₂ K₁) / (K₂ - K₁) ≤ 0) ∧
    (∀ K₁ K₂ K₃ : ℝ, K₁ < K₂ → K₂ < K₃ →
      (K₃ - K₁) * callPrice μ F₂ K₂ ≤
        (K₃ - K₂) * callPrice μ F₂ K₁ + (K₂ - K₁) * callPrice μ F₂ K₃) ∧
    (∀ K : ℝ, callPrice μ F₁ K ≤ callPrice μ F₂ K) :=
  ⟨fun K => martingale_put_call_parity hF₂ hmean₂ K,
   fun _ hK => martingale_call_bounds hF₂ hF₂_nn hmean₂ hK,
   fun _ _ hK => martingale_strike_monotonicity hF₂ hK,
   fun _ _ hK => martingale_call_spread_slope hF₂ hK,
   fun _ _ _ h12 h23 => martingale_butterfly_convexity hF₂ h12 h23,
   fun K => martingale_calendar_monotonicity hm μ hF₂ hmart K⟩

/-! ### Part 3: Gatheral–Jacquier (2014) SSVI Derivative, Wing-Slope, and Pointwise Durrleman Density Components (SSVI definitions in `Defs.lean`) -/

theorem ssviRad_sq (k φ ρ : ℝ) {hρ : |ρ| < 1} :
    (ssviRad k φ ρ) ^ 2 = (φ * k + ρ) ^ 2 + (1 - ρ ^ 2) := by
  unfold ssviRad
  have h1 : 0 < 1 - ρ ^ 2 := by
    have : ρ ^ 2 < 1 := by nlinarith [abs_lt.mp hρ]
    linarith
  exact Real.sq_sqrt (by positivity)

theorem ssviRad_pos (k φ ρ : ℝ) (hρ : |ρ| < 1) : 0 < ssviRad k φ ρ := by
  unfold ssviRad
  have h1 : 0 < 1 - ρ ^ 2 := by
    have : ρ ^ 2 < 1 := by nlinarith [abs_lt.mp hρ]
    linarith
  exact Real.sqrt_pos.mpr (by positivity)

theorem ssviTotalVar_at_zero (θ φ ρ : ℝ) : ssviTotalVar 0 θ φ ρ = θ := by
  unfold ssviTotalVar ssviRad
  have h : (φ * 0 + ρ) ^ 2 + (1 - ρ ^ 2) = 1 := by ring
  rw [h, Real.sqrt_one]
  ring

theorem ssviTotalVar_pos (k : ℝ) {θ φ ρ : ℝ} (hθ : 0 < θ) (hρ : |ρ| < 1) :
    0 < ssviTotalVar k θ φ ρ := by
  unfold ssviTotalVar
  have hrad_pos : 0 < ssviRad k φ ρ := ssviRad_pos k φ ρ hρ
  have hrad_sq : (ssviRad k φ ρ) ^ 2 = (1 + ρ * (φ * k)) ^ 2 + (1 - ρ ^ 2) * (φ * k) ^ 2 := by
    rw [ssviRad_sq k φ ρ (hρ := hρ)]
    ring
  have h1m : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hinside : 0 < 1 + ρ * (φ * k) + ssviRad k φ ρ := by
    by_cases hsign : 0 ≤ 1 + ρ * (φ * k)
    · linarith
    · have hneg : 0 < -(1 + ρ * (φ * k)) := by linarith
      have hne : φ * k ≠ 0 := by
        intro hz
        rw [hz, mul_zero, add_zero] at hsign
        linarith
      have hsq_lt : (-(1 + ρ * (φ * k))) ^ 2 < (ssviRad k φ ρ) ^ 2 := by
        have hpos_term : 0 < (1 - ρ ^ 2) * (φ * k) ^ 2 := mul_pos h1m (sq_pos_of_ne_zero hne)
        nlinarith [hrad_sq]
      nlinarith
  nlinarith

/-- Exact first derivative of SSVI total implied variance w.r.t. log-moneyness $k$. -/
theorem ssviTotalVar_hasDerivAt (k θ φ ρ : ℝ) (hρ : |ρ| < 1) :
    HasDerivAt (fun x : ℝ => ssviTotalVar x θ φ ρ) (ssviTotalVarDeriv k θ φ ρ) k := by
  have hrad_pos : 0 < ssviRad k φ ρ := ssviRad_pos k φ ρ hρ
  have hinside_pos : 0 < (φ * k + ρ) ^ 2 + (1 - ρ ^ 2) := by
    have : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
    positivity
  have hlin : HasDerivAt (fun x : ℝ => φ * x + ρ) φ k := by
    simpa using ((hasDerivAt_id k).const_mul φ).add_const ρ
  have hsq : HasDerivAt (fun x : ℝ => (φ * x + ρ) ^ 2 + (1 - ρ ^ 2))
      (2 * (φ * k + ρ) * φ) k := by
    have h1 := (hlin.pow 2).add_const (1 - ρ ^ 2)
    convert h1 using 1
    ring
  have hsqrt : HasDerivAt (fun x : ℝ => ssviRad x φ ρ)
      (2 * (φ * k + ρ) * φ / (2 * ssviRad k φ ρ)) k := by
    simpa [ssviRad] using hsq.sqrt hinside_pos.ne'
  have hlin2 : HasDerivAt (fun x : ℝ => 1 + ρ * (φ * x)) (ρ * φ) k := by
    have := (((hasDerivAt_id k).const_mul φ).const_mul ρ).const_add (1 : ℝ)
    simpa [mul_assoc] using this
  have hfull := (hlin2.fun_add hsqrt).const_mul ((1 / 2) * θ)
  have heq_deriv : ssviTotalVarDeriv k θ φ ρ =
      (1 / 2) * θ * (ρ * φ + 2 * (φ * k + ρ) * φ / (2 * ssviRad k φ ρ)) := by
    unfold ssviTotalVarDeriv
    field_simp [hrad_pos.ne']
  rw [heq_deriv]
  exact hfull

/-- Exact closed-form second derivative identity for SSVI total implied variance w.r.t.
log-moneyness $k$ for $|\rho| < 1$ (strict convexity $w''(k) > 0$ is proved under the sufficient
conditions $\theta > 0$ and $\varphi > 0$ in `ssviTotalVarSecondDeriv_pos`, which is not
selected in `comparator.json`; on $|\rho| < 1$, positivity holds whenever $\theta > 0$ and
$\varphi \ne 0$). -/
theorem ssviTotalVarDeriv_hasDerivAt (k θ φ ρ : ℝ) (hρ : |ρ| < 1) :
    HasDerivAt (fun x : ℝ => ssviTotalVarDeriv x θ φ ρ) (ssviTotalVarSecondDeriv k θ φ ρ) k := by
  have hrad_pos : 0 < ssviRad k φ ρ := ssviRad_pos k φ ρ hρ
  have hinside_pos : 0 < (φ * k + ρ) ^ 2 + (1 - ρ ^ 2) := by
    have : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
    positivity
  have hlin : HasDerivAt (fun x : ℝ => φ * x + ρ) φ k := by
    simpa using ((hasDerivAt_id k).const_mul φ).add_const ρ
  have hsq : HasDerivAt (fun x : ℝ => (φ * x + ρ) ^ 2 + (1 - ρ ^ 2))
      (2 * (φ * k + ρ) * φ) k := by
    have h1 := (hlin.pow 2).add_const (1 - ρ ^ 2)
    convert h1 using 1
    ring
  have hsqrt : HasDerivAt (fun x : ℝ => ssviRad x φ ρ)
      (2 * (φ * k + ρ) * φ / (2 * ssviRad k φ ρ)) k := by
    simpa [ssviRad] using hsq.sqrt hinside_pos.ne'
  have hquot := hlin.fun_div hsqrt hrad_pos.ne'
  have hfull := (hquot.const_add ρ).const_mul ((1 / 2) * θ * φ)
  have heq_deriv : ssviTotalVarSecondDeriv k θ φ ρ =
      (1 / 2) * θ * φ *
        ((φ * ssviRad k φ ρ - (φ * k + ρ) * (2 * (φ * k + ρ) * φ / (2 * ssviRad k φ ρ))) /
          ssviRad k φ ρ ^ 2) := by
    unfold ssviTotalVarSecondDeriv
    have hrad_sq : (ssviRad k φ ρ) ^ 2 = (φ * k + ρ) ^ 2 + (1 - ρ ^ 2) := ssviRad_sq k φ ρ (hρ := hρ)
    have halg : ∀ (r : ℝ), r ≠ 0 → r ^ 2 = (φ * k + ρ) ^ 2 + (1 - ρ ^ 2) →
        1 / 2 * θ * φ ^ 2 * (1 - ρ ^ 2) / r ^ 3 =
          1 / 2 * θ * φ * ((φ * r - (φ * k + ρ) * (2 * (φ * k + ρ) * φ / (2 * r))) / r ^ 2) := by
      intro r hr hsq_r
      have h1m : 1 - ρ ^ 2 = r ^ 2 - (φ * k + ρ) ^ 2 := by linarith
      rw [h1m]
      field_simp [hr]
    exact halg (ssviRad k φ ρ) hrad_pos.ne' hrad_sq
  rw [heq_deriv]
  exact hfull

theorem ssviTotalVarSecondDeriv_pos (k : ℝ) {θ φ ρ : ℝ}
    (hθ : 0 < θ) (hφ : 0 < φ) (hρ : |ρ| < 1) :
    0 < ssviTotalVarSecondDeriv k θ φ ρ := by
  unfold ssviTotalVarSecondDeriv
  have h1m : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hrad : 0 < ssviRad k φ ρ := ssviRad_pos k φ ρ hρ
  positivity

/-- **Gatheral–Jacquier (2014) Theorem 4.1 (Pointwise $\theta$-Derivative Numerator Inequality):**
In dimensionless coordinate $x = \varphi(\theta) k$ and log-elasticity
$r = \theta \frac{\partial_\theta(\theta \varphi(\theta))}{\theta \varphi(\theta)}$
(equal to $1 - \gamma$ for power-law $\varphi(\theta) = \eta \theta^{-\gamma}$),
whenever $|\rho| < 1$, $0 \le r$, and $\rho^2 r \le 1 + \sqrt{1 - \rho^2}$,
the calendar derivative numerator
$2\,\mathrm{rad}\cdot \partial_\theta w(k, \theta) = (r x^2 + \rho(1 + r)x + 1) + (1 + \rho r x)\sqrt{(x + \rho)^2 + 1 - \rho^2}$
is unconditionally $\ge 0$ for every $x \in \mathbb{R}$. -/
theorem ssvi_thm41_calendar_deriv_nonneg {ρ r x : ℝ}
    (hρ : |ρ| < 1) (hr0 : 0 ≤ r) (hr_ub : ρ ^ 2 * r ≤ 1 + Real.sqrt (1 - ρ ^ 2)) :
    0 ≤ (r * x ^ 2 + ρ * (1 + r) * x + 1) +
      (1 + ρ * r * x) * Real.sqrt ((x + ρ) ^ 2 + (1 - ρ ^ 2)) := by
  set A : ℝ := r * x ^ 2 + ρ * (1 + r) * x + 1
  set B : ℝ := 1 + ρ * r * x
  set rad : ℝ := Real.sqrt ((x + ρ) ^ 2 + (1 - ρ ^ 2))
  set Q : ℝ := r ^ 2 * x ^ 2 + 2 * ρ * r ^ 2 * x + 2 * r - 1
  have h1m : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hrad_pos : 0 < rad := Real.sqrt_pos.mpr (by positivity)
  have hrad_sq : rad ^ 2 = x ^ 2 + 2 * ρ * x + 1 := by
    have hsq : rad ^ 2 = (x + ρ) ^ 2 + (1 - ρ ^ 2) := Real.sq_sqrt (by positivity)
    linarith [show (x + ρ) ^ 2 + (1 - ρ ^ 2) = x ^ 2 + 2 * ρ * x + 1 by ring]
  have hid1 : A ^ 2 - B ^ 2 * rad ^ 2 = (1 - ρ ^ 2) * x ^ 2 * Q := by
    rw [hrad_sq]; simp only [A, B, Q]; ring
  have hid2 : Q = r * A - (1 - r) * B := by
    simp only [A, B, Q]; ring
  by_cases hr1 : 1 ≤ r
  · have hsqrt_sq : (Real.sqrt (1 - ρ ^ 2)) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1m.le
    have hdisc_le : ρ ^ 2 * r ^ 2 - 2 * r + 1 ≤ 0 := by
      by_cases hρ0 : ρ = 0
      · subst hρ0; linarith
      · have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_ne_zero hρ0
        have hprod : (ρ ^ 2 * r - (1 + Real.sqrt (1 - ρ ^ 2))) *
            (ρ ^ 2 * r - (1 - Real.sqrt (1 - ρ ^ 2))) = ρ ^ 2 * (ρ ^ 2 * r ^ 2 - 2 * r + 1) := by
          nlinarith [hsqrt_sq]
        have hle1 : ρ ^ 2 * r - (1 + Real.sqrt (1 - ρ ^ 2)) ≤ 0 := by linarith
        have hfactor : (1 - Real.sqrt (1 - ρ ^ 2)) * (1 + Real.sqrt (1 - ρ ^ 2)) = ρ ^ 2 := by
          nlinarith [hsqrt_sq]
        have hle_ρ2 : 1 - Real.sqrt (1 - ρ ^ 2) ≤ ρ ^ 2 := by
          nlinarith [Real.sqrt_nonneg (1 - ρ ^ 2)]
        have hge0 : 0 ≤ ρ ^ 2 * r - (1 - Real.sqrt (1 - ρ ^ 2)) := by
          nlinarith
        have hprod_le : (ρ ^ 2 * r - (1 + Real.sqrt (1 - ρ ^ 2))) *
            (ρ ^ 2 * r - (1 - Real.sqrt (1 - ρ ^ 2))) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle1 hge0
        nlinarith
    have hQ_nn : 0 ≤ Q := by
      have hsq : Q = (r * x + ρ * r) ^ 2 - (ρ ^ 2 * r ^ 2 - 2 * r + 1) := by simp only [Q]; ring
      nlinarith [sq_nonneg (r * x + ρ * r)]
    have hA_nn : 0 ≤ A := by
      have hcomp : 4 * r * A = (2 * r * x + ρ * (1 + r)) ^ 2 -
          ((ρ ^ 2 * r ^ 2 - 2 * r + 1) - (1 - ρ ^ 2) * (1 + 2 * r)) := by
        simp only [A]; ring
      nlinarith [sq_nonneg (2 * r * x + ρ * (1 + r))]
    have hsq_ge : B ^ 2 * rad ^ 2 ≤ A ^ 2 := by
      have hterm : 0 ≤ (1 - ρ ^ 2) * x ^ 2 * Q := mul_nonneg (mul_nonneg h1m.le (sq_nonneg x)) hQ_nn
      linarith [hid1]
    nlinarith [sq_nonneg (B * rad)]
  · push Not at hr1
    by_cases hB : 0 ≤ B
    · by_cases hA : 0 ≤ A
      · exact add_nonneg hA (mul_nonneg hB hrad_pos.le)
      · push Not at hA
        have hQ_le : Q ≤ 0 := by
          have : r * A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0 hA.le
          have : 0 ≤ (1 - r) * B := mul_nonneg (by linarith) hB
          linarith [hid2]
        have hsq_le : A ^ 2 ≤ B ^ 2 * rad ^ 2 := by
          have hterm : (1 - ρ ^ 2) * x ^ 2 * Q ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1m.le (sq_nonneg x)) hQ_le
          linarith [hid1]
        have hBrad : 0 ≤ B * rad := mul_nonneg hB hrad_pos.le
        nlinarith
    · push Not at hB
      set s : ℝ := -(ρ * r * x)
      have hs : 1 < s := by simp only [s, B] at *; linarith
      have hρ_ne : ρ ≠ 0 := by
        intro h0; subst h0; simp only [B, zero_mul, add_zero] at hB; linarith
      have hr_pos : 0 < r := by
        rcases eq_or_lt_of_le hr0 with rfl | hp
        · simp only [B, mul_zero, zero_mul, add_zero] at hB; linarith
        · exact hp
      have hρ2r_pos : 0 < ρ ^ 2 * r := mul_pos (sq_pos_of_ne_zero hρ_ne) hr_pos
      have hA_id : ρ ^ 2 * r * A = (1 - ρ ^ 2) * s ^ 2 + ρ ^ 2 * (s - 1) * (s - r) := by
        simp only [A, s]; ring
      have hQ_id : ρ ^ 2 * Q = (1 - ρ ^ 2) * s ^ 2 + ρ ^ 2 * (s - 1) * (s + 1 - 2 * r) := by
        simp only [Q, s]; ring
      have hA_pos : 0 < A := by
        have h1 : 0 < (1 - ρ ^ 2) * s ^ 2 := mul_pos h1m (sq_pos_of_pos (by linarith))
        have h2 : 0 ≤ ρ ^ 2 * (s - 1) * (s - r) :=
          mul_nonneg (mul_nonneg (sq_nonneg ρ) (by linarith)) (by linarith)
        nlinarith [hA_id]
      have hQ_pos : 0 < Q := by
        have h1 : 0 < (1 - ρ ^ 2) * s ^ 2 := mul_pos h1m (sq_pos_of_pos (by linarith))
        have h2 : 0 ≤ ρ ^ 2 * (s - 1) * (s + 1 - 2 * r) :=
          mul_nonneg (mul_nonneg (sq_nonneg ρ) (by linarith)) (by linarith)
        nlinarith [hQ_id, sq_pos_of_ne_zero hρ_ne]
      have hsq_ge : B ^ 2 * rad ^ 2 ≤ A ^ 2 := by
        have hterm : 0 ≤ (1 - ρ ^ 2) * x ^ 2 * Q :=
          mul_nonneg (mul_nonneg h1m.le (sq_nonneg x)) hQ_pos.le
        linarith [hid1]
      nlinarith

/-- **Gatheral–Jacquier (2014) Theorem 4.1 (Pointwise $\theta$-Derivative Non-Negativity Component):**
For any differentiable $\varphi : \mathbb{R} \to \mathbb{R}$ with derivative $\varphi'$ at $\theta$,
positive value $\varphi(\theta) > 0$, $|\rho| < 1$, and log-elasticity
$r = (\varphi(\theta) + \theta \varphi') / \varphi(\theta)$ satisfying $0 \le r$ and
$\rho^2 r \le 1 + \sqrt{1 - \rho^2}$, the exact $\theta$-derivative of the SSVI total implied
variance $t \mapsto w(k, t, \varphi(t), \rho)$ equals `ssviTotalVarThetaDeriv k θ (φ θ) φ' ρ`
and satisfies $\partial_\theta w(k, \theta) \ge 0$ for every $k \in \mathbb{R}$ (full
surface-level calendar monotonicity across maturities additionally requires $\theta(T)$
non-decreasing in maturity $T$). -/
theorem ssvi_thm41_calendar_hasDerivAt_nonneg (k θ : ℝ) {φ : ℝ → ℝ} {φ' ρ : ℝ}
    (hφ : HasDerivAt φ φ' θ) (hφ_pos : 0 < φ θ) (hρ : |ρ| < 1)
    (hr0 : 0 ≤ (φ θ + θ * φ') / φ θ)
    (hr_ub : ρ ^ 2 * ((φ θ + θ * φ') / φ θ) ≤ 1 + Real.sqrt (1 - ρ ^ 2)) :
    HasDerivAt (fun t : ℝ => ssviTotalVar k t (φ t) ρ)
        (ssviTotalVarThetaDeriv k θ (φ θ) φ' ρ) θ ∧
      0 ≤ ssviTotalVarThetaDeriv k θ (φ θ) φ' ρ := by
  have hrad_pos : 0 < ssviRad k (φ θ) ρ := ssviRad_pos k (φ θ) ρ hρ
  have hinside_pos : 0 < (φ θ * k + ρ) ^ 2 + (1 - ρ ^ 2) := by
    have : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
    positivity
  have hderiv :
      HasDerivAt (fun t : ℝ => ssviTotalVar k t (φ t) ρ)
        (ssviTotalVarThetaDeriv k θ (φ θ) φ' ρ) θ := by
    have hleft : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t) (1 / 2) θ := by
      simpa using (hasDerivAt_id θ).const_mul (1 / 2 : ℝ)
    have hφk : HasDerivAt (fun t : ℝ => φ t * k) (φ' * k) θ := hφ.mul_const k
    have hlin : HasDerivAt (fun t : ℝ => φ t * k + ρ) (φ' * k) θ := hφk.add_const ρ
    have hsq : HasDerivAt (fun t : ℝ => (φ t * k + ρ) ^ 2 + (1 - ρ ^ 2))
        (2 * (φ θ * k + ρ) * (φ' * k)) θ := by
      have h1 := (hlin.pow 2).add_const (1 - ρ ^ 2)
      convert h1 using 1
      ring
    have hsqrt : HasDerivAt (fun t : ℝ => ssviRad k (φ t) ρ)
        (2 * (φ θ * k + ρ) * (φ' * k) / (2 * ssviRad k (φ θ) ρ)) θ := by
      simpa [ssviRad] using hsq.sqrt hinside_pos.ne'
    have hlin2 : HasDerivAt (fun t : ℝ => 1 + ρ * (φ t * k)) (ρ * (φ' * k)) θ :=
      (hφk.const_mul ρ).const_add (1 : ℝ)
    have hright := hlin2.fun_add hsqrt
    have hfull := hleft.fun_mul hright
    have heq_deriv :
        ssviTotalVarThetaDeriv k θ (φ θ) φ' ρ =
          (1 / 2) * (1 + ρ * (φ θ * k) + ssviRad k (φ θ) ρ) +
            (1 / 2) * θ *
              (ρ * (φ' * k) + 2 * (φ θ * k + ρ) * (φ' * k) / (2 * ssviRad k (φ θ) ρ)) := by
      unfold ssviTotalVarThetaDeriv
      have hdiv :
          2 * (φ θ * k + ρ) * (φ' * k) / (2 * ssviRad k (φ θ) ρ) =
            (φ θ * k + ρ) * (φ' * k) / ssviRad k (φ θ) ρ := by
        rw [mul_assoc (2 : ℝ) (φ θ * k + ρ) (φ' * k),
            mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [hdiv]
    rw [heq_deriv]
    exact hfull
  refine ⟨hderiv, ?_⟩
  set p : ℝ := φ θ
  set x : ℝ := p * k
  set r : ℝ := (p + θ * φ') / p
  set rad : ℝ := ssviRad k p ρ
  have hrad_sq : rad ^ 2 = (x + ρ) ^ 2 + (1 - ρ ^ 2) := ssviRad_sq k p ρ (hρ := hρ)
  have hnum_nn : 0 ≤ (r * x ^ 2 + ρ * (1 + r) * x + 1) + (1 + ρ * r * x) * rad :=
    @ssvi_thm41_calendar_deriv_nonneg ρ r x hρ hr0 hr_ub
  have hrp : r * p = p + θ * φ' := div_mul_cancel₀ (p + θ * φ') hφ_pos.ne'
  have hθφk : θ * φ' * k = (r - 1) * x := by
    simp only [x]
    linear_combination -k * hrp
  have hrad_div : 2 * rad * ((1 / 2) * θ * ((p * k + ρ) * (φ' * k) / rad)) =
      (x + ρ) * (θ * φ' * k) := by
    have hmul :
        2 * rad * ((1 / 2) * θ * ((p * k + ρ) * (φ' * k) / rad)) =
          ((p * k + ρ) * (φ' * k) / rad * rad) * θ := by ring
    rw [hmul, div_mul_cancel₀ _ hrad_pos.ne']
    simp only [x]
    ring
  have hid :
      2 * rad * ssviTotalVarThetaDeriv k θ p φ' ρ =
        (r * x ^ 2 + ρ * (1 + r) * x + 1) + (1 + ρ * r * x) * rad := by
    have hexp :
        2 * rad * ssviTotalVarThetaDeriv k θ p φ' ρ =
          rad * (1 + ρ * x + rad) + rad * (ρ * (θ * φ' * k)) +
            2 * rad * ((1 / 2) * θ * ((p * k + ρ) * (φ' * k) / rad)) := by
      unfold ssviTotalVarThetaDeriv
      change 2 * rad *
          ((1 / 2) * (1 + ρ * (p * k) + rad) +
            (1 / 2) * θ * (ρ * (φ' * k) + (p * k + ρ) * (φ' * k) / rad)) = _
      simp only [x]
      ring
    rw [hexp, hrad_div]
    linear_combination hrad_sq + (x + ρ + ρ * rad) * hθφk
  have h2rad_pos : 0 < 2 * rad := by positivity
  exact nonneg_of_mul_nonneg_right (by linarith [hid, hnum_nn]) h2rad_pos

/-- SSVI-specific uniform wing-slope bound: under the smooth positive-slice domain
$\theta > 0$, $\varphi > 0$, $|\rho| < 1$ and the strict Gatheral–Jacquier (2014) Theorem 4.2
condition $\theta \varphi (1 + |\rho|) < 4$, we have $|w'(k)| < 2$ for every $k \in \mathbb{R}$.

This model-specific derivative inequality is distinct from Roger Lee's (2004) general asymptotic
moment-formula bound $\limsup_{|k| \to \infty} w(k)/|k| \le 2$, which it implies for SSVI under
this condition. -/
theorem ssvi_wing_slope_bound (k : ℝ) {θ φ ρ : ℝ}
    (hθ : 0 < θ) (hφ : 0 < φ) (hρ : |ρ| < 1) (hlin : θ * φ * (1 + |ρ|) < 4) :
    |ssviTotalVarDeriv k θ φ ρ| < 2 := by
  unfold ssviTotalVarDeriv
  have hrad_pos : 0 < ssviRad k φ ρ := ssviRad_pos k φ ρ hρ
  have hrad_sq : (ssviRad k φ ρ) ^ 2 = (φ * k + ρ) ^ 2 + (1 - ρ ^ 2) := ssviRad_sq k φ ρ (hρ := hρ)
  have h1m : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have ht_abs : |(φ * k + ρ) / ssviRad k φ ρ| ≤ 1 := by
    rw [abs_div, abs_of_pos hrad_pos, div_le_one hrad_pos]
    have hsq : |φ * k + ρ| ^ 2 ≤ (ssviRad k φ ρ) ^ 2 := by
      rw [sq_abs, hrad_sq]; linarith
    nlinarith [abs_nonneg (φ * k + ρ)]
  have hsum_abs : |ρ + (φ * k + ρ) / ssviRad k φ ρ| ≤ 1 + |ρ| := by
    calc
      |ρ + (φ * k + ρ) / ssviRad k φ ρ| ≤ |ρ| + |(φ * k + ρ) / ssviRad k φ ρ| := abs_add_le _ _
      _ ≤ |ρ| + 1 := by linarith
      _ = 1 + |ρ| := by ring
  have hcoeff : 0 < (1 / 2) * θ * φ := by positivity
  rw [abs_mul, abs_of_pos hcoeff]
  nlinarith

/-- **Gatheral–Jacquier (2014) Theorem 4.2 (Pointwise Durrleman Density Positivity):**
Under $\theta > 0$, $\varphi > 0$, $|\rho| < 1$, $\theta \varphi (1 + |\rho|) \le 4$, and
$\theta \varphi^2 (1 + |\rho|) \le 4$, the Durrleman density function is strictly positive
(`0 < ssviDurrlemanG k θ φ ρ`) for **every** log-moneyness $k \in \mathbb{R}$. Note that this
compared theorem concludes strict positivity pointwise (even at the boundary
$\theta \varphi (1 + |\rho|) = 4$) and does not itself conclude a quantitative lower bound or
formalize the separate option-price right-tail limit $d_+ \to -\infty$ needed for full absence of
butterfly arbitrage (for which Gatheral and Jacquier's Theorem 4.2 assumes the sufficient strict
condition $\theta \varphi (1 + |\rho|) < 4$, used as a hypothesis by `ssvi_wing_slope_bound`;
note that $\theta \varphi (1 + |\rho|) < 4$ is sufficient rather than necessary for
$d_+ \to -\infty$, since the right-wing slope is $\theta \varphi (1 + \rho)/2$). -/
theorem ssvi_thm42_durrleman_pos (k : ℝ) {θ φ ρ : ℝ}
    (hθ : 0 < θ) (hφ : 0 < φ) (hρ : |ρ| < 1)
    (hlin : θ * φ * (1 + |ρ|) ≤ 4) (hquad : θ * φ ^ 2 * (1 + |ρ|) ≤ 4) :
    0 < ssviDurrlemanG k θ φ ρ := by
  set z : ℝ := φ * k
  set rad : ℝ := ssviRad k φ ρ
  set t : ℝ := (z + ρ) / rad
  set rinv : ℝ := 1 / rad
  have h1m : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hrad_pos : 0 < rad := ssviRad_pos k φ ρ hρ
  have hrad_sq : rad ^ 2 = z ^ 2 + 2 * ρ * z + 1 := by
    have hsq := ssviRad_sq k φ ρ (hρ := hρ)
    change rad ^ 2 = (z + ρ) ^ 2 + (1 - ρ ^ 2) at hsq
    linarith [show (z + ρ) ^ 2 + (1 - ρ ^ 2) = z ^ 2 + 2 * ρ * z + 1 by ring]
  have hrinv_pos : 0 < rinv := one_div_pos.mpr hrad_pos
  have ht_lt : |t| < 1 := by
    simp only [t]
    rw [abs_div, abs_of_pos hrad_pos, div_lt_one hrad_pos]
    have hsq : |z + ρ| ^ 2 < rad ^ 2 := by
      rw [sq_abs]
      have hsq' := ssviRad_sq k φ ρ (hρ := hρ)
      change rad ^ 2 = (z + ρ) ^ 2 + (1 - ρ ^ 2) at hsq'
      linarith
    nlinarith [abs_nonneg (z + ρ)]
  have h1_add_ρt : 0 < 1 + ρ * t := by
    have h1 := abs_lt.mp hρ
    have h2 := abs_lt.mp ht_lt
    nlinarith
  have hw_pos : 0 < ssviTotalVar k θ φ ρ := ssviTotalVar_pos k hθ hρ
  -- Key identity 1: `1 - (1/2) * k * w' / w = (1 + rinv) / 2`
  have hterm1 :
      1 - (1 / 2) * k * ssviTotalVarDeriv k θ φ ρ / ssviTotalVar k θ φ ρ = (1 + rinv) / 2 := by
    have hw_fac : 1 + ρ * z + rad ≠ 0 := by
      have : 0 < (1 / 2) * θ * (1 + ρ * z + rad) := hw_pos
      nlinarith
    have h1 : 1 - (1 / 2) * k * ssviTotalVarDeriv k θ φ ρ / ssviTotalVar k θ φ ρ =
        1 - (1 / 2) * z * (ρ + (z + ρ) / rad) / (1 + ρ * z + rad) := by
      unfold ssviTotalVarDeriv ssviTotalVar
      change 1 - 1 / 2 * k * (1 / 2 * θ * φ * (ρ + (z + ρ) / rad)) /
          (1 / 2 * θ * (1 + ρ * z + rad)) =
        1 - 1 / 2 * z * (ρ + (z + ρ) / rad) / (1 + ρ * z + rad)
      have hnum : 1 / 2 * k * (1 / 2 * θ * φ * (ρ + (z + ρ) / rad)) =
          (1 / 2 * θ) * (1 / 2 * z * (ρ + (z + ρ) / rad)) := by
        simp only [z]; ring
      rw [hnum, mul_div_mul_left _ _ (by positivity)]
    rw [h1]
    have halg : ∀ (Z R : ℝ), R ≠ 0 → 1 + ρ * Z + R ≠ 0 → R ^ 2 = Z ^ 2 + 2 * ρ * Z + 1 →
        1 - 1 / 2 * Z * (ρ + (Z + ρ) / R) / (1 + ρ * Z + R) = (1 + 1 / R) / 2 := by
      intro Z R hR hw hsqR
      generalize hW_def : 1 + ρ * Z + R = W at hw ⊢
      have hne : 2 * R * W ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hR) hw
      apply mul_right_cancel₀ hne
      have hlhs :
          (1 - 1 / 2 * Z * (ρ + (Z + ρ) / R) / W) * (2 * R * W) =
            2 * R * W - Z * (ρ * R + Z + ρ) := by
        field_simp [hR, hw]
        ring
      have hrhs : ((1 + 1 / R) / 2) * (2 * R * W) = (R + 1) * W := by
        field_simp [hR]
      rw [hlhs, hrhs, ← hW_def]
      linear_combination hsqR
    exact halg z rad hrad_pos.ne' hw_fac hrad_sq
  -- Key identity 2: `1 + ρ * z + rad = rad * (1 + ρ * t + (1 - ρ^2) * rinv)`
  have hden_id : 1 + ρ * z + rad = rad * (1 + ρ * t + (1 - ρ ^ 2) * rinv) := by
    simp only [t, rinv]
    field_simp [hrad_pos.ne']
    ring
  have hden_pos : 0 < 1 + ρ * t + (1 - ρ ^ 2) * rinv := by
    have : 0 < (1 - ρ ^ 2) * rinv := mul_pos h1m hrinv_pos
    linarith
  -- Key algebraic bound: `(ρ + t)^2 ≤ (1 + |ρ|) * (1 + ρ * t)`
  have hquad_ineq : (ρ + t) ^ 2 ≤ (1 + |ρ|) * (1 + ρ * t) := by
    have h1 := abs_lt.mp hρ
    have h2 := abs_lt.mp ht_lt
    rcases le_total 0 ρ with hρ_nn | hρ_np
    · rw [abs_of_nonneg hρ_nn]
      have hid : (1 + ρ) * (1 + ρ * t) - (ρ + t) ^ 2 = (1 - t ^ 2) + ρ * (1 - ρ) * (1 - t) := by
        ring
      have h1t : 0 < 1 - t ^ 2 := by nlinarith
      have h2t : 0 ≤ ρ * (1 - ρ) * (1 - t) :=
        mul_nonneg (mul_nonneg hρ_nn (by linarith)) (by linarith)
      linarith
    · rw [abs_of_nonpos hρ_np]
      have hid : (1 + -ρ) * (1 + ρ * t) - (ρ + t) ^ 2 =
          (1 - t ^ 2) + (-ρ) * (1 + ρ) * (1 + t) := by ring
      have h1t : 0 < 1 - t ^ 2 := by nlinarith
      have h2t : 0 ≤ (-ρ) * (1 + ρ) * (1 + t) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
  -- Bound 1: `(1/16) * (w')^2 ≤ 1/4`
  have hwp_eq : ssviTotalVarDeriv k θ φ ρ = (1 / 2) * θ * φ * (ρ + t) := by
    unfold ssviTotalVarDeriv
    rfl
  have hwp_sq_bound : (1 / 16) * (ssviTotalVarDeriv k θ φ ρ) ^ 2 ≤ 1 / 4 := by
    rw [hwp_eq]
    have hrt : |ρ + t| ≤ 1 + |ρ| := by
      calc
        |ρ + t| ≤ |ρ| + |t| := abs_add_le ρ t
        _ ≤ |ρ| + 1 := by linarith
        _ = 1 + |ρ| := by ring
    have hprod : |θ * φ * (ρ + t)| ≤ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos hθ, abs_of_pos hφ]
      have hθφ : 0 < θ * φ := mul_pos hθ hφ
      nlinarith
    have hsq : (θ * φ * (ρ + t)) ^ 2 ≤ 16 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (θ * φ * (ρ + t))]
    nlinarith
  -- Bound 2: `(1/4) * (w')^2 / w ≤ rinv / 2`
  have hwp_div_w_bound : (1 / 4) * (ssviTotalVarDeriv k θ φ ρ) ^ 2 / ssviTotalVar k θ φ ρ ≤
      rinv / 2 := by
    rw [hwp_eq]
    have hw_eq : ssviTotalVar k θ φ ρ = (1 / 2) * θ * (rad * (1 + ρ * t + (1 - ρ ^ 2) * rinv)) := by
      unfold ssviTotalVar
      change (1 / 2) * θ * (1 + ρ * z + rad) = _
      rw [hden_id]
    rw [hw_eq]
    have hrew :
        (1 / 4) * ((1 / 2) * θ * φ * (ρ + t)) ^ 2 /
            ((1 / 2) * θ * (rad * (1 + ρ * t + (1 - ρ ^ 2) * rinv))) =
          (rinv / 8) * (θ * φ ^ 2 * (ρ + t) ^ 2 / (1 + ρ * t + (1 - ρ ^ 2) * rinv)) := by
      have halg : ∀ (D R : ℝ), R ≠ 0 → D ≠ 0 →
          (1 / 4) * ((1 / 2) * θ * φ * (ρ + t)) ^ 2 / ((1 / 2) * θ * (R * D)) =
            ((1 / R) / 8) * (θ * φ ^ 2 * (ρ + t) ^ 2 / D) := by
        intro D R hR hD
        field_simp [hθ.ne', hR, hD]
        ring
      exact halg (1 + ρ * t + (1 - ρ ^ 2) * rinv) rad hrad_pos.ne' hden_pos.ne'
    rw [hrew]
    have hnum_le : θ * φ ^ 2 * (ρ + t) ^ 2 ≤ 4 * (1 + ρ * t + (1 - ρ ^ 2) * rinv) := by
      have h1 : θ * φ ^ 2 * (ρ + t) ^ 2 ≤ θ * φ ^ 2 * ((1 + |ρ|) * (1 + ρ * t)) :=
        mul_le_mul_of_nonneg_left hquad_ineq (by positivity)
      have h2 : θ * φ ^ 2 * (1 + |ρ|) * (1 + ρ * t) ≤ 4 * (1 + ρ * t) :=
        mul_le_mul_of_nonneg_right hquad h1_add_ρt.le
      have h3 : 0 ≤ (1 - ρ ^ 2) * rinv := mul_nonneg h1m.le hrinv_pos.le
      nlinarith
    have hfrac_le : θ * φ ^ 2 * (ρ + t) ^ 2 / (1 + ρ * t + (1 - ρ ^ 2) * rinv) ≤ 4 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    nlinarith
  -- Combine all three terms of `ssviDurrlemanG`
  have hwpp_pos : 0 < ssviTotalVarSecondDeriv k θ φ ρ :=
    ssviTotalVarSecondDeriv_pos k hθ hφ hρ
  unfold ssviDurrlemanG
  dsimp only
  rw [hterm1]
  have hsplit :
      (1 / 4) * (ssviTotalVarDeriv k θ φ ρ) ^ 2 * (1 / ssviTotalVar k θ φ ρ + 1 / 4) =
        (1 / 4) * (ssviTotalVarDeriv k θ φ ρ) ^ 2 / ssviTotalVar k θ φ ρ +
          (1 / 16) * (ssviTotalVarDeriv k θ φ ρ) ^ 2 := by ring
  rw [hsplit]
  have hsq_exp : ((1 + rinv) / 2) ^ 2 = 1 / 4 + rinv / 2 + rinv ^ 2 / 4 := by ring
  rw [hsq_exp]
  have hrinv_sq_pos : 0 < rinv ^ 2 / 4 := by positivity
  linarith

end OptionPricingMSARJ
