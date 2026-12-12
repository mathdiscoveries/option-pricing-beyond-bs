/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptionPricingMSARJ.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

import Mathlib.Tactic
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Risk-Neutral Q-GKW Minimum-Variance Delta, Exact Exponential Jump Moments,
Single-Riccati-Solve Factor Vegas, & Cube-Root No-Trade Band

Pure-kernel Lean 4 formalization of the algebraic Q-GKW minimum-variance delta identities,
exponential jump moments, affine factor vegas, and cube-root no-trade band for `MS-ARJ`:

1. **Algebraic Bracket-Density Definitions (`quadCovCF`, `quadCovFF`, `mvDeltaRaw`):**
   Defines the rational expressions in `Defs.lean` matching the classical stochastic
   quadratic-covariation densities (whose Itô/jump-diffusion derivation lies outside Lean):
   `quadCovFF` $= F^2 (V^{\mathrm{rough}} + V^{\mathrm{fast}})(1 + \lambda_v \mathbb{E}[(e^J-1)^2])$,
   `quadCovCF` $= F^2 V \partial_F C + \rho\nu F (V^{\mathrm{rough}} \mathcal{V}^{\mathrm{rough}} + V^{\mathrm{fast}} \mathcal{V}^{\mathrm{fast}}) + F \lambda_v V \mathbb{E}[(e^J - 1)\Delta_J C]$,
   and `mvDeltaRaw` $= \mathrm{quadCovCF} / \mathrm{quadCovFF}$ with $\mathcal{V}^{\mathrm{rough}} = \sum_{j=0}^{K-1} \partial_{Y^{(j)}} C$.
2. **Exact Single-Scale $V_t$-Cancellation (Holding Fixed Greeks & Jump Inputs):**
   For $V^{\mathrm{fast}} = 0$, $V = V^{\mathrm{rough}} \ne 0$, and fixed $(F, C_F, \mathcal{V}^{\mathrm{rough}}, \mathcal{V}^{\mathrm{fast}}, \rho, \nu, \lambda_v, E_{JC}, E_{J^2})$:
   - `mv_delta_single_scale_vt_independent`: `mvDeltaRaw` cancels $V$ identically ($F \ne 0$,
     $V \ne 0$, $1 + \lambda_v E_{J^2} \ne 0$);
   - `mv_delta_single_scale_deriv_V_zero`: exact partial derivative $\frac{\partial}{\partial V}\mathrm{mvDeltaRaw} \equiv 0$ ($V > 0$);
   - `mv_delta_single_scale_residual_form`: equivalence to the residual-jump form;
   - `mv_delta_single_scale_heston_limit`: no-jump ($\lambda_v = 0$) hedge-ratio identity in
     Heston form (algebraic, at fixed Greeks);
   - `mv_delta_constant_intensity_deriv_V`: exact contrast showing that on its domain
     ($F \ne 0$, $V + \lambda_0 E_{J^2} \ne 0$) constant jump intensity $\lambda_t \equiv \lambda_0$
     breaks $V_t$-cancellation whenever $\lambda_0 \ne 0$ and the jump/diffusion hedge terms differ.
3. **Exact Two-Scale Variance-Share Affine Combination, Scaling, & Bias Law:**
   For fixed $(F, C_F, \mathcal{V}^{\mathrm{rough}}, \mathcal{V}^{\mathrm{fast}}, \rho, \nu, \lambda_v, E_{JC}, E_{J^2})$ and rough-variance share
   $w_t = V^{\mathrm{rough}} / (V^{\mathrm{rough}} + V^{\mathrm{fast}})$ ($V^{\mathrm{rough}} + V^{\mathrm{fast}} \ne 0$):
   - `mv_delta_two_scale_convex_combination`: $\mathrm{mvDeltaRaw} = w_t \Delta^{\mathrm{MV,rough}} + (1 - w_t) \Delta^{\mathrm{MV,fast}}$
     (an exact affine combination on the full Lean domain $F \ne 0$, $V^{\mathrm{rough}} + V^{\mathrm{fast}} \ne 0$,
     and $1 + \lambda_v E_{J^2} \ne 0$, which becomes a convex combination when $V^{\mathrm{rough}}, V^{\mathrm{fast}} \ge 0$
     and $V^{\mathrm{rough}} + V^{\mathrm{fast}} > 0$ by `varShare_mem_Icc`);
   - `mv_delta_two_scale_homogeneous_deg_zero` ($\alpha \ne 0$) & `mv_delta_two_scale_deriv_scale_zero` ($\alpha > 0$):
     degree-0 invariance under $(V^{\mathrm{rough}}, V^{\mathrm{fast}}) \mapsto (\alpha V^{\mathrm{rough}}, \alpha V^{\mathrm{fast}})$ at fixed Greeks;
   - `mv_delta_two_scale_reduces_to_single_scale`: exact reduction to single-scale at $V^{\mathrm{fast}} = 0$ ($w_t = 1$);
   - `mv_delta_two_scale_naive_bias` & `mv_delta_two_scale_naive_bias_unit_spot`: exact closed-form bias
     $(1 - w_t) \frac{(\rho\nu / F)(\mathcal{V}^{\mathrm{fast}} - \mathcal{V}^{\mathrm{rough}})}{1 + \lambda_v \mathbb{E}[(e^J - 1)^2]}$
     of applying the single-scale formula to the two-scale model;
   - `mv_delta_two_scale_deriv_Vrough`: exact fixed-Greeks partial derivative formula
     $\frac{\partial \Delta^{\mathrm{MV}}}{\partial V^{\mathrm{rough}}} = \frac{\rho\nu}{F(1 + \lambda_v E_{J^2})} \cdot \frac{V^{\mathrm{fast}}}{(V^{\mathrm{rough}} + V^{\mathrm{fast}})^2} \cdot (\mathcal{V}^{\mathrm{rough}} - \mathcal{V}^{\mathrm{fast}})$
     for $F \ne 0$, $V^{\mathrm{rough}} + V^{\mathrm{fast}} \ne 0$, and $1 + \lambda_v E_{J^2} \ne 0$
     (which vanishes whenever $\rho = 0$, $\nu = 0$, $V^{\mathrm{fast}} = 0$, or
     $\mathcal{V}^{\mathrm{rough}} = \mathcal{V}^{\mathrm{fast}}$);
   - `mv_delta_two_scale_deriv_Vrough_ne_zero`: conditional non-vanishing of that derivative
     when $F \ne 0$, $V^{\mathrm{rough}} + V^{\mathrm{fast}} \ne 0$, $V^{\mathrm{fast}} \ne 0$,
     $1 + \lambda_v E_{J^2} \ne 0$, $\rho \ne 0$, $\nu \ne 0$, and
     $\mathcal{V}^{\mathrm{rough}} \ne \mathcal{V}^{\mathrm{fast}}$.
4. **Exact Exponential Jump-Expectation Moment Formulas (Lebesgue Integrals):**
   Proves directly via Mathlib Lebesgue integrals on `Set.Ioi (0 : ℝ)` for $J \sim -\mathrm{Exp}(1/\mu_J)$
   ($\mu_J > 0$):
   - `exp_density_integral_one`: $\int_0^\infty \frac{1}{\mu_J} e^{-x/\mu_J}\,dx = 1$,
   - `exp_jump_char_func`: $\int_0^\infty e^{-i u x} \frac{1}{\mu_J} e^{-x/\mu_J}\,dx = \frac{1}{1 + i u \mu_J}$ for $\operatorname{Im}(u) < 1 / \mu_J$,
   - `exp_jump_first_moment`: $\mathbb{E}[e^J - 1] = -\frac{\mu_J}{1 + \mu_J}$,
   - `exp_jump_second_moment`: $\mathbb{E}[(e^J - 1)^2] = \frac{2\mu_J^2}{(1 + \mu_J)(1 + 2\mu_J)} > 0$,
   - plus the upward exponential jump moments (`exp_up_jump_first_moment` for $\mu_{\mathrm{up}} < 1$,
     `exp_up_jump_second_moment` for $\mu_{\mathrm{up}} < 1/2$).
5. **Single-Riccati-Solve Factor Vegas, Finite COS Accumulators, & Cube-Root No-Trade Band:**
   Proves exact partial derivatives of the $Y$-basis affine characteristic function with respect
   to $Y^{(j)}$ and $V^{\mathrm{fast}}$ (summing to $W(\tau; u)\,\varphi$ and $D_{\mathrm{fast}}(\tau; u)\,\varphi$),
   finite COS-sum accumulator identities, and clamping/no-trade-zone properties of `ntbClamp`.
-/

@[expose] public section

namespace OptionPricingMSARJ

open Finset MeasureTheory

/-! ### Single-Scale $V_t$-Cancellation on `mvDeltaRaw` (algebraic definitions in `Defs.lean`) -/

/-- **Exact $V_t$-Cancellation on the Single-Scale Scalar Bracket Ratio (`mvDeltaRaw`):**
For $V^{\mathrm{fast}} = 0$, $V \ne 0$, $F \ne 0$, $1 + \lambda_v E_{J^2} \ne 0$, and fixed scalar inputs
$(C_F, \mathcal{V}^{\mathrm{rough}}, \mathcal{V}^{\mathrm{fast}}, \rho, \nu, \lambda_v, E_{JC}, E_{J^2})$,
$V$ cancels identically from `mvDeltaRaw` to yield `mvDeltaRough` (identifying `mvDeltaRaw` with the
stochastic $\mathbb{Q}$-GKW ratio $d\langle C, F\rangle_t / d\langle F, F\rangle_t$ rests on the
external smooth $L^2$ independent-block model hypotheses outside Lean). -/
theorem mv_delta_single_scale_vt_independent {F V : ℝ} (hF : F ≠ 0) (hV : V ≠ 0)
    (CF vegaRough vegaFast ρ ν lamV EjC Ej2 : ℝ) (hden : 1 + lamV * Ej2 ≠ 0) :
    mvDeltaRaw F V 0 CF vegaRough vegaFast ρ ν lamV EjC Ej2 =
      mvDeltaRough F CF vegaRough ρ ν lamV EjC Ej2 := by
  unfold mvDeltaRaw quadCovCF quadCovFF mvDeltaRough
  field_simp [hF, hV, hden]
  ring

/-- $K$-factor $Y$-basis corollary: $\Delta_t^{\mathrm{MV}}$ is independent of $V_t > 0$ and
depends on factor vegas solely through $\sum_{j=0}^{K-1} \partial_{Y^{(j)}} C$. -/
theorem mv_delta_single_scale_Y_vt_independent {K : ℕ} {F V₁ V₂ : ℝ}
    (hF : F ≠ 0) (hV₁ : V₁ ≠ 0) (hV₂ : V₂ ≠ 0)
    (CF : ℝ) (dCY : Fin K → ℝ) (vegaFast ρ ν lamV EjC Ej2 : ℝ) (hden : 1 + lamV * Ej2 ≠ 0) :
    mvDeltaRawY F V₁ 0 CF dCY vegaFast ρ ν lamV EjC Ej2 =
      mvDeltaRawY F V₂ 0 CF dCY vegaFast ρ ν lamV EjC Ej2 := by
  unfold mvDeltaRawY
  rw [mv_delta_single_scale_vt_independent hF hV₁ _ _ _ _ _ _ _ _ hden,
      mv_delta_single_scale_vt_independent hF hV₂ _ _ _ _ _ _ _ _ hden]

/-- **Exact Zero Partial Derivative w.r.t. $V_t$ (`mv_delta_single_scale_deriv_V_zero`):**
$\frac{\partial \Delta_t^{\mathrm{MV}}}{\partial V_t} \equiv 0$ at every $V_t > 0$ on the
single-scale submodel. -/
theorem mv_delta_single_scale_deriv_V_zero {F V : ℝ} (hF : F ≠ 0) (hV : 0 < V)
    (CF vegaRough vegaFast ρ ν lamV EjC Ej2 : ℝ) (hden : 1 + lamV * Ej2 ≠ 0) :
    HasDerivAt (fun v : ℝ => mvDeltaRaw F v 0 CF vegaRough vegaFast ρ ν lamV EjC Ej2) 0 V := by
  have hconst : HasDerivAt (fun _ : ℝ => mvDeltaRough F CF vegaRough ρ ν lamV EjC Ej2) 0 V :=
    hasDerivAt_const V _
  refine hconst.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hV] with v hv
  exact mv_delta_single_scale_vt_independent hF hv.ne' CF vegaRough vegaFast ρ ν lamV EjC Ej2 hden

/-- **Residual-Jump Equivalent Form (`mv_delta_single_scale_residual_form`):**
$$\Delta^{\mathrm{MV,rough}} = \frac{\partial C}{\partial F} +
  \frac{\frac{\rho\nu}{F}\mathcal{V}^{\mathrm{rough}} +
    \frac{\lambda_v}{F}(\mathbb{E}[(e^J-1)\Delta_J C] - \frac{\partial C}{\partial F} F \mathbb{E}[(e^J-1)^2])}{1 + \lambda_v \mathbb{E}[(e^J-1)^2]}.$$ -/
theorem mv_delta_single_scale_residual_form {F : ℝ} (hF : F ≠ 0)
    (CF vegaRough ρ ν lamV EjC Ej2 : ℝ) (hden : 1 + lamV * Ej2 ≠ 0) :
    mvDeltaRough F CF vegaRough ρ ν lamV EjC Ej2 =
      CF + ((ρ * ν / F) * vegaRough + (lamV / F) * (EjC - CF * F * Ej2)) / (1 + lamV * Ej2) := by
  unfold mvDeltaRough
  field_simp [hF, hden]
  ring

/-- **No-Jump ($\lambda_v = 0$) Hedge-Ratio Identity, Heston Form (`mv_delta_single_scale_heston_limit`):**
When $\lambda_v = 0$, $\Delta^{\mathrm{MV,rough}} = \partial_F C + \frac{\rho\nu}{F} \mathcal{V}^{\mathrm{rough}}$,
the Heston-form minimum-variance hedge ratio. This is an algebraic hedge-ratio identity at fixed
Greeks; it does not reduce multifactor rough-volatility dynamics to Heston dynamics. -/
theorem mv_delta_single_scale_heston_limit (F CF vegaRough ρ ν EjC Ej2 : ℝ) :
    mvDeltaRough F CF vegaRough ρ ν 0 EjC Ej2 = CF + (ρ * ν / F) * vegaRough := by
  simp [mvDeltaRough]

/-- **Structural Contrast (Constant Jump Intensity Breaks $V_t$-Cancellation):**
Under state-independent jump intensity $\lambda_t \equiv \lambda_0$, the derivative of
$\Delta^{\mathrm{MV}}$ with respect to $V_t$ equals
$\frac{\lambda_0 (F (F C_F + \rho\nu \mathcal{V}^{\mathrm{rough}}) \mathbb{E}[(e^J-1)^2] - F \mathbb{E}[(e^J-1)\Delta_J C])}{F^2 (V + \lambda_0 \mathbb{E}[(e^J-1)^2])^2}$,
which is generically non-zero whenever $\lambda_0 \ne 0$. -/
theorem mv_delta_constant_intensity_deriv_V {F V : ℝ} (hF : F ≠ 0)
    (CF vegaRough ρ ν lam0 EjC Ej2 : ℝ) (hden : V + lam0 * Ej2 ≠ 0) :
    HasDerivAt (fun v : ℝ => mvDeltaConstIntensity F v CF vegaRough ρ ν lam0 EjC Ej2)
      ((lam0 * ((CF * F + ρ * ν * vegaRough) * Ej2 - EjC)) / (F * (V + lam0 * Ej2) ^ 2)) V := by
  have hnum : HasDerivAt
      (fun v : ℝ => CF * F ^ 2 * v + ρ * ν * F * v * vegaRough + F * lam0 * EjC)
      (CF * F ^ 2 + ρ * ν * F * vegaRough) V := by
    have h1 : HasDerivAt (fun v : ℝ => CF * F ^ 2 * v) (CF * F ^ 2) V := by
      simpa using (hasDerivAt_id V).const_mul (CF * F ^ 2)
    have h2 : HasDerivAt (fun v : ℝ => ρ * ν * F * v * vegaRough) (ρ * ν * F * vegaRough) V := by
      have := ((hasDerivAt_id V).const_mul (ρ * ν * F)).mul_const vegaRough
      simpa [mul_assoc] using this
    exact (h1.add h2).add_const (F * lam0 * EjC)
  have hd : HasDerivAt (fun v : ℝ => F ^ 2 * v + F ^ 2 * lam0 * Ej2) (F ^ 2) V := by
    simpa using ((hasDerivAt_id V).const_mul (F ^ 2)).add_const (F ^ 2 * lam0 * Ej2)
  have hden2 : F ^ 2 * V + F ^ 2 * lam0 * Ej2 ≠ 0 := by
    have : F ^ 2 * V + F ^ 2 * lam0 * Ej2 = F ^ 2 * (V + lam0 * Ej2) := by ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero 2 hF) hden
  have hq := hnum.fun_div hd hden2
  convert hq using 1
  · ext v; rfl
  · field_simp [hF, hden, hden2]
    ring

/-! ### Two-Scale Variance-Share Affine Combination (Convex Case), Homogeneity, & Bias -/

/-- The dimensionless rough-variance share satisfies $w_t \in [0, 1]$ whenever
$V^{\mathrm{rough}} \ge 0$, $V^{\mathrm{fast}} \ge 0$, and $V^{\mathrm{rough}} + V^{\mathrm{fast}} > 0$. -/
theorem varShare_mem_Icc {Vrough Vfast : ℝ} (hVr : 0 ≤ Vrough) (hVf : 0 ≤ Vfast)
    (hVtot : 0 < Vrough + Vfast) :
    varShare Vrough Vfast ∈ Set.Icc (0 : ℝ) 1 := by
  unfold varShare
  refine ⟨div_nonneg hVr hVtot.le, ?_⟩
  rw [div_le_one hVtot]
  linarith

/-- **Exact Two-Scale Variance-Share Affine Combination (`mv_delta_two_scale_convex_combination`):**
On the full Lean domain $F \ne 0$, $V^{\mathrm{rough}} + V^{\mathrm{fast}} \ne 0$, and
$1 + \lambda_v E_{J^2} \ne 0$ (becoming a convex combination when $V^{\mathrm{rough}}, V^{\mathrm{fast}} \ge 0$
and $V^{\mathrm{rough}} + V^{\mathrm{fast}} > 0$ via `varShare_mem_Icc`),
$$\Delta_t^{\mathrm{MV}}(V^{\mathrm{rough}}, V^{\mathrm{fast}})
  = w_t\,\Delta^{\mathrm{MV,rough}} + (1 - w_t)\,\Delta^{\mathrm{MV,fast}},
  \qquad w_t = \frac{V^{\mathrm{rough}}}{V^{\mathrm{rough}} + V^{\mathrm{fast}}}.$$ -/
theorem mv_delta_two_scale_convex_combination {F Vrough Vfast : ℝ}
    (hF : F ≠ 0) (hVtot : Vrough + Vfast ≠ 0)
    (CF vegaRough vegaFast ρ ν lamV EjC Ej2 : ℝ) (hden : 1 + lamV * Ej2 ≠ 0) :
    mvDeltaRaw F Vrough Vfast CF vegaRough vegaFast ρ ν lamV EjC Ej2 =
      varShare Vrough Vfast * mvDeltaRough F CF vegaRough ρ ν lamV EjC Ej2 +
        (1 - varShare Vrough Vfast) * mvDeltaFast F CF vegaFast ρ ν lamV EjC Ej2 := by
  unfold mvDeltaRaw quadCovCF quadCovFF varShare mvDeltaRough mvDeltaFast
  field_simp [hF, hVtot, hden]
  ring

/-- **Degree-0 Scaling Identity for the Totalized Quotient `mvDeltaRaw` (Fixed Greeks):**
For any $\alpha \ne 0$ with $(F, C_F, \mathcal{V}^{\mathrm{rough}}, \mathcal{V}^{\mathrm{fast}}, \rho, \nu, \lambda_v, E_{JC}, E_{J^2})$ fixed, `mvDeltaRaw` is invariant under $(V^{\mathrm{rough}}, V^{\mathrm{fast}}) \mapsto (\alpha V^{\mathrm{rough}}, \alpha V^{\mathrm{fast}})$. Its ordinary bracket-ratio interpretation requires a nonzero forward bracket ($F \ne 0$, $V^{\mathrm{rough}} + V^{\mathrm{fast}} \ne 0$, $1 + \lambda_v E_{J^2} \ne 0$; at zero total variance the limit can depend on the approach when the rough and fast component hedges differ, so Lean's totalized value $0$ gives no continuous extension in general), and scaling nonnegative variances uses $\alpha > 0$. -/
theorem mv_delta_two_scale_homogeneous_deg_zero {F Vrough Vfast α : ℝ}
    (hα : α ≠ 0) (CF vegaRough vegaFast ρ ν lamV EjC Ej2 : ℝ) :
    mvDeltaRaw F (α * Vrough) (α * Vfast) CF vegaRough vegaFast ρ ν lamV EjC Ej2 =
      mvDeltaRaw F Vrough Vfast CF vegaRough vegaFast ρ ν lamV EjC Ej2 := by
  unfold mvDeltaRaw quadCovCF quadCovFF
  have hnum :
      CF * F ^ 2 * (α * Vrough + α * Vfast) +
          ρ * ν * F * (α * Vrough * vegaRough + α * Vfast * vegaFast) +
          F * lamV * (α * Vrough + α * Vfast) * EjC =
        α * (CF * F ^ 2 * (Vrough + Vfast) +
          ρ * ν * F * (Vrough * vegaRough + Vfast * vegaFast) +
          F * lamV * (Vrough + Vfast) * EjC) := by ring
  have hden :
      F ^ 2 * (α * Vrough + α * Vfast) * (1 + lamV * Ej2) =
        α * (F ^ 2 * (Vrough + Vfast) * (1 + lamV * Ej2)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hα]

/-- Exact zero scale derivative $\frac{\partial}{\partial \alpha} \Delta^{\mathrm{MV}}(\alpha V^{\mathrm{rough}}, \alpha V^{\mathrm{fast}}) \equiv 0$
for all $\alpha > 0$. -/
theorem mv_delta_two_scale_deriv_scale_zero {F Vrough Vfast α : ℝ} (hα : 0 < α)
    (CF vegaRough vegaFast ρ ν lamV EjC Ej2 : ℝ) :
    HasDerivAt
      (fun a : ℝ => mvDeltaRaw F (a * Vrough) (a * Vfast) CF vegaRough vegaFast ρ ν lamV EjC Ej2)
      0 α := by
  have hconst : HasDerivAt
      (fun _ : ℝ => mvDeltaRaw F Vrough Vfast CF vegaRough vegaFast ρ ν lamV EjC Ej2) 0 α :=
    hasDerivAt_const α _
  refine hconst.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hα] with a ha
  exact mv_delta_two_scale_homogeneous_deg_zero ha.ne' CF vegaRough vegaFast ρ ν lamV EjC Ej2

/-- **Exact Reduction to Single-Scale at $w_t = 1$ ($V^{\mathrm{fast}} = 0$):** -/
theorem mv_delta_two_scale_reduces_to_single_scale {F Vrough : ℝ}
    (hF : F ≠ 0) (hVr : Vrough ≠ 0)
    (CF vegaRough vegaFast ρ ν lamV EjC Ej2 : ℝ) (hden : 1 + lamV * Ej2 ≠ 0) :
    varShare Vrough 0 = 1 ∧
      mvDeltaRaw F Vrough 0 CF vegaRough vegaFast ρ ν lamV EjC Ej2 =
        mvDeltaRough F CF vegaRough ρ ν lamV EjC Ej2 := by
  refine ⟨by simp [varShare, div_self hVr], ?_⟩
  exact mv_delta_single_scale_vt_independent hF hVr CF vegaRough vegaFast ρ ν lamV EjC Ej2 hden

/-- **Exact Bias Relative to the Naive Single-Scale Formula (`mv_delta_two_scale_naive_bias`):**
$$\Delta_t^{\mathrm{MV}}(V^{\mathrm{rough}}, V^{\mathrm{fast}}) - \Delta_t^{\mathrm{MV,rough}}
  = (1 - w_t) \cdot \frac{\frac{\rho \nu}{F_t}(\mathcal{V}^{\mathrm{fast}} - \mathcal{V}^{\mathrm{rough}})}{1 + \lambda_v \mathbb{E}[(e^J - 1)^2]}.$$ -/
theorem mv_delta_two_scale_naive_bias {F Vrough Vfast : ℝ}
    (hF : F ≠ 0) (hVtot : Vrough + Vfast ≠ 0)
    (CF vegaRough vegaFast ρ ν lamV EjC Ej2 : ℝ) (hden : 1 + lamV * Ej2 ≠ 0) :
    mvDeltaRaw F Vrough Vfast CF vegaRough vegaFast ρ ν lamV EjC Ej2 -
        mvDeltaRough F CF vegaRough ρ ν lamV EjC Ej2 =
      (1 - varShare Vrough Vfast) *
        (((ρ * ν / F) * (vegaFast - vegaRough)) / (1 + lamV * Ej2)) := by
  rw [mv_delta_two_scale_convex_combination hF hVtot CF vegaRough vegaFast ρ ν lamV EjC Ej2 hden]
  unfold mvDeltaRough mvDeltaFast
  field_simp [hF, hden]
  ring

/-- Unit-forward ($F = 1$) specialization of the exact bias formula:
$(1 - w_t) \cdot \frac{\rho \nu (\mathcal{V}^{\mathrm{fast}} - \mathcal{V}^{\mathrm{rough}})}{1 + \lambda_v \mathbb{E}[(e^J - 1)^2]}$. -/
theorem mv_delta_two_scale_naive_bias_unit_spot {Vrough Vfast : ℝ} (hVtot : Vrough + Vfast ≠ 0)
    (CF vegaRough vegaFast ρ ν lamV EjC Ej2 : ℝ) (hden : 1 + lamV * Ej2 ≠ 0) :
    mvDeltaRaw 1 Vrough Vfast CF vegaRough vegaFast ρ ν lamV EjC Ej2 -
        mvDeltaRough 1 CF vegaRough ρ ν lamV EjC Ej2 =
      (1 - varShare Vrough Vfast) *
        ((ρ * ν * (vegaFast - vegaRough)) / (1 + lamV * Ej2)) := by
  have h := mv_delta_two_scale_naive_bias one_ne_zero hVtot CF vegaRough vegaFast ρ ν lamV EjC Ej2 hden
  simpa using h

/-- **Exact Partial Derivative w.r.t. $V^{\mathrm{rough}}$ (`mv_delta_two_scale_deriv_Vrough`):**
$$\frac{\partial \Delta_t^{\mathrm{MV}}}{\partial V_t^{\mathrm{rough}}}
  = \frac{\rho\nu}{F_t (1 + \lambda_v \mathbb{E}[(e^J - 1)^2])}
    \cdot \frac{V_t^{\mathrm{fast}}}{(V_t^{\mathrm{rough}} + V_t^{\mathrm{fast}})^2}
    \cdot (\mathcal{V}_t^{\mathrm{rough}} - \mathcal{V}_t^{\mathrm{fast}}).$$ -/
theorem mv_delta_two_scale_deriv_Vrough {F Vrough Vfast : ℝ}
    (hF : F ≠ 0) (hVtot : Vrough + Vfast ≠ 0)
    (CF vegaRough vegaFast ρ ν lamV EjC Ej2 : ℝ) (hden : 1 + lamV * Ej2 ≠ 0) :
    HasDerivAt
      (fun Vr : ℝ => mvDeltaRaw F Vr Vfast CF vegaRough vegaFast ρ ν lamV EjC Ej2)
      ((ρ * ν / (F * (1 + lamV * Ej2))) * (Vfast / (Vrough + Vfast) ^ 2) * (vegaRough - vegaFast))
      Vrough := by
  have hshare : HasDerivAt (fun Vr : ℝ => varShare Vr Vfast)
      (Vfast / (Vrough + Vfast) ^ 2) Vrough := by
    unfold varShare
    have hq := (hasDerivAt_id Vrough).fun_div ((hasDerivAt_id Vrough).add_const Vfast) hVtot
    convert hq using 1
    · ext Vr; rfl
    · simp only [id_eq]; ring
  have hlin : HasDerivAt
      (fun Vr : ℝ =>
        varShare Vr Vfast * mvDeltaRough F CF vegaRough ρ ν lamV EjC Ej2 +
          (1 - varShare Vr Vfast) * mvDeltaFast F CF vegaFast ρ ν lamV EjC Ej2)
      (Vfast / (Vrough + Vfast) ^ 2 *
        (mvDeltaRough F CF vegaRough ρ ν lamV EjC Ej2 -
          mvDeltaFast F CF vegaFast ρ ν lamV EjC Ej2))
      Vrough := by
    have h1 := hshare.mul_const (mvDeltaRough F CF vegaRough ρ ν lamV EjC Ej2)
    have h2 := ((hasDerivAt_const Vrough (1 : ℝ)).sub hshare).mul_const
      (mvDeltaFast F CF vegaFast ρ ν lamV EjC Ej2)
    convert h1.add h2 using 1
    ring
  have hEq :
      Vfast / (Vrough + Vfast) ^ 2 *
        (mvDeltaRough F CF vegaRough ρ ν lamV EjC Ej2 -
          mvDeltaFast F CF vegaFast ρ ν lamV EjC Ej2) =
      (ρ * ν / (F * (1 + lamV * Ej2))) * (Vfast / (Vrough + Vfast) ^ 2) *
        (vegaRough - vegaFast) := by
    unfold mvDeltaRough mvDeltaFast
    field_simp [hF, hVtot, hden]
    ring
  rw [hEq] at hlin
  refine hlin.congr_of_eventuallyEq ?_
  have hopen : IsOpen {Vr : ℝ | Vr + Vfast ≠ 0} :=
    isOpen_ne.preimage (continuous_id.add continuous_const)
  filter_upwards [hopen.mem_nhds hVtot] with Vr hVr
  exact mv_delta_two_scale_convex_combination hF hVr CF vegaRough vegaFast ρ ν lamV EjC Ej2 hden

/-- Conditional non-vanishing of the fixed-Greeks rough-variance partial derivative coefficient
(at fixed fast variance) whenever
$F \ne 0$, $V^{\mathrm{rough}} + V^{\mathrm{fast}} \ne 0$, $V^{\mathrm{fast}} \ne 0$,
$1 + \lambda_v E_{J^2} \ne 0$, $\rho \ne 0$, $\nu \ne 0$, and
$\mathcal{V}^{\mathrm{rough}} \ne \mathcal{V}^{\mathrm{fast}}$. -/
theorem mv_delta_two_scale_deriv_Vrough_ne_zero {F Vrough Vfast ρ ν vegaRough vegaFast lamV Ej2 : ℝ}
    (hF : F ≠ 0) (hVtot : Vrough + Vfast ≠ 0) (hVf : Vfast ≠ 0)
    (hρ : ρ ≠ 0) (hν : ν ≠ 0) (hvg : vegaRough ≠ vegaFast) (hden : 1 + lamV * Ej2 ≠ 0) :
    (ρ * ν / (F * (1 + lamV * Ej2))) * (Vfast / (Vrough + Vfast) ^ 2) *
      (vegaRough - vegaFast) ≠ 0 := by
  have h1 : ρ * ν / (F * (1 + lamV * Ej2)) ≠ 0 :=
    div_ne_zero (mul_ne_zero hρ hν) (mul_ne_zero hF hden)
  have h2 : Vfast / (Vrough + Vfast) ^ 2 ≠ 0 :=
    div_ne_zero hVf (pow_ne_zero 2 hVtot)
  have h3 : vegaRough - vegaFast ≠ 0 := sub_ne_zero.mpr hvg
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-! ### Exact Exponential Jump-Expectation Moment Formulas (Lebesgue Integrals) -/

/-- Exact normalization $\int_0^\infty \frac{1}{\mu} e^{-x/\mu}\,dx = 1$ for $\mu > 0$. -/
theorem exp_density_integral_one {μ : ℝ} (hμ : 0 < μ) :
    ∫ x in Set.Ioi (0 : ℝ), expJumpDensity μ x = 1 := by
  unfold expJumpDensity
  rw [integral_const_mul]
  have ha : -(1 / μ) < 0 := by
    have : 0 < 1 / μ := one_div_pos.mpr hμ
    linarith
  rw [integral_exp_mul_Ioi ha 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hμ.ne']

/-- Exact real Laplace transform $\int_0^\infty e^{-c x} \frac{1}{\mu} e^{-x/\mu}\,dx = \frac{1}{1 + c\mu}$
for $\mu > 0$ and $1 + c\mu > 0$. -/
theorem exp_jump_laplace_real {μ c : ℝ} (hμ : 0 < μ) (hc : 0 < 1 + c * μ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x) * expJumpDensity μ x = 1 / (1 + c * μ) := by
  have ha : -(c + 1 / μ) < 0 := by
    have : c + 1 / μ = (1 + c * μ) / μ := by field_simp [hμ.ne']; ring
    rw [this]
    have := div_pos hc hμ
    linarith
  have heq : (fun x : ℝ => Real.exp (-c * x) * expJumpDensity μ x) =
      fun x : ℝ => (1 / μ) * Real.exp (-(c + 1 / μ) * x) := by
    ext x
    unfold expJumpDensity
    have hmul : Real.exp (-c * x) * Real.exp (-(1 / μ) * x) = Real.exp (-(c + 1 / μ) * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [show Real.exp (-c * x) * ((1 / μ) * Real.exp (-(1 / μ) * x)) =
      (1 / μ) * (Real.exp (-c * x) * Real.exp (-(1 / μ) * x)) by ring, hmul]
  rw [heq, integral_const_mul, integral_exp_mul_Ioi ha 0]
  simp only [mul_zero, Real.exp_zero]
  have hne : 1 + c * μ ≠ 0 := hc.ne'
  field_simp [hμ.ne', hne]
  ring

/-- Exact complex characteristic function of negative exponential crash jumps $J \sim -\mathrm{Exp}(1/\mu_J)$:
$\mathbb{E}[e^{i u J}] = \int_0^\infty e^{-i u x} \frac{1}{\mu_J} e^{-x/\mu_J}\,dx = \frac{1}{1 + i u \mu_J}$
for all $\mu_J > 0$ and $u \in \mathbb{C}$ with $\operatorname{Im}(u) < 1 / \mu_J$. -/
theorem exp_jump_char_func {μ : ℝ} (hμ : 0 < μ) {u : ℂ} (hu : u.im < 1 / μ) :
    ∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * u * (x : ℂ)) * ((expJumpDensity μ x : ℝ) : ℂ) =
      1 / (1 + Complex.I * u * (μ : ℂ)) := by
  set a : ℂ := -Complex.I * u - ((1 / μ : ℝ) : ℂ)
  have ha_re : a.re < 0 := by
    simp only [a, neg_mul, Complex.sub_re, Complex.neg_re, Complex.I_mul_re,
      Complex.ofReal_re, neg_neg]
    linarith
  have heq :
      (fun x : ℝ => Complex.exp (-Complex.I * u * (x : ℂ)) * ((expJumpDensity μ x : ℝ) : ℂ)) =
        fun x : ℝ => ((1 / μ : ℝ) : ℂ) * Complex.exp (a * (x : ℂ)) := by
    ext x
    unfold expJumpDensity
    push_cast
    rw [← mul_assoc, mul_comm (Complex.exp _) ((1 / (μ : ℂ))), mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [a, Complex.ofReal_div, Complex.ofReal_one]
    ring
  rw [heq, integral_const_mul, integral_exp_mul_complex_Ioi ha_re 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hden : (1 : ℂ) + Complex.I * u * (μ : ℂ) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_sub, mul_zero, sub_zero,
      Complex.zero_re] at hre
    have hlt : u.im * μ < 1 := (lt_div_iff₀ hμ).mp hu
    linarith
  have ha_eq : a = -((1 + Complex.I * u * (μ : ℂ)) / (μ : ℂ)) := by
    simp only [a, Complex.ofReal_div, Complex.ofReal_one]
    field_simp [hμc]
    ring
  rw [ha_eq]
  simp only [Complex.ofReal_div, Complex.ofReal_one]
  field_simp [hμc, hden]

/-- **Exact First Moment of Negative Exponential Crash Jumps (`exp_jump_first_moment`):**
For $J \sim -\mathrm{Exp}(1/\mu_J)$ ($\mu_J > 0$),
$$\mathbb{E}[e^J - 1] = \int_0^\infty (e^{-x} - 1)\,\frac{1}{\mu_J} e^{-x/\mu_J}\,dx = -\frac{\mu_J}{1 + \mu_J}.$$ -/
theorem exp_jump_first_moment {μ : ℝ} (hμ : 0 < μ) :
    ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) - 1) * expJumpDensity μ x = -μ / (1 + μ) := by
  have hint1 : IntegrableOn (fun x : ℝ => Real.exp (-1 * x) * expJumpDensity μ x) (Set.Ioi 0) := by
    have heq : (fun x : ℝ => Real.exp (-1 * x) * expJumpDensity μ x) =
        fun x : ℝ => (1 / μ) * Real.exp (-(1 + 1 / μ) * x) := by
      ext x; unfold expJumpDensity
      rw [← mul_assoc, mul_comm (Real.exp _) (1 / μ), mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [heq]
    have ha : -(1 + 1 / μ) < 0 := by have := one_div_pos.mpr hμ; linarith
    exact (integrableOn_exp_mul_Ioi ha 0).const_mul (1 / μ)
  have hint0 : IntegrableOn (fun x : ℝ => expJumpDensity μ x) (Set.Ioi 0) := by
    unfold expJumpDensity
    have ha : -(1 / μ) < 0 := by have := one_div_pos.mpr hμ; linarith
    exact (integrableOn_exp_mul_Ioi ha 0).const_mul (1 / μ)
  have hsplit : (fun x : ℝ => (Real.exp (-x) - 1) * expJumpDensity μ x) =
      fun x : ℝ => Real.exp (-1 * x) * expJumpDensity μ x - expJumpDensity μ x := by
    ext x; simp [sub_mul]
  rw [hsplit, integral_sub hint1 hint0, exp_jump_laplace_real hμ (by linarith),
      exp_density_integral_one hμ]
  have h1 : 1 + μ ≠ 0 := by linarith
  field_simp [h1]
  ring

/-- **Exact Second Moment of Negative Exponential Crash Jumps (`exp_jump_second_moment`):**
For $J \sim -\mathrm{Exp}(1/\mu_J)$ ($\mu_J > 0$),
$$\mathbb{E}[(e^J - 1)^2] = \int_0^\infty (e^{-x} - 1)^2\,\frac{1}{\mu_J} e^{-x/\mu_J}\,dx
  = \frac{2\mu_J^2}{(1 + \mu_J)(1 + 2\mu_J)}.$$ -/
theorem exp_jump_second_moment {μ : ℝ} (hμ : 0 < μ) :
    ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) - 1) ^ 2 * expJumpDensity μ x =
      2 * μ ^ 2 / ((1 + μ) * (1 + 2 * μ)) := by
  have hint_c : ∀ c : ℝ, 0 ≤ c →
      IntegrableOn (fun x : ℝ => Real.exp (-c * x) * expJumpDensity μ x) (Set.Ioi 0) := by
    intro c hc
    have heq : (fun x : ℝ => Real.exp (-c * x) * expJumpDensity μ x) =
        fun x : ℝ => (1 / μ) * Real.exp (-(c + 1 / μ) * x) := by
      ext x; unfold expJumpDensity
      rw [← mul_assoc, mul_comm (Real.exp _) (1 / μ), mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [heq]
    have ha : -(c + 1 / μ) < 0 := by have := one_div_pos.mpr hμ; linarith
    exact (integrableOn_exp_mul_Ioi ha 0).const_mul (1 / μ)
  have hint2 := hint_c 2 (by norm_num)
  have hint1 := (hint_c 1 (by norm_num)).const_mul (2 : ℝ)
  have hint0 : IntegrableOn (fun x : ℝ => expJumpDensity μ x) (Set.Ioi 0) := by
    simpa using hint_c 0 le_rfl
  have hsplit : (fun x : ℝ => (Real.exp (-x) - 1) ^ 2 * expJumpDensity μ x) =
      fun x : ℝ =>
        (Real.exp (-2 * x) * expJumpDensity μ x -
          2 * (Real.exp (-1 * x) * expJumpDensity μ x)) +
        expJumpDensity μ x := by
    ext x
    have hsq : Real.exp (-x) ^ 2 = Real.exp (-2 * x) := by
      rw [sq, ← Real.exp_add]
      congr 1; ring
    have he1 : Real.exp (-1 * x) = Real.exp (-x) := by congr 1; ring
    rw [he1]
    linear_combination hsq * expJumpDensity μ x
  rw [hsplit, integral_add (hint2.fun_sub hint1) hint0, integral_sub hint2 hint1,
      integral_const_mul,
      exp_jump_laplace_real hμ (by linarith),
      exp_jump_laplace_real hμ (by linarith),
      exp_density_integral_one hμ]
  have h1 : 1 + μ ≠ 0 := by linarith
  have h2 : 1 + 2 * μ ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

/-- Strict positivity of $\mathbb{E}[(e^J - 1)^2]$ and non-vanishing of the MV denominator
$1 + \lambda_v \mathbb{E}[(e^J - 1)^2] \ge 1 > 0$ for all $\mu_J > 0$ and $\lambda_v \ge 0$. -/
theorem exp_jump_second_moment_pos {μ : ℝ} (hμ : 0 < μ) :
    0 < 2 * μ ^ 2 / ((1 + μ) * (1 + 2 * μ)) :=
  div_pos (mul_pos two_pos (sq_pos_of_pos hμ)) (mul_pos (by linarith) (by linarith))

theorem mv_denom_pos_of_exp_jump {lamV μ : ℝ} (hlam : 0 ≤ lamV) (hμ : 0 < μ) :
    0 < 1 + lamV * (2 * μ ^ 2 / ((1 + μ) * (1 + 2 * μ))) := by
  have h2 := exp_jump_second_moment_pos hμ
  nlinarith

/-- Exact first moment of upward exponential jumps $J_{\mathrm{up}} \sim \mathrm{Exp}(1/\mu_{\mathrm{up}})$
(`MS-ARJ-DE`), requiring $\mu_{\mathrm{up}} < 1$:
$\mathbb{E}[e^{J_{\mathrm{up}}} - 1] = \frac{\mu_{\mathrm{up}}}{1 - \mu_{\mathrm{up}}}$. -/
theorem exp_up_jump_first_moment {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∫ x in Set.Ioi (0 : ℝ), (Real.exp x - 1) * expJumpDensity μ x = μ / (1 - μ) := by
  have hint1 : IntegrableOn (fun x : ℝ => Real.exp (-(-1 : ℝ) * x) * expJumpDensity μ x) (Set.Ioi 0) := by
    have heq : (fun x : ℝ => Real.exp (-(-1 : ℝ) * x) * expJumpDensity μ x) =
        fun x : ℝ => (1 / μ) * Real.exp (-((-1 : ℝ) + 1 / μ) * x) := by
      ext x; unfold expJumpDensity
      rw [← mul_assoc, mul_comm (Real.exp _) (1 / μ), mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [heq]
    have ha : -((-1 : ℝ) + 1 / μ) < 0 := by
      have : (-1 : ℝ) + 1 / μ = (1 - μ) / μ := by field_simp [hμ0.ne']; ring
      rw [this]; have := div_pos (sub_pos.mpr hμ1) hμ0; linarith
    exact (integrableOn_exp_mul_Ioi ha 0).const_mul (1 / μ)
  have hint0 : IntegrableOn (fun x : ℝ => expJumpDensity μ x) (Set.Ioi 0) := by
    unfold expJumpDensity
    have ha : -(1 / μ) < 0 := by have := one_div_pos.mpr hμ0; linarith
    exact (integrableOn_exp_mul_Ioi ha 0).const_mul (1 / μ)
  have hsplit : (fun x : ℝ => (Real.exp x - 1) * expJumpDensity μ x) =
      fun x : ℝ => Real.exp (-(-1 : ℝ) * x) * expJumpDensity μ x - expJumpDensity μ x := by
    ext x; simp [sub_mul]
  rw [hsplit, integral_sub hint1 hint0, exp_jump_laplace_real hμ0 (by linarith),
      exp_density_integral_one hμ0]
  have h1 : 1 - μ ≠ 0 := by linarith
  have h1' : 1 + (-1 : ℝ) * μ = 1 - μ := by ring
  rw [h1']
  field_simp [h1]
  ring

/-- Exact second moment of upward exponential jumps $J_{\mathrm{up}} \sim \mathrm{Exp}(1/\mu_{\mathrm{up}})$
(`MS-ARJ-DE`), requiring $\mu_{\mathrm{up}} < 1/2$:
$\mathbb{E}[(e^{J_{\mathrm{up}}} - 1)^2] = \frac{2\mu_{\mathrm{up}}^2}{(1 - \mu_{\mathrm{up}})(1 - 2\mu_{\mathrm{up}})}$. -/
theorem exp_up_jump_second_moment {μ : ℝ} (hμ0 : 0 < μ) (hμ_half : μ < 1 / 2) :
    ∫ x in Set.Ioi (0 : ℝ), (Real.exp x - 1) ^ 2 * expJumpDensity μ x =
      2 * μ ^ 2 / ((1 - μ) * (1 - 2 * μ)) := by
  have hint_c : ∀ c : ℝ, 0 < 1 + c * μ →
      IntegrableOn (fun x : ℝ => Real.exp (-c * x) * expJumpDensity μ x) (Set.Ioi 0) := by
    intro c hc
    have heq : (fun x : ℝ => Real.exp (-c * x) * expJumpDensity μ x) =
        fun x : ℝ => (1 / μ) * Real.exp (-(c + 1 / μ) * x) := by
      ext x; unfold expJumpDensity
      rw [← mul_assoc, mul_comm (Real.exp _) (1 / μ), mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [heq]
    have ha : -(c + 1 / μ) < 0 := by
      have : c + 1 / μ = (1 + c * μ) / μ := by field_simp [hμ0.ne']; ring
      rw [this]; have := div_pos hc hμ0; linarith
    exact (integrableOn_exp_mul_Ioi ha 0).const_mul (1 / μ)
  have hint2 := hint_c (-2) (by linarith)
  have hint1 := (hint_c (-1) (by linarith)).const_mul (2 : ℝ)
  have hint0 : IntegrableOn (fun x : ℝ => expJumpDensity μ x) (Set.Ioi 0) := by
    simpa using hint_c 0 (by norm_num)
  have hsplit : (fun x : ℝ => (Real.exp x - 1) ^ 2 * expJumpDensity μ x) =
      fun x : ℝ =>
        (Real.exp (-(-2 : ℝ) * x) * expJumpDensity μ x -
          2 * (Real.exp (-(-1 : ℝ) * x) * expJumpDensity μ x)) +
        expJumpDensity μ x := by
    ext x
    have hsq : Real.exp x ^ 2 = Real.exp (-(-2 : ℝ) * x) := by
      rw [sq, ← Real.exp_add]
      congr 1; ring
    have he1 : Real.exp (-(-1 : ℝ) * x) = Real.exp x := by congr 1; ring
    rw [he1]
    linear_combination hsq * expJumpDensity μ x
  rw [hsplit, integral_add (hint2.fun_sub hint1) hint0, integral_sub hint2 hint1,
      integral_const_mul,
      exp_jump_laplace_real hμ0 (by linarith),
      exp_jump_laplace_real hμ0 (by linarith),
      exp_density_integral_one hμ0]
  have h1 : 1 - μ ≠ 0 := by linarith
  have h2 : 1 - 2 * μ ≠ 0 := by linarith
  have h1' : 1 + (-1 : ℝ) * μ = 1 - μ := by ring
  have h2' : 1 + (-2 : ℝ) * μ = 1 - 2 * μ := by ring
  rw [h1', h2']
  field_simp [h1, h2]
  ring

/-! ### Single-Riccati-Solve Factor Vegas, COS Accumulators, & Cube-Root No-Trade Band -/

/-- **Exact Factor Derivative w.r.t. $Y^{(k)}$ (`affineCharFunc_hasDerivAt_Y`):**
$\frac{\partial \varphi}{\partial Y^{(k)}} = c_k \psi_k\,\varphi$. -/
theorem affineCharFunc_hasDerivAt_Y {K : ℕ} (φ Dfast : ℂ) (c ψ Y : Fin K → ℂ) (Vfast : ℂ)
    (k : Fin K) :
    HasDerivAt (fun y : ℂ => affineCharFunc φ Dfast c ψ (Function.update Y k y) Vfast)
      (c k * ψ k * affineCharFunc φ Dfast c ψ Y Vfast) (Y k) := by
  have hsum : ∀ y : ℂ,
      (∑ j : Fin K, c j * ψ j * Function.update Y k y j) =
        c k * ψ k * y + ∑ j ∈ Finset.univ.erase k, c j * ψ j * Y j := by
    intro y
    rw [← Finset.add_sum_erase Finset.univ (fun j : Fin K => c j * ψ j * Function.update Y k y j)
      (Finset.mem_univ k)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hfun : (fun y : ℂ => affineCharFunc φ Dfast c ψ (Function.update Y k y) Vfast) =
      fun y : ℂ =>
        Complex.exp (φ + (c k * ψ k * y + ∑ j ∈ Finset.univ.erase k, c j * ψ j * Y j) +
          Dfast * Vfast) := by
    ext y; unfold affineCharFunc; rw [hsum y]
  rw [hfun]
  have hlin : HasDerivAt
      (fun y : ℂ => φ + (c k * ψ k * y + ∑ j ∈ Finset.univ.erase k, c j * ψ j * Y j) + Dfast * Vfast)
      (c k * ψ k) (Y k) := by
    have h1 : HasDerivAt (fun y : ℂ => c k * ψ k * y) (c k * ψ k) (Y k) := by
      simpa using (hasDerivAt_id (Y k)).const_mul (c k * ψ k)
    have h2 := h1.add_const (∑ j ∈ Finset.univ.erase k, c j * ψ j * Y j)
    have h3 := (hasDerivAt_const (Y k) φ).add h2
    have h4 := h3.add_const (Dfast * Vfast)
    simpa using h4
  have hexp := hlin.cexp
  convert hexp using 1
  unfold affineCharFunc
  rw [← hsum (Y k), Function.update_eq_self, mul_comm]

/-- **Single-Solve Rough Vega Sum Identity (`affineCharFunc_sum_Y_deriv`):**
$\sum_{k=0}^{K-1} (c_k \psi_k\,\varphi) = (\sum_{k=0}^{K-1} c_k \psi_k)\,\varphi = W\,\varphi$. -/
theorem affineCharFunc_sum_Y_deriv {K : ℕ} (φ Dfast : ℂ) (c ψ Y : Fin K → ℂ) (Vfast : ℂ) :
    (∑ k : Fin K, c k * ψ k * affineCharFunc φ Dfast c ψ Y Vfast) =
      (∑ k : Fin K, c k * ψ k) * affineCharFunc φ Dfast c ψ Y Vfast := by
  rw [Finset.sum_mul]

/-- **Exact Factor Derivative w.r.t. $V^{\mathrm{fast}}$ (`affineCharFunc_hasDerivAt_Vfast`):**
$\frac{\partial \varphi}{\partial V^{\mathrm{fast}}} = D_{\mathrm{fast}}\,\varphi$. -/
theorem affineCharFunc_hasDerivAt_Vfast {K : ℕ} (φ Dfast : ℂ) (c ψ Y : Fin K → ℂ) (Vfast : ℂ) :
    HasDerivAt (fun vf : ℂ => affineCharFunc φ Dfast c ψ Y vf)
      (Dfast * affineCharFunc φ Dfast c ψ Y Vfast) Vfast := by
  unfold affineCharFunc
  have hlin : HasDerivAt
      (fun vf : ℂ => φ + (∑ j : Fin K, c j * ψ j * Y j) + Dfast * vf)
      Dfast Vfast := by
    have h1 : HasDerivAt (fun vf : ℂ => Dfast * vf) (Dfast * 1) Vfast :=
      (hasDerivAt_id Vfast).const_mul Dfast
    rw [mul_one] at h1
    exact h1.const_add (φ + ∑ j : Fin K, c j * ψ j * Y j)
  have hexp := hlin.cexp
  convert hexp using 1
  ring

theorem ntbHalfWidth_nonneg {cNtb κTc : ℝ} (hc : 0 ≤ cNtb) (hκ : 0 ≤ κTc) (F Γ : ℝ) :
    0 ≤ ntbHalfWidth cNtb κTc F Γ := by
  unfold ntbHalfWidth
  exact mul_nonneg hc (Real.rpow_nonneg (mul_nonneg hκ (sq_nonneg _)) _)

/-- Exact scale invariance of the cube-root no-trade-band half-width: under unit rescaling
$F \mapsto \alpha F$ and $\Gamma = \partial_F^2 C \mapsto \Gamma / \alpha$ ($\alpha \ne 0$),
the dollar-gamma product $F \Gamma$ and hence $\delta_{\mathrm{NTB}}$ are strictly invariant. -/
theorem ntbHalfWidth_scale_invariant (cNtb κTc F Γ : ℝ) {α : ℝ} (hα : α ≠ 0) :
    ntbHalfWidth cNtb κTc (α * F) (Γ / α) = ntbHalfWidth cNtb κTc F Γ := by
  unfold ntbHalfWidth
  have hprod : α * F * (Γ / α) = F * Γ := by
    calc
      α * F * (Γ / α) = F * ((Γ / α) * α) := by ring
      _ = F * Γ := by rw [div_mul_cancel₀ Γ hα]
  rw [hprod]

/-- The clamped hedge holding always lies inside the target band $[\Delta - \delta, \Delta + \delta]$. -/
theorem ntbClamp_mem_band (hPrev Δ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Δ - δ ≤ ntbClamp hPrev Δ δ ∧ ntbClamp hPrev Δ δ ≤ Δ + δ := by
  unfold ntbClamp
  refine ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩

/-- Exact no-trade property: `ntbClamp hPrev Δ δ = hPrev` iff $|h_{\mathrm{prev}} - \Delta| \le \delta$. -/
theorem ntbClamp_eq_self_iff (hPrev Δ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ntbClamp hPrev Δ δ = hPrev ↔ |hPrev - Δ| ≤ δ := by
  rw [abs_le]
  constructor
  · intro h
    have hband := ntbClamp_mem_band hPrev Δ hδ
    rw [h] at hband
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    unfold ntbClamp
    rw [max_eq_left (by linarith), min_eq_left (by linarith)]

/-- **Section 3.3 — Single-Solve Differentiated COS-Sum Accumulator Identity:**
For every finite COS truncation order $N \in \mathbb{N}$, mode count $K \in \mathbb{N}$, fixed
real cosine payoff weights $v : \mathrm{Fin}\,N \to \mathbb{R}$, complex phases
$\mathrm{phase} : \mathrm{Fin}\,N \to \mathbb{C}$, Riccati outputs
$\phi, D_{\mathrm{fast}} : \mathrm{Fin}\,N \to \mathbb{C}$ and
$\psi : \mathrm{Fin}\,N \to \mathrm{Fin}\,K \to \mathbb{C}$, lift weights
$c : \mathrm{Fin}\,K \to \mathbb{C}$, and real factor states $Y : \mathrm{Fin}\,K \to \mathbb{R}$,
$V^{\mathrm{fast}} : \mathbb{R}$:
1. For each $k \in \mathrm{Fin}\,K$, the partial derivative $\partial_{Y^{(k)}} C_{\mathrm{COS}}$
   exists and equals
   $\sum_{m=0}^{N-1} v_m \operatorname{Re}(\mathrm{phase}_m \cdot c_k \psi_{m,k}\,\varphi_m)$.
2. Summing those $K$ partial derivatives over $k \in \mathrm{Fin}\,K$ collapses identically into the
   single rough-factor COS accumulator
   $\sum_{m=0}^{N-1} v_m \operatorname{Re}(\mathrm{phase}_m \cdot W_m\,\varphi_m)$
   where $W_m = \sum_{k=0}^{K-1} c_k \psi_{m,k} = \mathrm{weightedSum}\,c\,(\psi\,m)$.
3. The partial derivative $\partial_{V^{\mathrm{fast}}} C_{\mathrm{COS}}$ exists and equals the
   single fast-factor COS accumulator
   $\sum_{m=0}^{N-1} v_m \operatorname{Re}(\mathrm{phase}_m \cdot D_{\mathrm{fast},m}\,\varphi_m)$. -/
theorem cosSumPrice_single_solve_accumulators {N K : ℕ} (v : Fin N → ℝ)
    (phase φ Dfast : Fin N → ℂ) (c : Fin K → ℂ) (ψ : Fin N → Fin K → ℂ)
    (Y : Fin K → ℝ) (Vfast : ℝ) :
    (∀ k : Fin K,
      HasDerivAt
        (fun y : ℝ => cosSumPrice v phase φ Dfast c ψ (Function.update Y k y) Vfast)
        (∑ m : Fin N, v m *
          (phase m * (c k * ψ m k *
            affineCharFunc (φ m) (Dfast m) c (ψ m) (fun j => (Y j : ℂ)) (Vfast : ℂ))).re)
        (Y k)) ∧
    ((∑ k : Fin K, ∑ m : Fin N, v m *
        (phase m * (c k * ψ m k *
          affineCharFunc (φ m) (Dfast m) c (ψ m) (fun j => (Y j : ℂ)) (Vfast : ℂ))).re) =
      ∑ m : Fin N, v m *
        (phase m * (weightedSum c (ψ m) *
          affineCharFunc (φ m) (Dfast m) c (ψ m) (fun j => (Y j : ℂ)) (Vfast : ℂ))).re) ∧
    HasDerivAt
      (fun vf : ℝ => cosSumPrice v phase φ Dfast c ψ Y vf)
      (∑ m : Fin N, v m *
        (phase m * (Dfast m *
          affineCharFunc (φ m) (Dfast m) c (ψ m) (fun j => (Y j : ℂ)) (Vfast : ℂ))).re)
      Vfast := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have hupd : ∀ y : ℝ,
        (fun j : Fin K => (Function.update Y k y j : ℂ)) =
          Function.update (fun j : Fin K => (Y j : ℂ)) k (y : ℂ) := by
      intro y
      funext j
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [Function.update_of_ne hjk]
    have hfun : (fun y : ℝ => cosSumPrice v phase φ Dfast c ψ (Function.update Y k y) Vfast) =
        fun y : ℝ => ∑ m : Fin N, v m *
          (phase m * affineCharFunc (φ m) (Dfast m) c (ψ m)
            (Function.update (fun j : Fin K => (Y j : ℂ)) k (y : ℂ)) (Vfast : ℂ)).re := by
      funext y
      unfold cosSumPrice
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [hupd y]
    rw [hfun]
    refine HasDerivAt.fun_sum (fun m _ => ?_)
    have hcf : HasDerivAt
        (fun y : ℝ => affineCharFunc (φ m) (Dfast m) c (ψ m)
          (Function.update (fun j : Fin K => (Y j : ℂ)) k (y : ℂ)) (Vfast : ℂ))
        (c k * ψ m k *
          affineCharFunc (φ m) (Dfast m) c (ψ m) (fun j => (Y j : ℂ)) (Vfast : ℂ))
        (Y k) :=
      (affineCharFunc_hasDerivAt_Y (φ m) (Dfast m) c (ψ m) (fun j => (Y j : ℂ))
        (Vfast : ℂ) k).comp_ofReal
    have hmul : HasDerivAt
        (fun y : ℝ => phase m * affineCharFunc (φ m) (Dfast m) c (ψ m)
          (Function.update (fun j : Fin K => (Y j : ℂ)) k (y : ℂ)) (Vfast : ℂ))
        (phase m * (c k * ψ m k *
          affineCharFunc (φ m) (Dfast m) c (ψ m) (fun j => (Y j : ℂ)) (Vfast : ℂ)))
        (Y k) :=
      hcf.const_mul (phase m)
    have hre : HasDerivAt
        (fun y : ℝ => (phase m * affineCharFunc (φ m) (Dfast m) c (ψ m)
          (Function.update (fun j : Fin K => (Y j : ℂ)) k (y : ℂ)) (Vfast : ℂ)).re)
        (phase m * (c k * ψ m k *
          affineCharFunc (φ m) (Dfast m) c (ψ m) (fun j => (Y j : ℂ)) (Vfast : ℂ))).re
        (Y k) := by
      simpa only [Function.comp_def, Complex.reCLM_apply] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt (Y k) hmul
    exact hre.const_mul (v m)
  · calc
      (∑ k : Fin K, ∑ m : Fin N, v m *
          (phase m * (c k * ψ m k *
            affineCharFunc (φ m) (Dfast m) c (ψ m) (fun j => (Y j : ℂ)) (Vfast : ℂ))).re)
        = ∑ m : Fin N, ∑ k : Fin K, v m *
            (phase m * (c k * ψ m k *
              affineCharFunc (φ m) (Dfast m) c (ψ m) (fun j => (Y j : ℂ)) (Vfast : ℂ))).re :=
          Finset.sum_comm
      _ = ∑ m : Fin N, v m * ∑ k : Fin K,
            (phase m * (c k * ψ m k *
              affineCharFunc (φ m) (Dfast m) c (ψ m) (fun j => (Y j : ℂ)) (Vfast : ℂ))).re := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [← Finset.mul_sum]
      _ = ∑ m : Fin N, v m *
            (∑ k : Fin K, phase m * (c k * ψ m k *
              affineCharFunc (φ m) (Dfast m) c (ψ m) (fun j => (Y j : ℂ)) (Vfast : ℂ))).re := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [← Complex.re_sum]
      _ = ∑ m : Fin N, v m *
            (phase m * ∑ k : Fin K, c k * ψ m k *
              affineCharFunc (φ m) (Dfast m) c (ψ m) (fun j => (Y j : ℂ)) (Vfast : ℂ)).re := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [← Finset.mul_sum]
      _ = ∑ m : Fin N, v m *
            (phase m * (weightedSum c (ψ m) *
              affineCharFunc (φ m) (Dfast m) c (ψ m) (fun j => (Y j : ℂ)) (Vfast : ℂ))).re := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [affineCharFunc_sum_Y_deriv]
          rfl
  · unfold cosSumPrice
    refine HasDerivAt.fun_sum (fun m _ => ?_)
    have hcf : HasDerivAt
        (fun vf : ℝ => affineCharFunc (φ m) (Dfast m) c (ψ m)
          (fun j => (Y j : ℂ)) (vf : ℂ))
        (Dfast m *
          affineCharFunc (φ m) (Dfast m) c (ψ m) (fun j => (Y j : ℂ)) (Vfast : ℂ))
        Vfast :=
      (affineCharFunc_hasDerivAt_Vfast (φ m) (Dfast m) c (ψ m) (fun j => (Y j : ℂ))
        (Vfast : ℂ)).comp_ofReal
    have hmul : HasDerivAt
        (fun vf : ℝ => phase m * affineCharFunc (φ m) (Dfast m) c (ψ m)
          (fun j => (Y j : ℂ)) (vf : ℂ))
        (phase m * (Dfast m *
          affineCharFunc (φ m) (Dfast m) c (ψ m) (fun j => (Y j : ℂ)) (Vfast : ℂ)))
        Vfast :=
      hcf.const_mul (phase m)
    have hre : HasDerivAt
        (fun vf : ℝ => (phase m * affineCharFunc (φ m) (Dfast m) c (ψ m)
          (fun j => (Y j : ℂ)) (vf : ℂ)).re)
        (phase m * (Dfast m *
          affineCharFunc (φ m) (Dfast m) c (ψ m) (fun j => (Y j : ℂ)) (Vfast : ℂ))).re
        Vfast := by
      simpa only [Function.comp_def, Complex.reCLM_apply] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt Vfast hmul
    exact hre.const_mul (v m)

end OptionPricingMSARJ
