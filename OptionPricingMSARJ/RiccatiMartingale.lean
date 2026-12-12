/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptionPricingMSARJ.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Two-Scale Affine `MS-ARJ` Riccati System, Martingale Conservation,
Nested Limits, & Split-Linear A-Stability of the IET Integrator

Pure-kernel Lean 4 formalization of the Riccati ODE, martingale conservation, nested limit,
and IET integrator properties for the Multi-Scale Affine Rough-Jump (`MS-ARJ`) framework:

1. **Standardized $Y$-Basis Two-Scale Affine Riccati System (`MS-ARJ` & `MS-ARJ-DE`):**
   Formalizes the variance-proportional negative-exponential crash jump Laplace exponent
   $\Psi_J(u) = \frac{1}{1 + i u \mu_J} - 1 - i u \kappa_J$ ($\kappa_J = -\frac{\mu_J}{1 + \mu_J}$),
   the double-exponential upward component (`MS-ARJ-DE`, requiring $\mu_{J,\mathrm{up}} < 1$),
   the scalar quadratic generator $F(u, w) = \alpha_0(u) + \alpha_1(u) w + \alpha_2 w^2$, the
   $K$-dimensional lifted rough Riccati RHS `riccatiRHS_rough`, the fast-shock CIR RHS
   `riccatiRHS_fast` with closed-form solution `cirFastD` (`cirFastD_hasDerivAt`), and the
   constant-term ODE `riccatiRHS_phi`.
2. **Exact Algebraic $Y$-Basis Drift-Residual Cancellation:**
   Proves over `ℂ` for every $K \in \mathbb{N}$ (`y_basis_ito_drift_zero`,
   `y_basis_ito_drift_zero_DE`) exact algebraic cancellation of the defined drift-residual
   expressions (`itoDriftResidual`, `itoDriftResidualDE`) whenever the Riccati
   RHS relations hold. The stochastic interpretation as zero instantaneous Kolmogorov/Itô
   drift of the exponential-affine process
   $M_t = \exp(i u X_t + \phi(\tau) + \sum_{j=0}^{K-1} c_j \psi_j(\tau) Y_t^{(j)} + D_{\mathrm{fast}}(\tau) V_t^{\mathrm{fast}})$
   applies separately to the assumed stochastic model on the convergent analytic strip where
   the jump-mark expectation converges (outside that strip, e.g., downward exponential jumps
   with $\mu_J = 1$ at $u = i$, the jump expectation diverges even though the totalized
   rational Riccati expressions remain defined in Lean).
3. **Conditional Martingale Conservation & Discrete IET Step Preservation (`u = -i`):**
   (i) Under `hμ : 1 + μJ ≠ 0` (`riccati_martingale_fixed_point`, plus `1 - μJUp ≠ 0` in `_DE`),
   $\alpha_0(-i) = 0$, $F(-i, 0) = 0$, and all Riccati RHS vanish at $\psi \equiv 0, D_{\mathrm{fast}} \equiv 0$;
   (ii) under `hμ` and `0 < (γFast - ρ * ν).re`, `cirFastD_neg_I` proves `cirFastD = 0`;
   (iii) under nonzero Citardauq denominator (`hdenom`), `ietStep_satisfies_quadratic` collapses the
   $K$-dimensional IET step to a scalar quadratic; (iv) under `hμ` and any schedule `dt` (totalized
   division), `iet_step_preserves_martingale` and `iet_run_preserves_martingale` preserve zero state
   and $\exp(\phi^n) = 1$, with classical nonzero step denominators via `iet_step_martingale_denom_ne_zero`.
4. **Exact Nested Limits:**
   Recovers exact **Heston (1993)** (`heston_riccati_exact_limit`,
   `heston_riccati_exact_limit_via_rate`), the **Black–Scholes–Merton (1973)** constant-term
   $\phi$-ODE identity (`bsm_riccati_phi_rhs_exact`, `bsm_exact_char_exponent`; not a recovery
   of the complete affine characteristic function), and **Bates-SVJ-VP**
   (`bates_vp_riccati_exact_limit`).
5. **Split-Linear A-Stability of the IET Integrator:**
   Proves positivity of IET quadrature weights (`ietW1_pos`, `ietW2_pos`, `ietGamma_pos`),
   strict contraction in $(0, 1)$ for pure real decay (`iet_pure_decay_in_unit_interval`), and
   full complex left-half-plane A-stability `‖ietAmplification z ζ‖ < 1` for every $z > 0$ and
   every $\zeta \in \mathbb{C}$ with $\operatorname{Re}(\zeta) \le 0$
   (`iet_unconditional_A_stability`, `iet_trapezoidal_A_stability`).
-/

@[expose] public section

namespace OptionPricingMSARJ

open Finset

/-! ### Exact Closed-Form CIR Fast-Shock Formula `cirFastD` (definitions in `Defs.lean`) -/

-- Algebraic initial-value identity `cirFastD ... 0 = 0` over all of `ℂ` (including via totalized division at singular parameters; classical trap evaluation requires the three nonzero CIR denominators and, for active jumps, the convergent jump strip).
theorem cirFastD_zero_tau (lamV μJ ρ ν γFast u : ℂ) :
    cirFastD lamV μJ ρ ν γFast u 0 = 0 := by
  simp [cirFastD]

/-- Under the three nonzero CIR denominator guards ($\nu \ne 0$, $b_f + d_f \ne 0$, $1 - g_f e^{-d_f \tau} \ne 0$), `cirFastD` satisfies the exact Riccati ODE $\frac{d}{d\tau} D_{\mathrm{fast}}(\tau; u) = \mathrm{riccatiRHS\_fast}(D_{\mathrm{fast}}(\tau; u))$; interpreting active jump terms ($\lambda_v \ne 0$) as exponential jump expectations additionally requires the convergence strip avoiding the jump-transform pole $1 + i u \mu_J = 0$. -/
theorem cirFastD_hasDerivAt (lamV μJ ρ ν γFast u τ : ℂ)
    (hν : ν ≠ 0)
    (hsum : (γFast - Complex.I * u * ρ * ν) +
      principalSqrtPosRe ((γFast - Complex.I * u * ρ * ν) ^ 2 -
        2 * ν ^ 2 * alpha0 lamV μJ u) ≠ 0)
    (hden : 1 -
      ((γFast - Complex.I * u * ρ * ν) -
        principalSqrtPosRe ((γFast - Complex.I * u * ρ * ν) ^ 2 -
          2 * ν ^ 2 * alpha0 lamV μJ u)) /
      ((γFast - Complex.I * u * ρ * ν) +
        principalSqrtPosRe ((γFast - Complex.I * u * ρ * ν) ^ 2 -
          2 * ν ^ 2 * alpha0 lamV μJ u)) *
      Complex.exp (-(principalSqrtPosRe ((γFast - Complex.I * u * ρ * ν) ^ 2 -
        2 * ν ^ 2 * alpha0 lamV μJ u)) * τ) ≠ 0) :
    HasDerivAt (fun t : ℂ => cirFastD lamV μJ ρ ν γFast u t)
      (riccatiRHS_fast lamV μJ ρ ν γFast u (cirFastD lamV μJ ρ ν γFast u τ)) τ := by
  set bf : ℂ := γFast - Complex.I * u * ρ * ν
  set df : ℂ := principalSqrtPosRe (bf ^ 2 - 2 * ν ^ 2 * alpha0 lamV μJ u)
  set gf : ℂ := (bf - df) / (bf + df)
  set e : ℂ := Complex.exp (-df * τ)
  have hdf_sq : df ^ 2 = bf ^ 2 - 2 * ν ^ 2 * alpha0 lamV μJ u :=
    principalSqrtPosRe_sq _
  have hlin : HasDerivAt (fun t : ℂ => -df * t) (-df) τ := by
    simpa using (hasDerivAt_id τ).const_mul (-df)
  have hexp : HasDerivAt (fun t : ℂ => Complex.exp (-df * t)) (e * (-df)) τ := hlin.cexp
  have hnum : HasDerivAt (fun t : ℂ => 1 - Complex.exp (-df * t)) (-(e * (-df))) τ := by
    have h := (hasDerivAt_const τ (1 : ℂ)).fun_sub hexp
    simpa [zero_sub] using h
  have hden_d : HasDerivAt (fun t : ℂ => 1 - gf * Complex.exp (-df * t)) (-(gf * (e * (-df)))) τ := by
    have h := (hasDerivAt_const τ (1 : ℂ)).fun_sub (hexp.const_mul gf)
    simpa [zero_sub] using h
  have hquot := hnum.fun_div hden_d hden
  have hfull := hquot.const_mul ((bf - df) / ν ^ 2)
  convert hfull using 1
  · ext t; rfl
  · unfold riccatiRHS_fast cirFastD alpha2
    have hbf_neg : Complex.I * u * ρ * ν - γFast = -bf := by simp only [bf]; ring
    rw [hbf_neg]
    change alpha0 lamV μJ u + -bf * (((bf - df) / ν ^ 2) * ((1 - e) / (1 - gf * e))) +
        1 / 2 * ν ^ 2 * (((bf - df) / ν ^ 2) * ((1 - e) / (1 - gf * e))) ^ 2 =
      (bf - df) / ν ^ 2 *
        ((-(e * -df) * (1 - gf * e) - (1 - e) * -(gf * (e * -df))) / (1 - gf * e) ^ 2)
    have hα0 : alpha0 lamV μJ u = (bf ^ 2 - df ^ 2) / (2 * ν ^ 2) := by
      rw [hdf_sq]
      field_simp [hν]
      ring
    rw [hα0]
    have halg : ∀ (b d v E : ℂ), v ≠ 0 → b + d ≠ 0 → 1 - (b - d) / (b + d) * E ≠ 0 →
        (b ^ 2 - d ^ 2) / (2 * v ^ 2) +
            -b * ((b - d) / v ^ 2 * ((1 - E) / (1 - (b - d) / (b + d) * E))) +
            1 / 2 * v ^ 2 * ((b - d) / v ^ 2 * ((1 - E) / (1 - (b - d) / (b + d) * E))) ^ 2 =
          (b - d) / v ^ 2 *
            ((-(E * -d) * (1 - (b - d) / (b + d) * E) -
                (1 - E) * -((b - d) / (b + d) * (E * -d))) /
              (1 - (b - d) / (b + d) * E) ^ 2) := by
      intro b d v E hv hs hd
      generalize hg_def : (b - d) / (b + d) = g at hd ⊢
      have hg : g * (b + d) = b - d := by rw [← hg_def]; exact div_mul_cancel₀ _ hs
      generalize hD_def : 1 - g * E = D at hd ⊢
      have h1 :
          (b ^ 2 - d ^ 2) / (2 * v ^ 2) +
              -b * ((b - d) / v ^ 2 * ((1 - E) / D)) +
              1 / 2 * v ^ 2 * ((b - d) / v ^ 2 * ((1 - E) / D)) ^ 2 =
            ((b ^ 2 - d ^ 2) * D ^ 2 - 2 * b * (b - d) * (1 - E) * D +
              (b - d) ^ 2 * (1 - E) ^ 2) / (2 * v ^ 2 * D ^ 2) := by
        field_simp [hv, hd]
        ring
      have h2 :
          (b - d) / v ^ 2 * ((-(E * -d) * D - (1 - E) * -(g * (E * -d))) / D ^ 2) =
            (2 * (b - d) * d * E * (D - (1 - E) * g)) / (2 * v ^ 2 * D ^ 2) := by
        field_simp [hv, hd]
      rw [h1, h2]
      congr 1
      rw [← hD_def]
      set s : ℂ := b + d
      have hb2 : b = (1 + g) * s / 2 := by
        simp only [s]; linear_combination -hg / 2
      have hd2 : d = (1 - g) * s / 2 := by
        simp only [s]; linear_combination hg / 2
      rw [hb2, hd2]
      ring
    exact halg bf df ν e hν hsum hden

/-! ### Exact Algebraic $Y$-Basis Itô / Kolmogorov Drift Cancellation -/

/-- **Exact Algebraic $Y$-Basis Itô Drift Cancellation (All $K \in \mathbb{N}$):**
Whenever $(\dot{\psi}_j, \dot{D}_{\mathrm{fast}}, \dot{\phi})$ satisfies the algebraic two-scale
`MS-ARJ` Riccati ODE right-hand sides, the defined algebraic drift residual vanishes identically
over `ℂ` for every state $(Y, V_{\mathrm{fast}})$ and every mode count $K \in \mathbb{N}$. Note
that Lean totalizes complex division (`z / 0 = 0`) inside `psiJumpDown`/`kappaDown`; the
stochastic interpretation as genuine jump expectations and Itô/Kolmogorov martingale drift
coefficients applies on the convergent analytic strip where those denominators are nonzero (with
pathwise SDE/Itô-Feynman-Kac derivation remaining outside Lean). -/
theorem y_basis_ito_drift_zero {K : ℕ} (c lam Y ψ dψ : Fin K → ℂ)
    (vBase Vfast Dfast dDfast dphi lamV μJ ρ ν κ θ γFast u : ℂ)
    (hdψ : ∀ j : Fin K, dψ j = riccatiRHS_rough c lam lamV μJ ρ ν κ u ψ j)
    (hdDfast : dDfast = riccatiRHS_fast lamV μJ ρ ν γFast u Dfast)
    (hdphi : dphi = riccatiRHS_phi c vBase lamV μJ ρ ν κ θ u ψ) :
    itoDriftResidual c lam Y ψ dψ vBase Vfast Dfast dDfast dphi lamV μJ ρ ν κ θ γFast u = 0 := by
  set W : ℂ := weightedSum c ψ
  set Vrough : ℂ := vBase + ∑ j : Fin K, c j * Y j
  set Fw : ℂ := riccatiF lamV μJ ρ ν κ u W
  have hsum_dψ :
      ∑ j : Fin K, c j * dψ j * Y j =
        -(∑ j : Fin K, c j * lam j * ψ j * Y j) + Fw * (∑ j : Fin K, c j * Y j) := by
    calc
      ∑ j : Fin K, c j * dψ j * Y j
          = ∑ j : Fin K, (-(c j * lam j * ψ j * Y j) + Fw * (c j * Y j)) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [hdψ j]
            simp only [riccatiRHS_rough, W, Fw]
            ring
      _ = (∑ j : Fin K, -(c j * lam j * ψ j * Y j)) + ∑ j : Fin K, Fw * (c j * Y j) :=
            Finset.sum_add_distrib
      _ = -(∑ j : Fin K, c j * lam j * ψ j * Y j) + Fw * (∑ j : Fin K, c j * Y j) := by
            rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hsum_driftY :
      ∑ j : Fin K, c j * ψ j * (-lam j * Y j - κ * (Vrough - θ)) =
        -(∑ j : Fin K, c j * lam j * ψ j * Y j) - κ * (Vrough - θ) * W := by
    calc
      ∑ j : Fin K, c j * ψ j * (-lam j * Y j - κ * (Vrough - θ))
          = ∑ j : Fin K, (-(c j * lam j * ψ j * Y j) + (-(κ * (Vrough - θ))) * (c j * ψ j)) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            ring
      _ = (∑ j : Fin K, -(c j * lam j * ψ j * Y j)) +
            ∑ j : Fin K, (-(κ * (Vrough - θ))) * (c j * ψ j) :=
            Finset.sum_add_distrib
      _ = -(∑ j : Fin K, c j * lam j * ψ j * Y j) - κ * (Vrough - θ) * W := by
            rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
            change -(∑ j : Fin K, c j * lam j * ψ j * Y j) + -(κ * (Vrough - θ)) * W = _
            ring
  unfold itoDriftResidual
  change -dphi - (∑ j : Fin K, c j * dψ j * Y j) - dDfast * Vfast +
      alpha0 lamV μJ u * (Vrough + Vfast) +
      (∑ j : Fin K, c j * ψ j * (-lam j * Y j - κ * (Vrough - θ))) +
      Complex.I * u * ρ * ν * W * Vrough + (1 / 2 : ℂ) * ν ^ 2 * W ^ 2 * Vrough +
      Dfast * (-γFast * Vfast) + Complex.I * u * ρ * ν * Dfast * Vfast +
      (1 / 2 : ℂ) * ν ^ 2 * Dfast ^ 2 * Vfast = 0
  rw [hdphi, hdDfast, hsum_dψ, hsum_driftY]
  have hVsum : ∑ j : Fin K, c j * Y j = Vrough - vBase := by simp only [Vrough]; ring
  rw [hVsum]
  simp only [riccatiRHS_phi, riccatiRHS_fast, riccatiF, alpha1, alpha2, W, Fw]
  ring

/-- **Algebraic $Y$-Basis Itô Drift Cancellation (`MS-ARJ-DE` Extension):** Identical algebraic
$Y$-basis drift cancellation holds over `ℂ` for the totalized double-exponential expressions for
every $K \in \mathbb{N}$ (interpretable as genuine jump-expectation / stochastic martingale drift
coefficients on the probabilistic convergence strip $\mu_J > 0$, $0 < \mu_{J,\mathrm{up}} < 1$, and
$-1 / \mu_{J,\mathrm{up}} < \operatorname{Im}(u) < 1 / \mu_J$). -/
theorem y_basis_ito_drift_zero_DE {K : ℕ} (c lam Y ψ dψ : Fin K → ℂ)
    (vBase Vfast Dfast dDfast dphi lamV μJ lamVUp μJUp ρ ν κ θ γFast u : ℂ)
    (hdψ : ∀ j : Fin K, dψ j = riccatiRHS_rough_DE c lam lamV μJ lamVUp μJUp ρ ν κ u ψ j)
    (hdDfast : dDfast = riccatiRHS_fast_DE lamV μJ lamVUp μJUp ρ ν γFast u Dfast)
    (hdphi : dphi = riccatiRHS_phi_DE c vBase lamV μJ lamVUp μJUp ρ ν κ θ u ψ) :
    itoDriftResidualDE c lam Y ψ dψ vBase Vfast Dfast dDfast dphi
      lamV μJ lamVUp μJUp ρ ν κ θ γFast u = 0 := by
  set W : ℂ := weightedSum c ψ
  set Vrough : ℂ := vBase + ∑ j : Fin K, c j * Y j
  set Fw : ℂ := riccatiFDE lamV μJ lamVUp μJUp ρ ν κ u W
  have hsum_dψ :
      ∑ j : Fin K, c j * dψ j * Y j =
        -(∑ j : Fin K, c j * lam j * ψ j * Y j) + Fw * (∑ j : Fin K, c j * Y j) := by
    calc
      ∑ j : Fin K, c j * dψ j * Y j
          = ∑ j : Fin K, (-(c j * lam j * ψ j * Y j) + Fw * (c j * Y j)) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [hdψ j]
            simp only [riccatiRHS_rough_DE, W, Fw]
            ring
      _ = (∑ j : Fin K, -(c j * lam j * ψ j * Y j)) + ∑ j : Fin K, Fw * (c j * Y j) :=
            Finset.sum_add_distrib
      _ = -(∑ j : Fin K, c j * lam j * ψ j * Y j) + Fw * (∑ j : Fin K, c j * Y j) := by
            rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hsum_driftY :
      ∑ j : Fin K, c j * ψ j * (-lam j * Y j - κ * (Vrough - θ)) =
        -(∑ j : Fin K, c j * lam j * ψ j * Y j) - κ * (Vrough - θ) * W := by
    calc
      ∑ j : Fin K, c j * ψ j * (-lam j * Y j - κ * (Vrough - θ))
          = ∑ j : Fin K, (-(c j * lam j * ψ j * Y j) + (-(κ * (Vrough - θ))) * (c j * ψ j)) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            ring
      _ = (∑ j : Fin K, -(c j * lam j * ψ j * Y j)) +
            ∑ j : Fin K, (-(κ * (Vrough - θ))) * (c j * ψ j) :=
            Finset.sum_add_distrib
      _ = -(∑ j : Fin K, c j * lam j * ψ j * Y j) - κ * (Vrough - θ) * W := by
            rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
            change -(∑ j : Fin K, c j * lam j * ψ j * Y j) + -(κ * (Vrough - θ)) * W = _
            ring
  unfold itoDriftResidualDE
  change -dphi - (∑ j : Fin K, c j * dψ j * Y j) - dDfast * Vfast +
      alpha0DE lamV μJ lamVUp μJUp u * (Vrough + Vfast) +
      (∑ j : Fin K, c j * ψ j * (-lam j * Y j - κ * (Vrough - θ))) +
      Complex.I * u * ρ * ν * W * Vrough + (1 / 2 : ℂ) * ν ^ 2 * W ^ 2 * Vrough +
      Dfast * (-γFast * Vfast) + Complex.I * u * ρ * ν * Dfast * Vfast +
      (1 / 2 : ℂ) * ν ^ 2 * Dfast ^ 2 * Vfast = 0
  rw [hdphi, hdDfast, hsum_dψ, hsum_driftY]
  have hVsum : ∑ j : Fin K, c j * Y j = Vrough - vBase := by simp only [Vrough]; ring
  rw [hVsum]
  simp only [riccatiRHS_phi_DE, riccatiRHS_fast_DE, riccatiFDE, alpha1, alpha2, W, Fw]
  ring

/-! ### Exact Martingale Conservation (`u = -i`) & Normalization (`u = 0`) -/

theorem one_add_ofReal_ne_zero_of_pos {μ : ℝ} (hμ : 0 < μ) : (1 : ℂ) + (μ : ℂ) ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp at hre
  linarith

theorem one_sub_ofReal_ne_zero_of_lt_one {μ : ℝ} (hμ : μ < 1) : (1 : ℂ) - (μ : ℂ) ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp at hre
  linarith

theorem psiJumpDown_zero (μJ : ℂ) : psiJumpDown μJ 0 = 0 := by
  simp [psiJumpDown]

theorem psiJumpDown_neg_I {μJ : ℂ} (hμ : 1 + μJ ≠ 0) : psiJumpDown μJ (-Complex.I) = 0 := by
  unfold psiJumpDown kappaDown
  have hI : Complex.I * (-Complex.I) = 1 := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [hI, one_mul, one_mul]
  field_simp [hμ]
  ring

theorem psiJumpUp_zero (μJUp : ℂ) : psiJumpUp μJUp 0 = 0 := by
  simp [psiJumpUp]

theorem psiJumpUp_neg_I {μJUp : ℂ} (hμ : 1 - μJUp ≠ 0) : psiJumpUp μJUp (-Complex.I) = 0 := by
  unfold psiJumpUp kappaUp
  have hI : Complex.I * (-Complex.I) = 1 := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [hI, one_mul, one_mul]
  field_simp [hμ]
  ring

theorem alpha0_zero (lamV μJ : ℂ) : alpha0 lamV μJ 0 = 0 := by
  simp [alpha0, psiJumpDown_zero]

theorem alpha0_neg_I (lamV : ℂ) {μJ : ℂ} (hμ : 1 + μJ ≠ 0) :
    alpha0 lamV μJ (-Complex.I) = 0 := by
  unfold alpha0
  rw [psiJumpDown_neg_I hμ]
  have hsq : (-Complex.I) ^ 2 + Complex.I * (-Complex.I) = 0 := by
    rw [neg_sq, Complex.I_sq, mul_neg, Complex.I_mul_I]
    ring
  rw [hsq]
  ring

theorem alpha0DE_zero (lamV μJ lamVUp μJUp : ℂ) : alpha0DE lamV μJ lamVUp μJUp 0 = 0 := by
  simp [alpha0DE, alpha0_zero, psiJumpUp_zero]

theorem alpha0DE_neg_I (lamV lamVUp : ℂ) {μJ μJUp : ℂ}
    (hμ : 1 + μJ ≠ 0) (hμUp : 1 - μJUp ≠ 0) :
    alpha0DE lamV μJ lamVUp μJUp (-Complex.I) = 0 := by
  simp [alpha0DE, alpha0_neg_I lamV hμ, psiJumpUp_neg_I hμUp]

/-- **Exact Martingale Fixed Point (`u = -i`, under `1 + μJ ≠ 0`):**
At $u = -i$ (with $1 + \mu_J \ne 0$, automatically satisfied for every $\mu_J > 0$),
the scalar generator and all three Riccati ODE right-hand sides vanish identically at
$\psi \equiv 0, D_{\mathrm{fast}} \equiv 0$, yielding $\varphi(-i; T) \equiv \exp(0) = 1$. -/
theorem riccati_martingale_fixed_point {K : ℕ} (c lam : Fin K → ℂ)
    (vBase lamV ρ ν κ θ γFast : ℂ) {μJ : ℂ} (hμ : 1 + μJ ≠ 0) :
    riccatiF lamV μJ ρ ν κ (-Complex.I) 0 = 0 ∧
    (∀ j : Fin K, riccatiRHS_rough c lam lamV μJ ρ ν κ (-Complex.I) 0 j = 0) ∧
    riccatiRHS_fast lamV μJ ρ ν γFast (-Complex.I) 0 = 0 ∧
    riccatiRHS_phi c vBase lamV μJ ρ ν κ θ (-Complex.I) 0 = 0 := by
  have hα : alpha0 lamV μJ (-Complex.I) = 0 := alpha0_neg_I lamV hμ
  have hW : weightedSum c (0 : Fin K → ℂ) = 0 := by simp [weightedSum]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [riccatiF, hα]
  · intro j
    simp [riccatiRHS_rough, hW, riccatiF, hα]
  · simp [riccatiRHS_fast, hα]
  · simp [riccatiRHS_phi, hW, riccatiF, hα]

/-- Exact martingale fixed point for the double-exponential `MS-ARJ-DE` extension under
$1 + \mu_J \ne 0$ and $\mu_{J,\mathrm{up}} \ne 1$ (in particular $\mu_J > 0, \mu_{J,\mathrm{up}} < 1$). -/
theorem riccati_martingale_fixed_point_DE {K : ℕ} (c lam : Fin K → ℂ)
    (vBase lamV lamVUp ρ ν κ θ γFast : ℂ) {μJ μJUp : ℂ}
    (hμ : 1 + μJ ≠ 0) (hμUp : 1 - μJUp ≠ 0) :
    riccatiFDE lamV μJ lamVUp μJUp ρ ν κ (-Complex.I) 0 = 0 ∧
    (∀ j : Fin K, riccatiRHS_rough_DE c lam lamV μJ lamVUp μJUp ρ ν κ (-Complex.I) 0 j = 0) ∧
    riccatiRHS_fast_DE lamV μJ lamVUp μJUp ρ ν γFast (-Complex.I) 0 = 0 ∧
    riccatiRHS_phi_DE c vBase lamV μJ lamVUp μJUp ρ ν κ θ (-Complex.I) 0 = 0 := by
  have hα : alpha0DE lamV μJ lamVUp μJUp (-Complex.I) = 0 := alpha0DE_neg_I lamV lamVUp hμ hμUp
  have hW : weightedSum c (0 : Fin K → ℂ) = 0 := by simp [weightedSum]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [riccatiFDE, hα]
  · intro j
    simp [riccatiRHS_rough_DE, hW, riccatiFDE, hα]
  · simp [riccatiRHS_fast_DE, hα]
  · simp [riccatiRHS_phi_DE, hW, riccatiFDE, hα]

/-- Exact characteristic-function normalization fixed point at $u = 0$ ($\varphi(0; T) \equiv 1$). -/
theorem riccati_normalization_zero {K : ℕ} (c lam : Fin K → ℂ)
    (vBase lamV μJ ρ ν κ θ γFast : ℂ) :
    riccatiF lamV μJ ρ ν κ 0 0 = 0 ∧
    (∀ j : Fin K, riccatiRHS_rough c lam lamV μJ ρ ν κ 0 0 j = 0) ∧
    riccatiRHS_fast lamV μJ ρ ν γFast 0 0 = 0 ∧
    riccatiRHS_phi c vBase lamV μJ ρ ν κ θ 0 0 = 0 := by
  have hα : alpha0 lamV μJ 0 = 0 := alpha0_zero lamV μJ
  have hW : weightedSum c (0 : Fin K → ℂ) = 0 := by simp [weightedSum]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [riccatiF, hα]
  · intro j
    simp [riccatiRHS_rough, hW, riccatiF, hα]
  · simp [riccatiRHS_fast, hα]
  · simp [riccatiRHS_phi, hW, riccatiF, hα]

/-- Algebraic martingale zero identity at $u = -i$ under $1 + \mu_J \ne 0$ and $\operatorname{Re}(\gamma_{\mathrm{fast}} - \rho\nu) > 0$, giving `cirFastD ... (-i) τ = 0` over `ℂ` (including via totalized division at singular parameters such as $\nu = 0$; classical trap evaluation requires the nonzero CIR denominators). -/
theorem cirFastD_neg_I (lamV ρ ν γFast τ : ℂ) {μJ : ℂ}
    (hμ : 1 + μJ ≠ 0) (hb : 0 < (γFast - ρ * ν).re) :
    cirFastD lamV μJ ρ ν γFast (-Complex.I) τ = 0 := by
  unfold cirFastD
  rw [alpha0_neg_I lamV hμ]
  have hI : Complex.I * (-Complex.I) = 1 := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  have hbf : γFast - Complex.I * -Complex.I * ρ * ν = γFast - ρ * ν := by
    rw [show Complex.I * -Complex.I * ρ * ν = (Complex.I * -Complex.I) * (ρ * ν) by ring, hI, one_mul]
  rw [hbf]
  simp only [mul_zero, sub_zero, principalSqrtPosRe_sq_of_re_pos hb, sub_self, zero_div, zero_mul]

/-! ### Exact Implicit Exponential-Trapezoidal (IET) Scalar-Quadratic Integrator (definitions in `Defs.lean`) -/

theorem ietW2_pos {dt lam : ℝ} (hdt : 0 < dt) (hlam : 0 ≤ lam) : 0 < ietW2 dt lam :=
  mul_pos hdt (phi2_pos (mul_nonneg hlam hdt.le))

theorem ietW1_pos {dt lam : ℝ} (hdt : 0 < dt) (hlam : 0 ≤ lam) : 0 < ietW1 dt lam :=
  mul_pos hdt (phi1_sub_phi2_pos (mul_nonneg hlam hdt.le))

theorem ietGamma_pos {K : ℕ} (hK : 1 ≤ K) {c lam : Fin K → ℝ} {dt : ℝ}
    (hc : ∀ j, 0 < c j) (hlam : ∀ j, 0 ≤ lam j) (hdt : 0 < dt) :
    0 < ietGamma c lam dt := by
  unfold ietGamma
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun j _ => mul_pos (hc j) (ietW2_pos hdt (hlam j))) hne

theorem ietGamma_le_half_sum {K : ℕ} {c lam : Fin K → ℝ} {dt : ℝ}
    (hc : ∀ j, 0 ≤ c j) (hlam : ∀ j, 0 ≤ lam j) (hdt : 0 ≤ dt) :
    ietGamma c lam dt ≤ (dt / 2) * ∑ j : Fin K, c j := by
  unfold ietGamma ietW2
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have hphi : phi2 (lam j * dt) ≤ 1 / 2 := phi2_le_half (mul_nonneg (hlam j) hdt)
  have hmul : dt * phi2 (lam j * dt) ≤ dt / 2 := by
    have := mul_le_mul_of_nonneg_left hphi hdt
    linarith
  have := mul_le_mul_of_nonneg_left hmul (hc j)
  linarith

/-- **Sufficient Nonzero-State Volterra Input Admissibility (`volterraInputG0_admissible_of_factor_guards`):**
For any finite factor count $K \in \mathbb{N}$ with non-negative weights $c_j \ge 0$, the deterministic
Volterra input curve $g_0(t) = v_{\mathrm{base}} + \sum_{j=0}^{K-1} c_j (e^{-\lambda_j t} Y_0^{(j)} + \kappa\theta\,t\,\varphi_1(\lambda_j t))$
satisfies $g_0(0) = v_{\mathrm{base}} + \sum_j c_j Y_0^{(j)}$ and
$g_0'(t) = \sum_{j=0}^{K-1} c_j e^{-\lambda_j t} (\kappa\theta - \lambda_j Y_0^{(j)})$ at every $t \in \mathbb{R}$.
Consequently, under $v_{\mathrm{base}} + \sum_j c_j Y_0^{(j)} \ge 0$ and $\lambda_j Y_0^{(j)} \le \kappa\theta$
for every $j$, $g_0$ is monotone non-decreasing on $\mathbb{R}$ and $g_0(t) \ge 0$ for all $t \ge 0$. -/
theorem volterraInputG0_admissible_of_factor_guards {K : ℕ} (vBase κ θ : ℝ)
    (c lam Y0 : Fin K → ℝ)
    (hc : ∀ j, 0 ≤ c j)
    (hinit : 0 ≤ vBase + ∑ j : Fin K, c j * Y0 j)
    (hguard : ∀ j, lam j * Y0 j ≤ κ * θ) :
    volterraInputG0 vBase κ θ c lam Y0 0 = vBase + ∑ j : Fin K, c j * Y0 j ∧
    (∀ t : ℝ, HasDerivAt (volterraInputG0 vBase κ θ c lam Y0)
      (∑ j : Fin K, c j * Real.exp (-(lam j) * t) * (κ * θ - lam j * Y0 j)) t) ∧
    Monotone (volterraInputG0 vBase κ θ c lam Y0) ∧
    (∀ t : ℝ, 0 ≤ t → 0 ≤ volterraInputG0 vBase κ θ c lam Y0 t) := by
  have h0 : volterraInputG0 vBase κ θ c lam Y0 0 = vBase + ∑ j : Fin K, c j * Y0 j := by
    simp [volterraInputG0]
  have hderiv : ∀ t : ℝ, HasDerivAt (volterraInputG0 vBase κ θ c lam Y0)
      (∑ j : Fin K, c j * Real.exp (-(lam j) * t) * (κ * θ - lam j * Y0 j)) t := by
    intro t
    have hterm : ∀ j : Fin K,
        HasDerivAt
          (fun s : ℝ => c j * (Real.exp (-(lam j) * s) * Y0 j + κ * θ * (s * phi1 (lam j * s))))
          (c j * Real.exp (-(lam j) * t) * (κ * θ - lam j * Y0 j)) t := by
      intro j
      have hlin : HasDerivAt (fun s : ℝ => -(lam j) * s) (-(lam j)) t := by
        simpa using (hasDerivAt_id' t).const_mul (-(lam j))
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(lam j) * s) * Y0 j)
          ((Real.exp (-(lam j) * t) * (-(lam j))) * Y0 j) t :=
        (hlin.exp).mul_const (Y0 j)
      have hphi : HasDerivAt (fun s : ℝ => κ * θ * (s * phi1 (lam j * s)))
          (κ * θ * Real.exp (-(lam j) * t)) t :=
        (mul_phi1_hasDerivAt (lam j) t).const_mul (κ * θ)
      convert (hexp.fun_add hphi).const_mul (c j) using 1
      ring
    have hsum : HasDerivAt
        (fun s : ℝ => ∑ j : Fin K,
          c j * (Real.exp (-(lam j) * s) * Y0 j + κ * θ * (s * phi1 (lam j * s))))
        (∑ j : Fin K, c j * Real.exp (-(lam j) * t) * (κ * θ - lam j * Y0 j)) t :=
      HasDerivAt.fun_sum (fun j _ => hterm j)
    have htot := (hasDerivAt_const t vBase).fun_add hsum
    rw [zero_add] at htot
    exact htot
  have hmono : Monotone (volterraInputG0 vBase κ θ c lam Y0) := by
    apply monotone_of_deriv_nonneg (fun t => (hderiv t).differentiableAt)
    intro t
    rw [(hderiv t).deriv]
    exact Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (hc j) (Real.exp_nonneg _)) (sub_nonneg.mpr (hguard j)))
  refine ⟨h0, hderiv, hmono, fun t ht => ?_⟩
  calc
    0 ≤ vBase + ∑ j : Fin K, c j * Y0 j := hinit
    _ = volterraInputG0 vBase κ θ c lam Y0 0 := h0.symm
    _ ≤ volterraInputG0 vBase κ θ c lam Y0 t := hmono ht

/-- **Exact Scalar-Quadratic Collapse (`ietStep_satisfies_quadratic`):**
At every IET step where the Citardauq denominator $q_{\mathrm{lin}} + \mathrm{disc} \ne 0$,
$W^{n+1}$ solves the scalar quadratic
$(\gamma_n \alpha_2) (W^{n+1})^2 - (1 - \gamma_n \alpha_1) W^{n+1} + (B^n + \gamma_n \alpha_0) = 0$
AND satisfies the exact $K$-dimensional coupling identity $\sum_{j=0}^{K-1} c_j \psi_j^{n+1} = W^{n+1}$. -/
theorem ietStep_satisfies_quadratic {K : ℕ} (c lam : Fin K → ℝ)
    (vBase lamV μJ ρ ν κ θ u : ℂ) (dt : ℝ) (st : IETState K)
    (hdenom :
      (1 - (ietGamma c lam dt : ℂ) * alpha1 ρ ν κ u) +
        principalSqrtPosRe
          ((1 - (ietGamma c lam dt : ℂ) * alpha1 ρ ν κ u) ^ 2 -
            4 * ((ietGamma c lam dt : ℂ) * alpha2 ν) *
              (((∑ j : Fin K, (c j : ℂ) * (Real.exp (-(lam j) * dt) : ℂ) * st.ψ j) +
                (∑ j : Fin K, (c j : ℂ) * (ietW1 dt (lam j) : ℂ)) * st.A) +
                (ietGamma c lam dt : ℂ) * alpha0 lamV μJ u)) ≠ 0) :
    let st' := ietStep c lam vBase lamV μJ ρ ν κ θ u dt st
    let g : ℂ := (ietGamma c lam dt : ℂ)
    let bRhs : ℂ :=
      (∑ j : Fin K, (c j : ℂ) * (Real.exp (-(lam j) * dt) : ℂ) * st.ψ j) +
        (∑ j : Fin K, (c j : ℂ) * (ietW1 dt (lam j) : ℂ)) * st.A
    (g * alpha2 ν) * st'.W ^ 2 - (1 - g * alpha1 ρ ν κ u) * st'.W +
        (bRhs + g * alpha0 lamV μJ u) = 0 ∧
      weightedSum (fun j => (c j : ℂ)) st'.ψ = st'.W := by
  set α0 := alpha0 lamV μJ u
  set α1 := alpha1 ρ ν κ u
  set α2 := alpha2 ν
  set g : ℂ := (ietGamma c lam dt : ℂ)
  set bRhs : ℂ :=
    (∑ j : Fin K, (c j : ℂ) * (Real.exp (-(lam j) * dt) : ℂ) * st.ψ j) +
      (∑ j : Fin K, (c j : ℂ) * (ietW1 dt (lam j) : ℂ)) * st.A
  set qLin : ℂ := 1 - g * α1
  set cRhs : ℂ := bRhs + g * α0
  set disc : ℂ := principalSqrtPosRe (qLin ^ 2 - 4 * (g * α2) * cRhs)
  set wNext : ℂ := (2 * cRhs) / (qLin + disc)
  have hdisc_sq : disc ^ 2 = qLin ^ 2 - 4 * (g * α2) * cRhs := principalSqrtPosRe_sq _
  have hquad : (g * α2) * wNext ^ 2 - qLin * wNext + cRhs = 0 := by
    change (g * α2) * ((2 * cRhs) / (qLin + disc)) ^ 2 -
        qLin * ((2 * cRhs) / (qLin + disc)) + cRhs = 0
    field_simp [hdenom]
    linear_combination cRhs * hdisc_sq
  refine ⟨hquad, ?_⟩
  simp only [ietStep, weightedSum]
  set aNext : ℂ := α0 + α1 * wNext + α2 * wNext ^ 2
  have hsum :
      ∑ j : Fin K, (c j : ℂ) *
          ((Real.exp (-(lam j) * dt) : ℂ) * st.ψ j +
            (ietW1 dt (lam j) : ℂ) * st.A +
            (ietW2 dt (lam j) : ℂ) * aNext) =
        bRhs + g * aNext := by
    have h1 :
        ∑ j : Fin K, (c j : ℂ) *
            ((Real.exp (-(lam j) * dt) : ℂ) * st.ψ j +
              (ietW1 dt (lam j) : ℂ) * st.A +
              (ietW2 dt (lam j) : ℂ) * aNext) =
          (∑ j : Fin K, (c j : ℂ) * (Real.exp (-(lam j) * dt) : ℂ) * st.ψ j) +
          (∑ j : Fin K, ((c j : ℂ) * (ietW1 dt (lam j) : ℂ)) * st.A) +
          (∑ j : Fin K, ((c j : ℂ) * (ietW2 dt (lam j) : ℂ)) * aNext) := by
      simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc]
    rw [h1, ← Finset.sum_mul, ← Finset.sum_mul]
    have hg_cast : (∑ j : Fin K, (c j : ℂ) * (ietW2 dt (lam j) : ℂ)) = g := by
      simp only [g, ietGamma]
      push_cast
      rfl
    rw [hg_cast]
  change (∑ j : Fin K, (c j : ℂ) *
      ((Real.exp (-(lam j) * dt) : ℂ) * st.ψ j +
        (ietW1 dt (lam j) : ℂ) * st.A +
        (ietW2 dt (lam j) : ℂ) * aNext)) = wNext
  rw [hsum]
  have hrel : bRhs + g * aNext - wNext =
      (g * α2) * wNext ^ 2 - qLin * wNext + cRhs := by
    simp only [aNext, qLin, cRhs]
    ring
  linear_combination hrel + hquad

/-- Non-degeneracy of the Citardauq denominator at $u = -i$ whenever
$\operatorname{Re}(1 - \gamma_n (\rho \nu - \kappa)) > 0$, ensuring zero-preservation is
genuine and never relies on $0 / 0$. -/
theorem iet_step_martingale_denom_ne_zero {K : ℕ} (c lam : Fin K → ℝ)
    (lamV ρ ν κ : ℂ) {μJ : ℂ} (dt : ℝ) (hμ : 1 + μJ ≠ 0)
    (hq : 0 < (1 - (ietGamma c lam dt : ℂ) * (ρ * ν - κ)).re) :
    let g : ℂ := (ietGamma c lam dt : ℂ)
    let qLin : ℂ := 1 - g * alpha1 ρ ν κ (-Complex.I)
    let cRhs : ℂ := g * alpha0 lamV μJ (-Complex.I)
    qLin + principalSqrtPosRe (qLin ^ 2 - 4 * (g * alpha2 ν) * cRhs) ≠ 0 := by
  have hα : alpha0 lamV μJ (-Complex.I) = 0 := alpha0_neg_I lamV hμ
  have hI : Complex.I * (-Complex.I) = 1 := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  have hα1 : alpha1 ρ ν κ (-Complex.I) = ρ * ν - κ := by
    unfold alpha1
    rw [show Complex.I * -Complex.I * ρ * ν = (Complex.I * -Complex.I) * (ρ * ν) by ring, hI, one_mul]
  dsimp only
  rw [hα, hα1, mul_zero, mul_zero, sub_zero, principalSqrtPosRe_sq_of_re_pos hq]
  intro h
  have hre := congr_arg Complex.re h
  rw [Complex.add_re, Complex.zero_re] at hre
  linarith

/-- **Implementable IET Step Guard (Pricing Strip & Martingale Denominator):**
For real $\rho, \nu$, nonnegative $c_j \ge 0$, $\lambda_j \ge 0$, $\Delta\tau \ge 0$, $\kappa \ge 0$,
complex $\lambda_v, \mu_J$ with $1 + \mu_J \ne 0$, and strict step guard
$\frac{\Delta\tau}{2}(\sum_j c_j)(\rho\nu - \kappa) < 1$ (automatic for $\rho\nu \le \kappa$):
$\varphi_2(z) \le 1/2$ for all $z \ge 0$, $\Gamma_{\mathrm{IET}} \le \frac{\Delta\tau}{2}\sum_j c_j$,
every frequency $u$ on the closed pricing strip $\operatorname{Im}(u) \in [-1, 0]$ satisfies
$\operatorname{Re}(1 - \Gamma_{\mathrm{IET}} \alpha_1(u)) > 0$, and at $u = -i$ the Citardauq
denominator is strictly non-zero. -/
theorem iet_step_guard_strip_and_martingale_denom {K : ℕ} (c lam : Fin K → ℝ)
    (ρ ν κ dt : ℝ) (lamV : ℂ) {μJ : ℂ}
    (hc : ∀ j, 0 ≤ c j) (hlam : ∀ j, 0 ≤ lam j) (hdt : 0 ≤ dt) (hκ : 0 ≤ κ)
    (hstep : (dt / 2) * (∑ j : Fin K, c j) * (ρ * ν - κ) < 1) (hμ : 1 + μJ ≠ 0) :
    (∀ z : ℝ, 0 ≤ z → phi2 z ≤ 1 / 2) ∧
    ietGamma c lam dt ≤ (dt / 2) * ∑ j : Fin K, c j ∧
    (∀ u : ℂ, -1 ≤ u.im → u.im ≤ 0 →
      0 < (1 - (ietGamma c lam dt : ℂ) * alpha1 (ρ : ℂ) (ν : ℂ) (κ : ℂ) u).re) ∧
    (let g : ℂ := (ietGamma c lam dt : ℂ)
     let qLin : ℂ := 1 - g * alpha1 (ρ : ℂ) (ν : ℂ) (κ : ℂ) (-Complex.I)
     let cRhs : ℂ := g * alpha0 lamV μJ (-Complex.I)
     qLin + principalSqrtPosRe (qLin ^ 2 - 4 * (g * alpha2 (ν : ℂ)) * cRhs) ≠ 0) := by
  have hγ_nonneg : 0 ≤ ietGamma c lam dt := by
    unfold ietGamma ietW2
    exact Finset.sum_nonneg (fun j _ =>
      mul_nonneg (hc j) (mul_nonneg hdt (phi2_pos (mul_nonneg (hlam j) hdt)).le))
  have hγ_ub : ietGamma c lam dt ≤ (dt / 2) * ∑ j : Fin K, c j :=
    ietGamma_le_half_sum hc hlam hdt
  have hstrip : ∀ u : ℂ, -1 ≤ u.im → u.im ≤ 0 →
      0 < (1 - (ietGamma c lam dt : ℂ) * alpha1 (ρ : ℂ) (ν : ℂ) (κ : ℂ) u).re := by
    intro u him_lo him_hi
    have hre :
        (1 - (ietGamma c lam dt : ℂ) * alpha1 (ρ : ℂ) (ν : ℂ) (κ : ℂ) u).re =
          1 - ietGamma c lam dt * ((-u.im) * (ρ * ν) - κ) := by
      simp only [alpha1, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, sub_zero,
        zero_sub, Complex.sub_im, Complex.mul_im]
      ring
    rw [hre]
    have hσ0 : 0 ≤ -u.im := by linarith
    have hσ1 : -u.im ≤ 1 := by linarith
    by_cases hρν : 0 ≤ ρ * ν
    · have h1 : (-u.im) * (ρ * ν) - κ ≤ ρ * ν - κ := by nlinarith
      by_cases hd : 0 ≤ ρ * ν - κ
      · have h2 : ietGamma c lam dt * ((-u.im) * (ρ * ν) - κ) ≤
            ietGamma c lam dt * (ρ * ν - κ) := mul_le_mul_of_nonneg_left h1 hγ_nonneg
        have h3 : ietGamma c lam dt * (ρ * ν - κ) ≤
            ((dt / 2) * ∑ j : Fin K, c j) * (ρ * ν - κ) := mul_le_mul_of_nonneg_right hγ_ub hd
        linarith
      · have hneg : (-u.im) * (ρ * ν) - κ ≤ 0 := by linarith
        have hprod : ietGamma c lam dt * ((-u.im) * (ρ * ν) - κ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hγ_nonneg hneg
        linarith
    · have hneg : (-u.im) * (ρ * ν) - κ ≤ 0 := by nlinarith
      have hprod : ietGamma c lam dt * ((-u.im) * (ρ * ν) - κ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hγ_nonneg hneg
      linarith
  refine ⟨fun z hz => phi2_le_half hz, hγ_ub, hstrip, ?_⟩
  have hq_negI : 0 < (1 - (ietGamma c lam dt : ℂ) * ((ρ : ℂ) * (ν : ℂ) - (κ : ℂ))).re := by
    have h := hstrip (-Complex.I) (by simp) (by simp)
    have hI : Complex.I * (-Complex.I) = 1 := by
      rw [mul_neg, Complex.I_mul_I, neg_neg]
    have hα1 : alpha1 (ρ : ℂ) (ν : ℂ) (κ : ℂ) (-Complex.I) = (ρ : ℂ) * (ν : ℂ) - (κ : ℂ) := by
      unfold alpha1
      rw [show Complex.I * -Complex.I * (ρ : ℂ) * (ν : ℂ) =
          (Complex.I * -Complex.I) * ((ρ : ℂ) * (ν : ℂ)) by ring, hI, one_mul]
    rwa [hα1] at h
  exact iet_step_martingale_denom_ne_zero c lam lamV (ρ : ℂ) (ν : ℂ) (κ : ℂ) dt hμ hq_negI

/-- **Discrete IET Step Preserves Martingale Fixed Point (totalized division, `1 + μJ ≠ 0`):**
At $u = -i$ ($1 + \mu_J \ne 0$), one step of the exact scalar-quadratic IET integrator maps
the zero state $(\psi = 0, W = 0, A = 0, \phi = 0)$ identically back to the zero state for
every step size $\Delta\tau$ and every parameter tuple. -/
theorem iet_step_preserves_martingale {K : ℕ} (c lam : Fin K → ℝ)
    (vBase lamV ρ ν κ θ : ℂ) {μJ : ℂ} (hμ : 1 + μJ ≠ 0) (dt : ℝ) :
    ietStep c lam vBase lamV μJ ρ ν κ θ (-Complex.I) dt (ietZeroState K) = ietZeroState K := by
  have hα : alpha0 lamV μJ (-Complex.I) = 0 := alpha0_neg_I lamV hμ
  simp only [ietStep, ietZeroState, hα, mul_zero, Pi.zero_apply, Finset.sum_const_zero,
    add_zero, zero_div, zero_pow two_ne_zero]
  congr 1

/-- **All-Steps Discrete IET Martingale Conservation (totalized division, `1 + μJ ≠ 0`):**
For every step count $n \in \mathbb{N}$ and any graded step-size schedule `dt : ℕ → ℝ`,
`ietRun` at $u = -i$ satisfies $\psi^n = 0, W^n = 0, A^n = 0, \phi^n = 0$, hence
$\varphi(-i; T) = \exp(\phi^n) = 1$ identically. -/
theorem iet_run_preserves_martingale {K : ℕ} (c lam : Fin K → ℝ)
    (vBase lamV ρ ν κ θ : ℂ) {μJ : ℂ} (hμ : 1 + μJ ≠ 0) (dt : ℕ → ℝ) (n : ℕ) :
    ietRun c lam vBase lamV μJ ρ ν κ θ (-Complex.I) dt n = ietZeroState K ∧
      Complex.exp (ietRun c lam vBase lamV μJ ρ ν κ θ (-Complex.I) dt n).φ = 1 := by
  have hst : ∀ m : ℕ,
      ietRun c lam vBase lamV μJ ρ ν κ θ (-Complex.I) dt m = ietZeroState K := by
    intro m
    induction m with
    | zero =>
        simp [ietRun, ietInitState, ietZeroState, alpha0_neg_I lamV hμ]
    | succ k ih =>
        rw [ietRun, ih]
        exact iet_step_preserves_martingale c lam vBase lamV ρ ν κ θ hμ (dt k)
  refine ⟨hst n, ?_⟩
  rw [hst n]
  simp [ietZeroState]

/-! ### Exact Nested Limits (Heston 1993, BSM 1973, Bates-SVJ-VP) -/

/-- **Exact Heston (1993) Limit (`heston_riccati_exact_limit`, Standardized $Y$-Coordinates):**
Setting $K = 1, c_0 = 1, \lambda_0 = 0, \lambda_v = 0$ yields the Heston (1993) variance-factor
Riccati ODE $\dot{\psi}_0 = \mathrm{hestonRiccatiRHS}(\rho, \nu, \kappa, u, D)$ and, in the
$Y$-coordinates, $\dot{\phi} = v_{\mathrm{base}} \dot{D} + \kappa \theta D$; under the coordinate
change $A := \phi - v_{\mathrm{base}} D$, the conventional constant exponent satisfies $\dot{A} = \kappa \theta D$. -/
theorem heston_riccati_exact_limit (vBase μJ ρ ν κ θ u D : ℂ) :
    let c : Fin 1 → ℂ := fun _ => 1
    let lam : Fin 1 → ℂ := fun _ => 0
    let ψ : Fin 1 → ℂ := fun _ => D
    riccatiRHS_rough c lam 0 μJ ρ ν κ u ψ 0 = hestonRiccatiRHS ρ ν κ u D ∧
      riccatiRHS_phi c vBase 0 μJ ρ ν κ θ u ψ =
        vBase * hestonRiccatiRHS ρ ν κ u D + κ * θ * D := by
  simp [riccatiRHS_rough, riccatiRHS_phi, riccatiF, weightedSum, alpha0, alpha1, alpha2,
    hestonRiccatiRHS]

/-- **Heston (1993) Variance-Equation Identity via Kernel Rate $\lambda_0 = \kappa$:**
Setting $K = 1, c_0 = 1, \lambda_0 = \kappa, \kappa_{\mathrm{model}} = 0, \lambda_v = 0$
recovers the Heston (1993) variance-factor Riccati ODE $\dot{\psi}_0 = \mathrm{hestonRiccatiRHS}(\rho, \nu, \kappa, u, D)$
alone (without asserting a constant-term $\phi$-equation). -/
theorem heston_riccati_exact_limit_via_rate (μJ ρ ν κ u D : ℂ) :
    let c : Fin 1 → ℂ := fun _ => 1
    let lam : Fin 1 → ℂ := fun _ => κ
    let ψ : Fin 1 → ℂ := fun _ => D
    riccatiRHS_rough c lam 0 μJ ρ ν 0 u ψ 0 = hestonRiccatiRHS ρ ν κ u D := by
  simp only [riccatiRHS_rough, riccatiF, weightedSum, alpha0, alpha1, alpha2, hestonRiccatiRHS,
    Fin.sum_univ_one, one_mul, zero_mul, add_zero, sub_zero]
  ring

/-- **Exact Black–Scholes–Merton (1973) Limit (RHS Identity):**
Setting $\nu = 0, \lambda_v = 0$ with either $\kappa = 0$ or $\theta = v_0$ collapses
$\dot{\phi}(\tau; u)$ identically to $-\frac{1}{2} v_0 (u^2 + i u)$ for **every** $K$,
**every** $(c_j, \lambda_j)$, and **every** factor state $\psi$. -/
theorem bsm_riccati_phi_rhs_exact {K : ℕ} (c : Fin K → ℂ)
    (v0 μJ ρ κ θ u : ℂ) (ψ : Fin K → ℂ) (hκθ : κ = 0 ∨ θ = v0) :
    riccatiRHS_phi c v0 0 μJ ρ 0 κ θ u ψ = -(1 / 2 : ℂ) * v0 * (u ^ 2 + Complex.I * u) := by
  simp only [riccatiRHS_phi, riccatiF, alpha0, alpha1, alpha2]
  rcases hκθ with rfl | rfl <;> ring

/-- **Constant-Term $\phi$-ODE Identity for the Black–Scholes–Merton Characteristic Exponent:**
Under $\nu = 0, \lambda_v = 0$ (with $\kappa = 0$ or $\theta = v_0$), the exact BSM characteristic
exponent $\phi_{\mathrm{BSM}}(\tau; u) = -\frac{1}{2} v_0 (u^2 + i u)\tau$ solves the `MS-ARJ`
constant-term $\phi$-ODE identically with $\phi_{\mathrm{BSM}}(0; u) = 0$. This is an algebraic
identity for the constant term only; it does not by itself recover the complete affine
characteristic function, whose rough- and fast-factor contributions are separate. -/
theorem bsm_exact_char_exponent {K : ℕ} (c : Fin K → ℂ)
    (v0 μJ ρ κ θ u τ : ℂ) (ψ : Fin K → ℂ) (hκθ : κ = 0 ∨ θ = v0) :
    HasDerivAt (fun t : ℂ => -(1 / 2 : ℂ) * v0 * (u ^ 2 + Complex.I * u) * t)
      (riccatiRHS_phi c v0 0 μJ ρ 0 κ θ u ψ) τ ∧
      -(1 / 2 : ℂ) * v0 * (u ^ 2 + Complex.I * u) * 0 = 0 := by
  refine ⟨?_, by ring⟩
  rw [bsm_riccati_phi_rhs_exact c v0 μJ ρ κ θ u ψ hκθ]
  have hd : HasDerivAt (fun t : ℂ => (-(1 / 2 : ℂ) * v0 * (u ^ 2 + Complex.I * u)) * t)
      ((-(1 / 2 : ℂ) * v0 * (u ^ 2 + Complex.I * u)) * 1) τ :=
    (hasDerivAt_id τ).const_mul (-(1 / 2 : ℂ) * v0 * (u ^ 2 + Complex.I * u))
  rw [mul_one] at hd
  exact hd

/-- **Exact Bates-SVJ-VP Limit (`bates_vp_riccati_exact_limit`, Standardized $Y$-Coordinates):**
Setting $K = 1, c_0 = 1, \lambda_0 = 0$ yields the variance-proportional exponential-mark
Bates-SVJ-VP variance-factor Riccati ODE $\dot{\psi}_0 = \mathrm{batesVPRiccatiRHS}(\lambda_v, \mu_J, \rho, \nu, \kappa, u, D)$
and, in $Y$-coordinates, $\dot{\phi} = v_{\mathrm{base}} \dot{D} + \kappa \theta D$; setting
$A := \phi - v_{\mathrm{base}} D$ recovers the conventional constant-exponent ODE $\dot{A} = \kappa \theta D$. -/
theorem bates_vp_riccati_exact_limit (vBase lamV μJ ρ ν κ θ u D : ℂ) :
    let c : Fin 1 → ℂ := fun _ => 1
    let lam : Fin 1 → ℂ := fun _ => 0
    let ψ : Fin 1 → ℂ := fun _ => D
    riccatiRHS_rough c lam lamV μJ ρ ν κ u ψ 0 = batesVPRiccatiRHS lamV μJ ρ ν κ u D ∧
      riccatiRHS_phi c vBase lamV μJ ρ ν κ θ u ψ =
        vBase * batesVPRiccatiRHS lamV μJ ρ ν κ u D + κ * θ * D := by
  simp [riccatiRHS_rough, riccatiRHS_phi, riccatiF, weightedSum, alpha0, alpha1, alpha2,
    batesVPRiccatiRHS]

/-! ### Exact Unconditional A-Stability of the IET Integrator (Split Scalar Linear Test Equation) -/

/-- For pure real exponential decay ($\lambda > 0, \Delta t > 0, \zeta = 0$), the IET amplification
factor equals $e^{-\lambda \Delta t} \in (0, 1)$. -/
theorem iet_pure_decay_in_unit_interval {lam dt : ℝ} (hlam : 0 < lam) (hdt : 0 < dt) :
    ietAmplification (lam * dt) 0 = (Real.exp (-(lam * dt)) : ℂ) ∧
      0 < Real.exp (-(lam * dt)) ∧ Real.exp (-(lam * dt)) < 1 := by
  refine ⟨by simp [ietAmplification], Real.exp_pos _, exp_neg_lt_one (mul_pos hlam hdt)⟩

/-- **Exact Unconditional Complex A-Stability for the Split Scalar Linear Test Equation ($z = \lambda \Delta t > 0$):**
For **every** real decay parameter $z = \lambda \Delta t > 0$ and **every** complex perturbation
$\zeta \in \mathbb{C}$ in the closed left half-plane $\operatorname{Re}(\zeta) \le 0$,
the denominator is non-zero and $|R_{\mathrm{IET}}(z, \zeta)| < 1$ strictly. -/
theorem iet_unconditional_A_stability {z : ℝ} (hz : 0 < z) {ζ : ℂ} (hζ : ζ.re ≤ 0) :
    (1 - ζ * ((phi2 z : ℝ) : ℂ)) ≠ 0 ∧ ‖ietAmplification z ζ‖ < 1 := by
  set a : ℝ := Real.exp (-z)
  set p : ℝ := phi1 z - phi2 z
  set q : ℝ := phi2 z
  have ha_pos : 0 < a := Real.exp_pos (-z)
  have ha_lt_one : a < 1 := exp_neg_lt_one hz
  have hp_pos : 0 < p := phi1_sub_phi2_pos hz.le
  have hq_pos : 0 < q := phi2_pos hz.le
  have hp_lt_q : p < q := phi1_sub_phi2_lt_phi2 hz
  have hden_re : 0 < 1 - ζ.re * q := by nlinarith
  have hden_ne : (1 - ζ * (q : ℂ)) ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.zero_re] at this
    linarith
  refine ⟨hden_ne, ?_⟩
  unfold ietAmplification
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)]
  have hsq : ‖(a : ℂ) + ζ * (p : ℂ)‖ ^ 2 < ‖(1 : ℂ) - ζ * (q : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add, zero_sub]
    have hdiff :
        ((1 - ζ.re * q) * (1 - ζ.re * q) + -(ζ.im * q) * -(ζ.im * q)) -
          ((a + ζ.re * p) * (a + ζ.re * p) + ζ.im * p * (ζ.im * p)) =
        (1 - a ^ 2) + (-ζ.re) * (2 * (q + a * p)) + (q ^ 2 - p ^ 2) * (ζ.re ^ 2 + ζ.im ^ 2) := by
      ring
    have h1 : 0 < 1 - a ^ 2 := by nlinarith
    have h2 : 0 ≤ (-ζ.re) * (2 * (q + a * p)) :=
      mul_nonneg (by linarith) (by positivity)
    have h3 : 0 ≤ (q ^ 2 - p ^ 2) * (ζ.re ^ 2 + ζ.im ^ 2) := by
      have hqp : 0 < q ^ 2 - p ^ 2 := by nlinarith
      exact mul_nonneg hqp.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  have hnn1 : 0 ≤ ‖(a : ℂ) + ζ * (p : ℂ)‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖(1 : ℂ) - ζ * (q : ℂ)‖ := norm_nonneg _
  nlinarith

/-- **Exact A-Stability at the Trapezoidal Boundary ($z = 0$):**
When $\lambda = 0$ ($z = 0$, pure trapezoidal / Crank–Nicolson limit $R(0, \zeta) = \frac{1 + \zeta/2}{1 - \zeta/2}$),
for every $\zeta \in \mathbb{C}$ with $\operatorname{Re}(\zeta) < 0$,
$1 - \frac{1}{2}\zeta \ne 0$ and $|R_{\mathrm{IET}}(0, \zeta)| < 1$ strictly. -/
theorem iet_trapezoidal_A_stability {ζ : ℂ} (hζ : ζ.re < 0) :
    (1 - ζ * ((phi2 0 : ℝ) : ℂ)) ≠ 0 ∧ ‖ietAmplification 0 ζ‖ < 1 := by
  have hden_ne : (1 - ζ * ((phi2 0 : ℝ) : ℂ)) ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp only [phi2_zero, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at this
    linarith
  refine ⟨hden_ne, ?_⟩
  unfold ietAmplification
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)]
  have hsq :
      ‖(Real.exp (-(0 : ℝ)) : ℂ) + ζ * ((phi1 0 - phi2 0 : ℝ) : ℂ)‖ ^ 2 <
        ‖(1 : ℂ) - ζ * ((phi2 0 : ℝ) : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [neg_zero, Real.exp_zero, phi1_zero, phi2_zero, Complex.ofReal_one,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add, zero_sub]
    nlinarith
  have hnn1 : 0 ≤ ‖(Real.exp (-(0 : ℝ)) : ℂ) + ζ * ((phi1 0 - phi2 0 : ℝ) : ℂ)‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖(1 : ℂ) - ζ * ((phi2 0 : ℝ) : ℂ)‖ := norm_nonneg _
  nlinarith

end OptionPricingMSARJ
