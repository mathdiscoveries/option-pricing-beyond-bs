/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Public Specification Definitions (`OptionPricingMSARJ.Defs`)

Unified pure-term-mode primary specification surface of `OptionPricingMSARJ` (the 64 primary
specification definitions and structures across the four pillars of Multi-Scale Affine Rough-Jump
option pricing and minimum-variance hedging; auxiliary library definitions such as `LiftGridSpec`,
`specK3`, `kernelLiftSpec`, and `discCallPrice` live in their respective proof modules), matching
`Challenge.lean` in exact imports, section scopes, and
declaration order for bit-for-bit kernel-`Expr` Comparator equality.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace OptionPricingMSARJ

section Basic

/-- Exact exponential-integrator function $\varphi_1(z) = (1 - e^{-z})/z$ with $\varphi_1(0) = 1$. -/
noncomputable def phi1 (z : ℝ) : ℝ :=
  if z = 0 then 1 else (1 - Real.exp (-z)) / z

/-- Exact exponential-integrator function $\varphi_2(z) = (z - 1 + e^{-z})/z^2$ with
$\varphi_2(0) = 1/2$. -/
noncomputable def phi2 (z : ℝ) : ℝ :=
  if z = 0 then 1 / 2 else (z - 1 + Real.exp (-z)) / z ^ 2

/-- Closed-form principal square root on `ℂ` with $\operatorname{Re}(\sqrt{z}) \ge 0$, matching
the positive-real-part branch choice in the Citardauq IET step and CIR fast-shock formula. -/
noncomputable def principalSqrtPosRe (z : ℂ) : ℂ :=
  let r := ‖z‖
  let a := Real.sqrt ((r + z.re) / 2)
  let b := Real.sqrt ((r - z.re) / 2)
  ⟨a, if 0 ≤ z.im then b else -b⟩

end Basic

section KernelLift

open Filter Topology Finset MeasureTheory

/-- Fractional kernel decay exponent $\beta = 1/2 - H \in (0, 1/2)$. -/
noncomputable def betaOfH (H : ℝ) : ℝ := 1 / 2 - H

/-- Exact geometric-tail-summed log-trapezoid kernel weight $c_j(H)$. -/
noncomputable def liftWeight (s0 h H : ℝ) : ℕ → ℝ
  | 0 =>
      let β := betaOfH H
      (Real.sin (Real.pi * β) / Real.pi) * (h * Real.exp (β * s0) / (1 - Real.exp (-β * h)))
  | j + 1 =>
      let β := betaOfH H
      (Real.sin (Real.pi * β) / Real.pi) * h * Real.exp (β * (s0 + ((j + 1 : ℕ) : ℝ) * h))

/-- Exact geometric-tail-summed log-trapezoid mean-reversion rate $\lambda_j(H)$. -/
noncomputable def liftRate (s0 h H : ℝ) : ℕ → ℝ
  | 0 =>
      let β := betaOfH H
      Real.exp s0 * ((1 - Real.exp (-β * h)) / (1 - Real.exp (-(β + 1) * h)))
  | j + 1 =>
      Real.exp (s0 + ((j + 1 : ℕ) : ℝ) * h)

/-- $K$-mode positive-weight exponential-sum Markovian kernel lift
$K_H^{(K)}(t) = \sum_{j=0}^{K-1} c_j(H) e^{-\lambda_j(H) t}$. -/
noncomputable def kernelLift (K : ℕ) (s0 h H t : ℝ) : ℝ :=
  ∑ j : Fin K, liftWeight s0 h H j.1 * Real.exp (-(liftRate s0 h H j.1) * t)

/-- Exact fractional Volterra kernel $K_H(t) = t^{H - 1/2} / \Gamma(H + 1/2)$. -/
noncomputable def exactKernel (H t : ℝ) : ℝ :=
  t ^ (H - 1 / 2) / Real.Gamma (H + 1 / 2)

end KernelLift

section RiccatiMartingale

open Finset

/-- Algebraic martingale drift compensator $\kappa_J = -\frac{\mu_J}{1 + \mu_J}$ for negative
exponential crash jumps $J \sim -\mathrm{Exp}(1/\mu_J)$. Complex division in Lean is totalized
(`z / 0 = 0`), so this definition is total on `ℂ`; its interpretation as $\mathbb{E}[e^J - 1]$
holds on the convergent domain (e.g., $\mu_J > 0$, proved in `exp_jump_first_moment`). -/
noncomputable def kappaDown (μJ : ℂ) : ℂ :=
  -μJ / (1 + μJ)

/-- Algebraic compensated negative-exponential jump Laplace exponent
$\Psi_J^{\mathrm{dn}}(u) = \frac{1}{1 + i u \mu_J} - 1 - i u \kappa_J$. Complex division in Lean
is totalized (`z / 0 = 0`); its interpretation as a genuine jump characteristic exponent applies
on the convergent analytic strip where denominators are nonzero (e.g., $\mu_J > 0$ and
$\operatorname{Im}(u) < 1/\mu_J$, proved in `exp_jump_char_func`). -/
noncomputable def psiJumpDown (μJ u : ℂ) : ℂ :=
  1 / (1 + Complex.I * u * μJ) - 1 - Complex.I * u * kappaDown μJ

/-- Algebraic martingale drift compensator
$\kappa_{J,\mathrm{up}} = \frac{\mu_{J,\mathrm{up}}}{1 - \mu_{J,\mathrm{up}}}$ for upward
exponential jumps (`MS-ARJ-DE`). Totalized on `ℂ`; coincides with
$\mathbb{E}[e^{J_{\mathrm{up}}} - 1]$ for $0 < \mu_{J,\mathrm{up}} < 1$ (`exp_up_jump_first_moment`). -/
noncomputable def kappaUp (μJUp : ℂ) : ℂ :=
  μJUp / (1 - μJUp)

/-- Algebraic compensated upward-exponential jump Laplace exponent (`MS-ARJ-DE`):
$\Psi_J^{\mathrm{up}}(u) = \frac{1}{1 - i u \mu_{J,\mathrm{up}}} - 1 - i u \kappa_{J,\mathrm{up}}$.
Defined as a totalized rational expression on `ℂ` (`z / 0 = 0`); as a genuine compensated
exponential-jump characteristic exponent, the underlying Laplace integral converges on the
probabilistic strip $0 < \mu_{J,\mathrm{up}} < 1$ and $\operatorname{Im}(u) > -1 / \mu_{J,\mathrm{up}}$
(nonzero denominators alone define the rational extension, not integrability). -/
noncomputable def psiJumpUp (μJUp u : ℂ) : ℂ :=
  1 / (1 - Complex.I * u * μJUp) - 1 - Complex.I * u * kappaUp μJUp

/-- Scalar Riccati coefficient $\alpha_0(u)$ for one-sided crash-jump `MS-ARJ`. -/
noncomputable def alpha0 (lamV μJ u : ℂ) : ℂ :=
  -(1 / 2 : ℂ) * (u ^ 2 + Complex.I * u) + lamV * psiJumpDown μJ u

/-- Scalar Riccati coefficient $\alpha_0^{\mathrm{DE}}(u)$ for double-exponential `MS-ARJ-DE`. -/
noncomputable def alpha0DE (lamV μJ lamVUp μJUp u : ℂ) : ℂ :=
  alpha0 lamV μJ u + lamVUp * psiJumpUp μJUp u

/-- Linear Riccati coefficient $\alpha_1(u) = i u \rho \nu - \kappa$. -/
def alpha1 (ρ ν κ u : ℂ) : ℂ :=
  Complex.I * u * ρ * ν - κ

/-- Quadratic Riccati coefficient $\alpha_2 = \frac{1}{2}\nu^2$. -/
noncomputable def alpha2 (ν : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ν ^ 2

/-- Scalar quadratic Riccati generator $F(u, w) = \alpha_0(u) + \alpha_1(u) w + \alpha_2 w^2$. -/
noncomputable def riccatiF (lamV μJ ρ ν κ u w : ℂ) : ℂ :=
  alpha0 lamV μJ u + alpha1 ρ ν κ u * w + alpha2 ν * w ^ 2

/-- Double-exponential scalar quadratic Riccati generator (`MS-ARJ-DE`). -/
noncomputable def riccatiFDE (lamV μJ lamVUp μJUp ρ ν κ u w : ℂ) : ℂ :=
  alpha0DE lamV μJ lamVUp μJUp u + alpha1 ρ ν κ u * w + alpha2 ν * w ^ 2

/-- Weighted factor sum $W = \sum_{j=0}^{K-1} c_j \psi_j$. -/
def weightedSum {K : ℕ} (c ψ : Fin K → ℂ) : ℂ :=
  ∑ j : Fin K, c j * ψ j

/-- $j$-th component of the $K$-dimensional lifted rough-variance Riccati ODE RHS:
$\dot{\psi}_j = -\lambda_j \psi_j + F(u, W)$. -/
noncomputable def riccatiRHS_rough {K : ℕ} (c lam : Fin K → ℂ)
    (lamV μJ ρ ν κ u : ℂ) (ψ : Fin K → ℂ) (j : Fin K) : ℂ :=
  -lam j * ψ j + riccatiF lamV μJ ρ ν κ u (weightedSum c ψ)

/-- Fast-shock CIR Riccati ODE RHS:
$\dot{D}_{\mathrm{fast}} = \alpha_0(u) + (i u \rho \nu - \gamma_{\mathrm{fast}}) D_{\mathrm{fast}} + \frac{1}{2}\nu^2 D_{\mathrm{fast}}^2$. -/
noncomputable def riccatiRHS_fast (lamV μJ ρ ν γFast u Dfast : ℂ) : ℂ :=
  alpha0 lamV μJ u + (Complex.I * u * ρ * ν - γFast) * Dfast + alpha2 ν * Dfast ^ 2

/-- Constant-term $\phi$-ODE RHS:
$\dot{\phi} = v_{\mathrm{base}} F(u, W) + \kappa \theta W$. -/
noncomputable def riccatiRHS_phi {K : ℕ} (c : Fin K → ℂ)
    (vBase lamV μJ ρ ν κ θ u : ℂ) (ψ : Fin K → ℂ) : ℂ :=
  vBase * riccatiF lamV μJ ρ ν κ u (weightedSum c ψ) + κ * θ * weightedSum c ψ

/-- Double-exponential (`MS-ARJ-DE`) lifted rough-variance Riccati ODE RHS. -/
noncomputable def riccatiRHS_rough_DE {K : ℕ} (c lam : Fin K → ℂ)
    (lamV μJ lamVUp μJUp ρ ν κ u : ℂ) (ψ : Fin K → ℂ) (j : Fin K) : ℂ :=
  -lam j * ψ j + riccatiFDE lamV μJ lamVUp μJUp ρ ν κ u (weightedSum c ψ)

/-- Double-exponential (`MS-ARJ-DE`) fast-shock CIR Riccati ODE RHS. -/
noncomputable def riccatiRHS_fast_DE (lamV μJ lamVUp μJUp ρ ν γFast u Dfast : ℂ) : ℂ :=
  alpha0DE lamV μJ lamVUp μJUp u + (Complex.I * u * ρ * ν - γFast) * Dfast + alpha2 ν * Dfast ^ 2

/-- Double-exponential (`MS-ARJ-DE`) constant-term $\phi$-ODE RHS. -/
noncomputable def riccatiRHS_phi_DE {K : ℕ} (c : Fin K → ℂ)
    (vBase lamV μJ lamVUp μJUp ρ ν κ θ u : ℂ) (ψ : Fin K → ℂ) : ℂ :=
  vBase * riccatiFDE lamV μJ lamVUp μJUp ρ ν κ u (weightedSum c ψ) + κ * θ * weightedSum c ψ

/-- Albrecher–Mayer–Schoutens–Tistaert (2007) Little Heston Trap CIR fast-shock formula $D_{\mathrm{fast}}(\tau; u)$ on the non-singular domain ($\nu \ne 0$, $b_f + d_f \ne 0$, $1 - g_f e^{-d_f \tau} \ne 0$, and convergent jump strip avoiding $1 + i u \mu_J = 0$ when $\lambda_v \ne 0$); under Lean's totalized division ($\cdot/0 = 0$), evaluates to $0$ at singular parameters such as $\nu = 0$. -/
noncomputable def cirFastD (lamV μJ ρ ν γFast u τ : ℂ) : ℂ :=
  let bf := γFast - Complex.I * u * ρ * ν
  let df := principalSqrtPosRe (bf ^ 2 - 2 * ν ^ 2 * alpha0 lamV μJ u)
  let gf := (bf - df) / (bf + df)
  let e := Complex.exp (-df * τ)
  ((bf - df) / ν ^ 2) * ((1 - e) / (1 - gf * e))

/-- Algebraic $Y$-basis drift-residual expression in `ℂ` (under the separately assumed stochastic
model on the convergent analytic strip, this represents the instantaneous Kolmogorov/Itô drift
coefficient of the normalized differential $dM_t / M_{t^-}$ for the exponential-affine ansatz
$M_t = \exp(i u X_t + \phi(\tau) + \sum_{j=0}^{K-1} c_j \psi_j(\tau) Y_t^{(j)} + D_{\mathrm{fast}}(\tau) V_t^{\mathrm{fast}})$). -/
noncomputable def itoDriftResidual {K : ℕ} (c lam Y ψ dψ : Fin K → ℂ)
    (vBase Vfast Dfast dDfast dphi lamV μJ ρ ν κ θ γFast u : ℂ) : ℂ :=
  let Vrough := vBase + ∑ j : Fin K, c j * Y j
  let W := weightedSum c ψ
  (-dphi
    - (∑ j : Fin K, c j * dψ j * Y j)
    - dDfast * Vfast
    + alpha0 lamV μJ u * (Vrough + Vfast)
    + (∑ j : Fin K, c j * ψ j * (-lam j * Y j - κ * (Vrough - θ)))
    + Complex.I * u * ρ * ν * W * Vrough
    + (1 / 2 : ℂ) * ν ^ 2 * W ^ 2 * Vrough
    + Dfast * (-γFast * Vfast)
    + Complex.I * u * ρ * ν * Dfast * Vfast
    + (1 / 2 : ℂ) * ν ^ 2 * Dfast ^ 2 * Vfast)

/-- Algebraic $Y$-basis drift-residual expression in `ℂ` for the double-exponential `MS-ARJ-DE`
extension (representing the instantaneous Itô drift coefficient of $dM_t / M_{t^-}$ under the
separately assumed stochastic model on the convergent analytic strip). -/
noncomputable def itoDriftResidualDE {K : ℕ} (c lam Y ψ dψ : Fin K → ℂ)
    (vBase Vfast Dfast dDfast dphi lamV μJ lamVUp μJUp ρ ν κ θ γFast u : ℂ) : ℂ :=
  let Vrough := vBase + ∑ j : Fin K, c j * Y j
  let W := weightedSum c ψ
  (-dphi
    - (∑ j : Fin K, c j * dψ j * Y j)
    - dDfast * Vfast
    + alpha0DE lamV μJ lamVUp μJUp u * (Vrough + Vfast)
    + (∑ j : Fin K, c j * ψ j * (-lam j * Y j - κ * (Vrough - θ)))
    + Complex.I * u * ρ * ν * W * Vrough
    + (1 / 2 : ℂ) * ν ^ 2 * W ^ 2 * Vrough
    + Dfast * (-γFast * Vfast)
    + Complex.I * u * ρ * ν * Dfast * Vfast
    + (1 / 2 : ℂ) * ν ^ 2 * Dfast ^ 2 * Vfast)

/-- Exact IET endpoint weight $w_{2,j} = \Delta\tau\,\varphi_2(\lambda_j \Delta\tau)$. -/
noncomputable def ietW2 (dt lam : ℝ) : ℝ :=
  dt * phi2 (lam * dt)

/-- Exact IET starting-point weight $w_{1,j} = \Delta\tau\,(\varphi_1(\lambda_j \Delta\tau) - \varphi_2(\lambda_j \Delta\tau))$. -/
noncomputable def ietW1 (dt lam : ℝ) : ℝ :=
  dt * (phi1 (lam * dt) - phi2 (lam * dt))

/-- Aggregate scalar implicit weight $\gamma_n = \sum_{j=0}^{K-1} c_j w_{2,j}$. -/
noncomputable def ietGamma {K : ℕ} (c lam : Fin K → ℝ) (dt : ℝ) : ℝ :=
  ∑ j : Fin K, c j * ietW2 dt (lam j)

/-- State tuple $(\psi, W, A, \phi)$ marched by the discrete IET Riccati integrator. -/
structure IETState (K : ℕ) where
  ψ : Fin K → ℂ
  W : ℂ
  A : ℂ
  φ : ℂ

/-- Zero state $(\psi = 0, W = 0, A = 0, \phi = 0)$. -/
def ietZeroState (K : ℕ) : IETState K where
  ψ := 0
  W := 0
  A := 0
  φ := 0

/-- Initial state at $\tau = 0$: $\psi^0 = 0, W^0 = 0, A^0 = \alpha_0(u), \phi^0 = 0$. -/
noncomputable def ietInitState (K : ℕ) (lamV μJ u : ℂ) : IETState K where
  ψ := 0
  W := 0
  A := alpha0 lamV μJ u
  φ := 0

/-- Single exact implicit exponential-trapezoidal (IET) Citardauq scalar-quadratic step
for the $K$-dimensional lifted rough-variance Riccati system. -/
noncomputable def ietStep {K : ℕ} (c lam : Fin K → ℝ)
    (vBase lamV μJ ρ ν κ θ u : ℂ) (dt : ℝ) (st : IETState K) : IETState K :=
  let α0 := alpha0 lamV μJ u
  let α1 := alpha1 ρ ν κ u
  let α2 := alpha2 ν
  let g : ℂ := (ietGamma c lam dt : ℂ)
  let bRhs : ℂ :=
    (∑ j : Fin K, (c j : ℂ) * (Real.exp (-(lam j) * dt) : ℂ) * st.ψ j) +
      (∑ j : Fin K, (c j : ℂ) * (ietW1 dt (lam j) : ℂ)) * st.A
  let aQ : ℂ := g * α2
  let qLin : ℂ := 1 - g * α1
  let cRhs : ℂ := bRhs + g * α0
  let disc : ℂ := principalSqrtPosRe (qLin ^ 2 - 4 * aQ * cRhs)
  let wNext : ℂ := (2 * cRhs) / (qLin + disc)
  let aNext : ℂ := α0 + α1 * wNext + α2 * wNext ^ 2
  let ψNext : Fin K → ℂ := fun j =>
    (Real.exp (-(lam j) * dt) : ℂ) * st.ψ j +
      (ietW1 dt (lam j) : ℂ) * st.A +
      (ietW2 dt (lam j) : ℂ) * aNext
  let φNext : ℂ :=
    st.φ + ((dt / 2 : ℝ) : ℂ) * (vBase * (st.A + aNext) + κ * θ * (st.W + wNext))
  ⟨ψNext, wNext, aNext, φNext⟩

/-- Multi-step IET recursion along an arbitrary graded time-step schedule `dt : ℕ → ℝ`. -/
noncomputable def ietRun {K : ℕ} (c lam : Fin K → ℝ)
    (vBase lamV μJ ρ ν κ θ u : ℂ) (dt : ℕ → ℝ) : ℕ → IETState K
  | 0 => ietInitState K lamV μJ u
  | n + 1 => ietStep c lam vBase lamV μJ ρ ν κ θ u (dt n) (ietRun c lam vBase lamV μJ ρ ν κ θ u dt n)

/-- Classical Heston (1993) Riccati ODE RHS for variance exponent $D(\tau; u)$. -/
noncomputable def hestonRiccatiRHS (ρ ν κ u D : ℂ) : ℂ :=
  -(1 / 2 : ℂ) * (u ^ 2 + Complex.I * u) + (Complex.I * u * ρ * ν - κ) * D + (1 / 2 : ℂ) * ν ^ 2 * D ^ 2

/-- Classical Bates-SVJ-VP Riccati ODE RHS with variance-proportional exponential crash jumps. -/
noncomputable def batesVPRiccatiRHS (lamV μJ ρ ν κ u D : ℂ) : ℂ :=
  -(1 / 2 : ℂ) * (u ^ 2 + Complex.I * u) + lamV * psiJumpDown μJ u +
    (Complex.I * u * ρ * ν - κ) * D + (1 / 2 : ℂ) * ν ^ 2 * D ^ 2

/-- Exact IET amplification factor $R_{\mathrm{IET}}(z, \zeta) = \frac{e^{-z} + \zeta (\varphi_1(z) - \varphi_2(z))}{1 - \zeta \varphi_2(z)}$
for the split linear test equation $\dot{y} = -\lambda y + \alpha y$ ($z = \lambda \Delta t$,
$\zeta = \alpha \Delta t$). -/
noncomputable def ietAmplification (z : ℝ) (ζ : ℂ) : ℂ :=
  ((Real.exp (-z) : ℂ) + ζ * ((phi1 z - phi2 z : ℝ) : ℂ)) / (1 - ζ * ((phi2 z : ℝ) : ℂ))

/-- Deterministic Volterra input curve $g_0(t) = v_{\mathrm{base}} + \sum_{j=0}^{K-1} c_j \bigl(e^{-\lambda_j t} Y_0^{(j)} + \kappa\theta\,t\,\varphi_1(\lambda_j t)\bigr)$
from variation of constants on initial factor state $Y_0$ ($t\,\varphi_1(\lambda_j t) = (1 - e^{-\lambda_j t})/\lambda_j$ for $\lambda_j \ne 0$, and $t$ for $\lambda_j = 0$). -/
noncomputable def volterraInputG0 {K : ℕ} (vBase κ θ : ℝ)
    (c lam Y0 : Fin K → ℝ) (t : ℝ) : ℝ :=
  vBase + ∑ j : Fin K, c j * (Real.exp (-(lam j) * t) * Y0 j + κ * θ * (t * phi1 (lam j * t)))

end RiccatiMartingale

section MinVarianceDelta

open Finset MeasureTheory

/-- Summed $Y$-basis rough-factor vega $\mathcal{V}_t^{\mathrm{rough}} = \sum_{j=0}^{K-1} \partial_{Y^{(j)}} C$. -/
def vegaRoughSum {K : ℕ} (dCY : Fin K → ℝ) : ℝ :=
  ∑ j : Fin K, dCY j

/-- Algebraic scalar expression `quadCovFF` matching the instantaneous forward quadratic variation
density $d\langle F, F\rangle_t / dt$ under the separately assumed two-scale variance-proportional
jump-diffusion model. -/
def quadCovFF (F Vrough Vfast lamV Ej2 : ℝ) : ℝ :=
  F ^ 2 * (Vrough + Vfast) * (1 + lamV * Ej2)

/-- Algebraic scalar expression `quadCovCF` matching the instantaneous option-forward quadratic
covariation density $d\langle C, F\rangle_t / dt$ under the separately assumed smooth $L^2$
independent-block model with common $\rho\nu$ and variance-proportional price-only jumps. -/
def quadCovCF (F Vrough Vfast CF vegaRough vegaFast ρ ν lamV EjC : ℝ) : ℝ :=
  CF * F ^ 2 * (Vrough + Vfast) +
    ρ * ν * F * (Vrough * vegaRough + Vfast * vegaFast) +
    F * lamV * (Vrough + Vfast) * EjC

/-- Real scalar rational expression `quadCovCF / quadCovFF` (identified with the risk-neutral
$\mathbb{Q}$-GKW ratio $d\langle C, F\rangle_t / d\langle F, F\rangle_t$ only under the external
stochastic hypotheses outside Lean). -/
noncomputable def mvDeltaRaw (F Vrough Vfast CF vegaRough vegaFast ρ ν lamV EjC Ej2 : ℝ) : ℝ :=
  quadCovCF F Vrough Vfast CF vegaRough vegaFast ρ ν lamV EjC /
    quadCovFF F Vrough Vfast lamV Ej2

/-- $K$-factor standardized $Y$-basis wrapper using $\mathcal{V}^{\mathrm{rough}} = \sum_{j=0}^{K-1} \partial_{Y^{(j)}} C$. -/
noncomputable def mvDeltaRawY {K : ℕ} (F Vrough Vfast CF : ℝ) (dCY : Fin K → ℝ)
    (vegaFast ρ ν lamV EjC Ej2 : ℝ) : ℝ :=
  mvDeltaRaw F Vrough Vfast CF (vegaRoughSum dCY) vegaFast ρ ν lamV EjC Ej2

/-- Closed-form single-scale rough MV delta $\Delta_t^{\mathrm{MV,rough}}$. -/
noncomputable def mvDeltaRough (F CF vegaRough ρ ν lamV EjC Ej2 : ℝ) : ℝ :=
  (CF + (ρ * ν / F) * vegaRough + (lamV / F) * EjC) / (1 + lamV * Ej2)

/-- Closed-form pure-fast MV delta $\Delta_t^{\mathrm{MV,fast}}$. -/
noncomputable def mvDeltaFast (F CF vegaFast ρ ν lamV EjC Ej2 : ℝ) : ℝ :=
  (CF + (ρ * ν / F) * vegaFast + (lamV / F) * EjC) / (1 + lamV * Ej2)

/-- Dimensionless rough-variance share $w_t = V_t^{\mathrm{rough}} / (V_t^{\mathrm{rough}} + V_t^{\mathrm{fast}})$. -/
noncomputable def varShare (Vrough Vfast : ℝ) : ℝ :=
  Vrough / (Vrough + Vfast)

/-- Counterfactual single-scale MV delta with constant (state-independent) jump intensity $\lambda_0$
instead of variance-proportional intensity $\lambda_v V_t$. -/
noncomputable def mvDeltaConstIntensity (F V CF vegaRough ρ ν lam0 EjC Ej2 : ℝ) : ℝ :=
  (CF * F ^ 2 * V + ρ * ν * F * V * vegaRough + F * lam0 * EjC) /
    (F ^ 2 * V + F ^ 2 * lam0 * Ej2)

/-- Exponential density $f_{\mu}(x) = \frac{1}{\mu} e^{-x / \mu}$ on $(0, \infty)$ for
$X = -J \sim \mathrm{Exp}(1/\mu)$. -/
noncomputable def expJumpDensity (μ x : ℝ) : ℝ :=
  (1 / μ) * Real.exp (-(1 / μ) * x)

/-- Affine conditional characteristic function in the standardized $Y$-basis:
$\varphi(Y, V^{\mathrm{fast}}) = \exp(\phi + \sum_{j=0}^{K-1} c_j \psi_j Y^{(j)} + D_{\mathrm{fast}} V^{\mathrm{fast}})$. -/
noncomputable def affineCharFunc {K : ℕ} (φ Dfast : ℂ) (c ψ : Fin K → ℂ)
    (Y : Fin K → ℂ) (Vfast : ℂ) : ℂ :=
  Complex.exp (φ + (∑ j : Fin K, c j * ψ j * Y j) + Dfast * Vfast)

/-- Scale-invariant cube-root no-trade-band half-width
$\delta_{\mathrm{NTB}} = c_{\mathrm{ntb}} (\kappa_{\mathrm{tc}} (F \Gamma)^2)^{1/3}$. -/
noncomputable def ntbHalfWidth (cNtb κTc F Γ : ℝ) : ℝ :=
  cNtb * (κTc * (F * Γ) ^ 2) ^ ((1 : ℝ) / 3)

/-- Causal no-trade-band hedge clamp $h_t = \operatorname{clip}(h_{t^-}, \Delta - \delta, \Delta + \delta)$. -/
def ntbClamp (hPrev Δ δ : ℝ) : ℝ :=
  min (max hPrev (Δ - δ)) (Δ + δ)

end MinVarianceDelta

section StaticNoArbitrage

open MeasureTheory Finset

/-- European call payoff $(x - K)^+ = \max(x - K, 0)$. -/
def callPayoff (K x : ℝ) : ℝ := max (x - K) 0

/-- European put payoff $(K - x)^+ = \max(K - x, 0)$. -/
def putPayoff (K x : ℝ) : ℝ := max (K - x) 0

/-- Undiscounted (forward-measure) European call price $C(K) = \mathbb{E}_\mu[(F - K)^+]$. -/
noncomputable def callPrice {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → ℝ) (K : ℝ) : ℝ :=
  ∫ ω, callPayoff K (F ω) ∂μ

/-- Undiscounted (forward-measure) European put price $P(K) = \mathbb{E}_\mu[(K - F)^+]$. -/
noncomputable def putPrice {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → ℝ) (K : ℝ) : ℝ :=
  ∫ ω, putPayoff K (F ω) ∂μ

/-- SSVI radical $\mathrm{rad}(k; \varphi, \rho) = \sqrt{(\varphi k + \rho)^2 + (1 - \rho^2)}$. -/
noncomputable def ssviRad (k φ ρ : ℝ) : ℝ :=
  Real.sqrt ((φ * k + ρ) ^ 2 + (1 - ρ ^ 2))

/-- Gatheral–Jacquier (2014) SSVI total implied variance
$w(k; \theta, \varphi, \rho) = \frac{\theta}{2}\bigl(1 + \rho\varphi k + \sqrt{(\varphi k + \rho)^2 + 1 - \rho^2}\bigr)$. -/
noncomputable def ssviTotalVar (k θ φ ρ : ℝ) : ℝ :=
  (1 / 2) * θ * (1 + ρ * (φ * k) + ssviRad k φ ρ)

/-- Analytical first log-moneyness derivative expression
$w'(k) = \frac{\theta\varphi}{2}(\rho + \frac{\varphi k + \rho}{\mathrm{rad}})$
(equals the classical $k$-derivative of `ssviTotalVar` on the smooth slice $|\rho| < 1$). -/
noncomputable def ssviTotalVarDeriv (k θ φ ρ : ℝ) : ℝ :=
  (1 / 2) * θ * φ * (ρ + (φ * k + ρ) / ssviRad k φ ρ)

/-- Analytical second log-moneyness derivative expression
$w''(k) = \frac{\theta\varphi^2 (1 - \rho^2)}{2\,\mathrm{rad}^3}$
(equals the classical second $k$-derivative of `ssviTotalVar` on the smooth slice $|\rho| < 1$). -/
noncomputable def ssviTotalVarSecondDeriv (k θ φ ρ : ℝ) : ℝ :=
  (1 / 2) * θ * φ ^ 2 * (1 - ρ ^ 2) / (ssviRad k φ ρ) ^ 3

/-- Analytical $\theta$-derivative expression for Gatheral–Jacquier (2014) SSVI total implied
variance $w(k, \theta) = \frac{\theta}{2}(1 + \rho\varphi(\theta) k + \mathrm{rad}(k; \varphi(\theta), \rho))$
at $\varphi = \varphi(\theta)$ with derivative $\varphi' = \varphi'(\theta)$
(equals the classical $\theta$-derivative on the smooth slice $|\rho| < 1$ when `HasDerivAt φ φ' θ`). -/
noncomputable def ssviTotalVarThetaDeriv (k θ φ φ' ρ : ℝ) : ℝ :=
  (1 / 2) * (1 + ρ * (φ * k) + ssviRad k φ ρ) +
    (1 / 2) * θ * (ρ * (φ' * k) + (φ * k + ρ) * (φ' * k) / ssviRad k φ ρ)

/-- Exact Gatheral–Jacquier Durrleman butterfly-density function
$g(k) = (1 - \frac{k w'(k)}{2 w(k)})^2 - \frac{w'(k)^2}{4}(\frac{1}{w(k)} + \frac{1}{4}) + \frac{1}{2} w''(k)$. -/
noncomputable def ssviDurrlemanG (k θ φ ρ : ℝ) : ℝ :=
  let w := ssviTotalVar k θ φ ρ
  let wp := ssviTotalVarDeriv k θ φ ρ
  let wpp := ssviTotalVarSecondDeriv k θ φ ρ
  (1 - (1 / 2) * k * wp / w) ^ 2 - (1 / 4) * wp ^ 2 * (1 / w + 1 / 4) + (1 / 2) * wpp

end StaticNoArbitrage

section COSDifferentiation

open Finset

/-- Finite $N$-term Fang–Oosterlee COS-sum option price functional in real factor states
$(Y, V^{\mathrm{fast}})$:
$C_{\mathrm{COS}}(Y, V^{\mathrm{fast}}) = \sum_{m=0}^{N-1} v_m \operatorname{Re}(\mathrm{phase}_m \cdot \varphi_m(Y, V^{\mathrm{fast}}))$,
where $v_m \in \mathbb{R}$ are fixed payoff cosine coefficients (absorbing the strike and the
$m = 0$ half-weight), $\mathrm{phase}_m \in \mathbb{C}$ are fixed log-moneyness/truncation phase
factors, and $\varphi_m$ is the affine conditional characteristic function `affineCharFunc` at
frequency $u_m$. -/
noncomputable def cosSumPrice {N K : ℕ} (v : Fin N → ℝ) (phase φ Dfast : Fin N → ℂ)
    (c : Fin K → ℂ) (ψ : Fin N → Fin K → ℂ) (Y : Fin K → ℝ) (Vfast : ℝ) : ℝ :=
  ∑ m : Fin N, v m *
    (phase m * affineCharFunc (φ m) (Dfast m) c (ψ m) (fun j => (Y j : ℂ)) (Vfast : ℂ)).re

end COSDifferentiation

end OptionPricingMSARJ
