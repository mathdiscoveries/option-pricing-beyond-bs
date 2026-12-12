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
# Palomar Challenge: Multi-Scale Affine Rough-Jump (`MS-ARJ`) Option Pricing and Minimum-Variance Hedging
Standalone challenge specification declaring the 64 primary specification definitions/structures and all 67 compared theorems of `OptionPricingMSARJ` across four pillars (auxiliary library definitions outside `Defs.lean`, such as `LiftGridSpec`, `specK3`, `kernelLiftSpec`, and `discCallPrice`, live in their respective proof modules):
1. Theorem 1.1: Geometric-tail-summed log-trapezoid rough kernel lift (positivity, strict rate monotonicity, left-tail `HasSum` moments, strict complete monotonicity, pointwise and uniform $H \to (1/2)^-$ Heston limit, Euler reflection pole cancellation, and 3-way $L^1([0,1])$ split).
2. Theorem 1.2: Two-scale affine `MS-ARJ` and `MS-ARJ-DE` Riccati ODEs, exact algebraic $Y$-basis drift-residual cancellation (stochastic Itô interpretation applies separately on the convergent strip), martingale fixed points, closed-form CIR fast factor, Citardauq scalar-quadratic IET integrator conservation, guarded IET pricing-strip step bound (`iet_step_guard_strip_and_martingale_denom`), guarded nonzero-state Volterra input monotonicity and $t \ge 0$ nonnegativity (`volterraInputG0_admissible_of_factor_guards`), unconditional A-stability for the split scalar linear test equation, and exact nested limits/identities (Heston 1993, Black–Scholes–Merton 1973 constant-term φ-ODE identity, Bates-SVJ-VP).
3. Theorem 1.3: scalar rational bracket-ratio identities (`mvDeltaRaw`, identified with the risk-neutral Q-GKW hedge only under external smooth $L^2$ independent-block stochastic hypotheses: two-scale variance-share affine combination under $F \ne 0$, $V_{\mathrm{rough}} + V_{\mathrm{fast}} \ne 0$, and $1 + \lambda_v E_{J^2} \ne 0$, single-scale $V_t$-cancellation specialization, constant-intensity contrast, degree-0 homogeneity, bias law, fixed-Greeks partial derivative with respect to rough variance), Lebesgue exponential jump moments, single-solve affine characteristic-function factor derivatives, frozen-grid COS-sum accumulators, and scale-invariant cube-root no-trade band.
4. Measure-theoretic 6-law martingale static no-arbitrage over arbitrary probability spaces and the pointwise $\theta$-derivative non-negativity, uniform wing-slope, and pointwise Durrleman density-positivity components of Gatheral–Jacquier (2014) SSVI Theorems 4.1 and 4.2 (calendar monotonicity across maturities additionally requires non-decreasing $\theta(T)$, and full absence of butterfly arbitrage additionally requires the right-tail limit $d_+ \to -\infty$).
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
/-- Strict positivity of every weight $c_j(H) > 0$ for all $H \in (0, 1/2)$ and $h > 0$. -/
theorem liftWeight_pos (s0 : ℝ) {h H : ℝ} (hh : 0 < h) (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (j : ℕ) : 0 < liftWeight s0 h H j := by
  sorry
/-- Strict positivity of every mean-reversion rate $\lambda_j(H) > 0$ for all $H \in (0, 1/2)$
and $h > 0$. -/
theorem liftRate_pos (s0 : ℝ) {h H : ℝ} (hh : 0 < h) (hH1 : H < 1 / 2) (j : ℕ) :
    0 < liftRate s0 h H j := by
  sorry
/-- Mean-reversion rates are strictly increasing: $\lambda_0 < \lambda_1 < \lambda_2 < \dots$. -/
theorem liftRate_strictMono (s0 : ℝ) {h H : ℝ} (hh : 0 < h) (hH1 : H < 1 / 2) :
    StrictMono (liftRate s0 h H) := by
  sorry
/-- Strict positivity of the lifted kernel $K_H^{(K)}(t) > 0$ for all $K \ge 1$, $H \in (0, 1/2)$,
$h > 0$, and $t \in \mathbb{R}$. -/
theorem kernelLift_pos {K : ℕ} (hK : 1 ≤ K) (s0 : ℝ) {h H : ℝ}
    (hh : 0 < h) (hH0 : 0 < H) (hH1 : H < 1 / 2) (t : ℝ) :
    0 < kernelLift K s0 h H t := by
  sorry
/-- Exact 0th-moment geometric tail summation identity:
$c_0(H) = \sum_{n=0}^{\infty} \frac{\sin(\pi\beta)}{\pi} h e^{\beta(s_0 - n h)}$. -/
theorem liftWeight_zero_hasSum (s0 : ℝ) {h H : ℝ} (hh : 0 < h) (hH1 : H < 1 / 2) :
    HasSum
      (fun n : ℕ =>
        (Real.sin (Real.pi * betaOfH H) / Real.pi) * h *
          Real.exp (betaOfH H * (s0 - (n : ℝ) * h)))
      (liftWeight s0 h H 0) := by
  sorry
/-- Exact 1st-moment geometric tail summation identity:
$c_0(H) \lambda_0(H) = \sum_{n=0}^{\infty} w_{-n} x_{-n}$. -/
theorem liftWeight_mul_rate_zero_hasSum (s0 : ℝ) {h H : ℝ} (hh : 0 < h) (hH1 : H < 1 / 2) :
    HasSum
      (fun n : ℕ =>
        ((Real.sin (Real.pi * betaOfH H) / Real.pi) * h *
            Real.exp (betaOfH H * (s0 - (n : ℝ) * h))) *
          Real.exp (s0 - (n : ℝ) * h))
      (liftWeight s0 h H 0 * liftRate s0 h H 0) := by
  sorry
/-- Exact alternating-sign identity for every order $m \in \mathbb{N}$:
$(-1)^m \frac{d^m}{dt^m} K_H^{(K)}(t) = \sum_{j=0}^{K-1} c_j \lambda_j^m e^{-\lambda_j t}$. -/
theorem kernel_lift_completely_monotone_eq (K : ℕ) (s0 h H : ℝ) (m : ℕ) (t : ℝ) :
    (-1 : ℝ) ^ m * iteratedDeriv m (kernelLift K s0 h H) t =
      ∑ j : Fin K,
        liftWeight s0 h H j.1 * (liftRate s0 h H j.1) ^ m *
          Real.exp (-(liftRate s0 h H j.1) * t) := by
  sorry
/-- **Theorem 1.1 (Strict Complete Monotonicity):** For every $K \ge 1$ (in particular $K \ge 2$),
$H \in (0, 1/2)$, $h > 0$, derivative order $m \in \mathbb{N}$, and $t \in \mathbb{R}$ (in
particular $t > 0$), $(-1)^m \frac{d^m}{dt^m} K_H^{(K)}(t) > 0$. -/
theorem kernel_lift_completely_monotone {K : ℕ} (hK : 1 ≤ K) (s0 : ℝ) {h H : ℝ}
    (hh : 0 < h) (hH0 : 0 < H) (hH1 : H < 1 / 2) (m : ℕ) (t : ℝ) :
    0 < (-1 : ℝ) ^ m * iteratedDeriv m (kernelLift K s0 h H) t := by
  sorry
/-- As $H \to (1/2)^-$, the collapsed geometric tail weight satisfies $c_0(H) \to 1$. -/
theorem liftWeight_zero_tendsto_one (s0 : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun H : ℝ => liftWeight s0 h H 0) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (1 : ℝ)) := by
  sorry
/-- As $H \to (1/2)^-$, the slow-tail rate satisfies $\lambda_0(H) \to 0$. -/
theorem liftRate_zero_tendsto_zero (s0 : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun H : ℝ => liftRate s0 h H 0) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) := by
  sorry
/-- As $H \to (1/2)^-$, every interior weight vanishes: $c_j(H) \to 0$ for all $j \ge 1$. -/
theorem liftWeight_succ_tendsto_zero (s0 h : ℝ) (j : ℕ) :
    Tendsto (fun H : ℝ => liftWeight s0 h H (j + 1)) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) := by
  sorry
/-- **Theorem 1.1 (Pointwise Continuous Heston Boundary Limit):** For every $K \ge 1$
(in particular $K \ge 2$), $h > 0$, and every $t \in \mathbb{R}$ (in particular $t > 0$),
$\lim_{H \to (1/2)^-} K_H^{(K)}(t) = 1 = K_{1/2}(t)$. -/
theorem kernel_lift_limit_half {K : ℕ} (hK : 1 ≤ K) (s0 : ℝ) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    Tendsto (fun H : ℝ => kernelLift K s0 h H t) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (1 : ℝ)) := by
  sorry
/-- **Theorem 1.1 (Uniform Continuous Heston Boundary Limit on $[0, T]$):**
$K_H^{(K)} \to 1$ uniformly on $[0, T]$ as $H \to (1/2)^-$ for every $T \ge 0$. -/
theorem kernel_lift_uniform_limit_half {K : ℕ} (hK : 1 ≤ K) (s0 : ℝ) {h T : ℝ}
    (hh : 0 < h) :
    TendstoUniformlyOn (fun H t => kernelLift K s0 h H t) (fun _ => (1 : ℝ))
      (𝓝[<] (1 / 2 : ℝ)) (Set.Icc 0 T) := by
  sorry
/-- Exact Euler reflection removable-pole cancellation identity:
$\Gamma(1 - \beta) \frac{\sin(\pi\beta)}{\pi} = \frac{\beta}{\Gamma(\beta + 1)}$
for $\beta \in (0, 1)$. -/
theorem gamma_reflection_pole_cancel {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Real.Gamma (1 - β) * (Real.sin (Real.pi * β) / Real.pi) = β / Real.Gamma (β + 1) := by
  sorry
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
  sorry
end KernelLift
section RiccatiMartingale
open Finset
/-- Algebraic martingale drift compensator $\kappa_J = -\frac{\mu_J}{1 + \mu_J}$ for negative
exponential crash jumps $J \sim -\mathrm{Exp}(1/\mu_J)$. Complex division in Lean is totalized
(`z / 0 = 0`), so this definition is total on `ℂ`; its interpretation as the genuine jump
expectation $\mathbb{E}[e^J - 1]$ holds on the convergent domain (e.g., $\mu_J > 0$, proved in
`exp_jump_first_moment`). -/
noncomputable def kappaDown (μJ : ℂ) : ℂ :=
  -μJ / (1 + μJ)
/-- Algebraic compensated negative-exponential jump Laplace exponent
$\Psi_J^{\mathrm{dn}}(u) = \frac{1}{1 + i u \mu_J} - 1 - i u \kappa_J$. Complex division in Lean
is totalized (`z / 0 = 0`); its interpretation as a genuine exponential-jump characteristic
exponent applies on the convergent analytic strip where denominators are nonzero
(e.g., $\mu_J > 0$ and $\operatorname{Im}(u) < 1/\mu_J$, proved in `exp_jump_char_func`). -/
noncomputable def psiJumpDown (μJ u : ℂ) : ℂ :=
  1 / (1 + Complex.I * u * μJ) - 1 - Complex.I * u * kappaDown μJ
/-- Algebraic martingale drift compensator $\kappa_{J,\mathrm{up}} = \frac{\mu_{J,\mathrm{up}}}{1 - \mu_{J,\mathrm{up}}}$
for upward exponential jumps (`MS-ARJ-DE`). Totalized on `ℂ`; coincides with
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
/-- Deterministic Volterra input $g_0(t) = v_{\mathrm{base}} + \sum_j c_j(e^{-\lambda_j t} Y_0^{(j)} + \kappa\theta t\varphi_1(\lambda_j t))$. -/
noncomputable def volterraInputG0 {K : ℕ} (vBase κ θ : ℝ)
    (c lam Y0 : Fin K → ℝ) (t : ℝ) : ℝ :=
  vBase + ∑ j : Fin K, c j * (Real.exp (-(lam j) * t) * Y0 j + κ * θ * (t * phi1 (lam j * t)))
-- Algebraic initial-value identity `cirFastD ... 0 = 0` over all of `ℂ` (including via totalized division at singular parameters; classical trap evaluation requires the three nonzero CIR denominators and, for active jumps, the convergent jump strip).
theorem cirFastD_zero_tau (lamV μJ ρ ν γFast u : ℂ) :
    cirFastD lamV μJ ρ ν γFast u 0 = 0 := by
  sorry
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
  sorry
/-- **Theorem 1.2(a) — Exact Algebraic $Y$-Basis Itô Drift Cancellation (All $K \in \mathbb{N}$):**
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
  sorry
/-- **Theorem 1.2(a) (`MS-ARJ-DE` Extension):** Identical algebraic $Y$-basis drift cancellation
holds over `ℂ` for the totalized double-exponential expressions for every $K \in \mathbb{N}$
(interpretable as genuine jump-expectation / stochastic martingale drift coefficients on the
probabilistic convergence strip $\mu_J > 0$, $0 < \mu_{J,\mathrm{up}} < 1$, and
$-1 / \mu_{J,\mathrm{up}} < \operatorname{Im}(u) < 1 / \mu_J$). -/
theorem y_basis_ito_drift_zero_DE {K : ℕ} (c lam Y ψ dψ : Fin K → ℂ)
    (vBase Vfast Dfast dDfast dphi lamV μJ lamVUp μJUp ρ ν κ θ γFast u : ℂ)
    (hdψ : ∀ j : Fin K, dψ j = riccatiRHS_rough_DE c lam lamV μJ lamVUp μJUp ρ ν κ u ψ j)
    (hdDfast : dDfast = riccatiRHS_fast_DE lamV μJ lamVUp μJUp ρ ν γFast u Dfast)
    (hdphi : dphi = riccatiRHS_phi_DE c vBase lamV μJ lamVUp μJUp ρ ν κ θ u ψ) :
    itoDriftResidualDE c lam Y ψ dψ vBase Vfast Dfast dDfast dphi
      lamV μJ lamVUp μJUp ρ ν κ θ γFast u = 0 := by
  sorry
/-- **Theorem 1.2(b) — Exact Martingale Fixed Point (`u = -i`):**
At $u = -i$ (with $1 + \mu_J \ne 0$, automatically satisfied for every $\mu_J > 0$),
the scalar generator and all three Riccati ODE right-hand sides vanish identically at
$\psi \equiv 0, D_{\mathrm{fast}} \equiv 0$, yielding $\varphi(-i; T) \equiv \exp(0) = 1$. -/
theorem riccati_martingale_fixed_point {K : ℕ} (c lam : Fin K → ℂ)
    (vBase lamV ρ ν κ θ γFast : ℂ) {μJ : ℂ} (hμ : 1 + μJ ≠ 0) :
    riccatiF lamV μJ ρ ν κ (-Complex.I) 0 = 0 ∧
    (∀ j : Fin K, riccatiRHS_rough c lam lamV μJ ρ ν κ (-Complex.I) 0 j = 0) ∧
    riccatiRHS_fast lamV μJ ρ ν γFast (-Complex.I) 0 = 0 ∧
    riccatiRHS_phi c vBase lamV μJ ρ ν κ θ (-Complex.I) 0 = 0 := by
  sorry
/-- Exact martingale fixed point for the double-exponential `MS-ARJ-DE` extension under
$1 + \mu_J \ne 0$ and $\mu_{J,\mathrm{up}} \ne 1$ (in particular $\mu_J > 0, \mu_{J,\mathrm{up}} < 1$). -/
theorem riccati_martingale_fixed_point_DE {K : ℕ} (c lam : Fin K → ℂ)
    (vBase lamV lamVUp ρ ν κ θ γFast : ℂ) {μJ μJUp : ℂ}
    (hμ : 1 + μJ ≠ 0) (hμUp : 1 - μJUp ≠ 0) :
    riccatiFDE lamV μJ lamVUp μJUp ρ ν κ (-Complex.I) 0 = 0 ∧
    (∀ j : Fin K, riccatiRHS_rough_DE c lam lamV μJ lamVUp μJUp ρ ν κ (-Complex.I) 0 j = 0) ∧
    riccatiRHS_fast_DE lamV μJ lamVUp μJUp ρ ν γFast (-Complex.I) 0 = 0 ∧
    riccatiRHS_phi_DE c vBase lamV μJ lamVUp μJUp ρ ν κ θ (-Complex.I) 0 = 0 := by
  sorry
/-- Exact characteristic-function normalization fixed point at $u = 0$ ($\varphi(0; T) \equiv 1$). -/
theorem riccati_normalization_zero {K : ℕ} (c lam : Fin K → ℂ)
    (vBase lamV μJ ρ ν κ θ γFast : ℂ) :
    riccatiF lamV μJ ρ ν κ 0 0 = 0 ∧
    (∀ j : Fin K, riccatiRHS_rough c lam lamV μJ ρ ν κ 0 0 j = 0) ∧
    riccatiRHS_fast lamV μJ ρ ν γFast 0 0 = 0 ∧
    riccatiRHS_phi c vBase lamV μJ ρ ν κ θ 0 0 = 0 := by
  sorry
/-- Algebraic martingale zero identity at $u = -i$ under $1 + \mu_J \ne 0$ and $\operatorname{Re}(\gamma_{\mathrm{fast}} - \rho\nu) > 0$, giving `cirFastD ... (-i) τ = 0` over `ℂ` (including via totalized division at singular parameters such as $\nu = 0$; classical trap evaluation requires the nonzero CIR denominators). -/
theorem cirFastD_neg_I (lamV ρ ν γFast τ : ℂ) {μJ : ℂ}
    (hμ : 1 + μJ ≠ 0) (hb : 0 < (γFast - ρ * ν).re) :
    cirFastD lamV μJ ρ ν γFast (-Complex.I) τ = 0 := by
  sorry
theorem ietGamma_pos {K : ℕ} (hK : 1 ≤ K) {c lam : Fin K → ℝ} {dt : ℝ}
    (hc : ∀ j, 0 < c j) (hlam : ∀ j, 0 ≤ lam j) (hdt : 0 < dt) :
    0 < ietGamma c lam dt := by
  sorry
/-- Implementable IET step guard: for real $\rho,\nu$, $c_j \ge 0$, $\lambda_j \ge 0$, $\Delta\tau \ge 0$, $\kappa \ge 0$, complex $\lambda_v, \mu_J$ with $1 + \mu_J \ne 0$, and $\frac{\Delta\tau}{2}(\sum_j c_j)(\rho\nu - \kappa) < 1$, we have $\varphi_2(z) \le 1/2$ for $z \ge 0$, $\Gamma_{\mathrm{IET}} \le \frac{\Delta\tau}{2}\sum_j c_j$, $\operatorname{Re}(1 - \Gamma_{\mathrm{IET}}\alpha_1(u)) > 0$ on $\operatorname{Im}(u) \in [-1, 0]$, and nonzero Citardauq denominator at $u = -i$. -/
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
  sorry
/-- Sufficient nonzero-state admissibility for deterministic Volterra input $g_0(t)$: $c_j \ge 0$, $v_{\mathrm{base}} + \sum_j c_j Y_0^{(j)} \ge 0$, and $\lambda_j Y_0^{(j)} \le \kappa\theta$ imply $g_0(0) = v_{\mathrm{base}} + \sum_j c_j Y_0^{(j)}$, $g_0'(t) = \sum_j c_j e^{-\lambda_j t}(\kappa\theta - \lambda_j Y_0^{(j)})$, monotonicity on $\mathbb{R}$, and $g_0(t) \ge 0$ for all $t \ge 0$. -/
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
  sorry
/-- **Theorem 1.2(3) — Exact Scalar-Quadratic Collapse:**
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
  sorry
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
  sorry
/-- **Theorem 1.2(b) — All-Steps Discrete IET Martingale Conservation:**
For every step count $n \in \mathbb{N}$ and any graded step-size schedule `dt : ℕ → ℝ`,
`ietRun` at $u = -i$ satisfies $\psi^n = 0, W^n = 0, A^n = 0, \phi^n = 0$, hence
$\varphi(-i; T) = \exp(\phi^n) = 1$ identically (under Lean's totalized division with $1 + \mu_J \ne 0$;
ordinary divided updates additionally need the stepwise non-vanishing Citardauq denominator of
`iet_step_martingale_denom_ne_zero`). -/
theorem iet_run_preserves_martingale {K : ℕ} (c lam : Fin K → ℝ)
    (vBase lamV ρ ν κ θ : ℂ) {μJ : ℂ} (hμ : 1 + μJ ≠ 0) (dt : ℕ → ℝ) (n : ℕ) :
    ietRun c lam vBase lamV μJ ρ ν κ θ (-Complex.I) dt n = ietZeroState K ∧
      Complex.exp (ietRun c lam vBase lamV μJ ρ ν κ θ (-Complex.I) dt n).φ = 1 := by
  sorry
/-- **Theorem 1.2(d) — Exact Unconditional Complex A-Stability for the Split Scalar Linear Test Equation ($z = \lambda \Delta t > 0$):**
For **every** real decay parameter $z = \lambda \Delta t > 0$ and **every** complex perturbation
$\zeta \in \mathbb{C}$ in the closed left half-plane $\operatorname{Re}(\zeta) \le 0$,
the denominator is non-zero and $|R_{\mathrm{IET}}(z, \zeta)| < 1$ strictly. -/
theorem iet_unconditional_A_stability {z : ℝ} (hz : 0 < z) {ζ : ℂ} (hζ : ζ.re ≤ 0) :
    (1 - ζ * ((phi2 z : ℝ) : ℂ)) ≠ 0 ∧ ‖ietAmplification z ζ‖ < 1 := by
  sorry
/-- **Theorem 1.2(d) — Exact A-Stability at the Trapezoidal Boundary ($z = 0$):**
When $\lambda = 0$ ($z = 0$, pure trapezoidal / Crank–Nicolson limit $R(0, \zeta) = \frac{1 + \zeta/2}{1 - \zeta/2}$),
for every $\zeta \in \mathbb{C}$ with $\operatorname{Re}(\zeta) < 0$,
$1 - \frac{1}{2}\zeta \ne 0$ and $|R_{\mathrm{IET}}(0, \zeta)| < 1$ strictly. -/
theorem iet_trapezoidal_A_stability {ζ : ℂ} (hζ : ζ.re < 0) :
    (1 - ζ * ((phi2 0 : ℝ) : ℂ)) ≠ 0 ∧ ‖ietAmplification 0 ζ‖ < 1 := by
  sorry
/-- **Theorem 1.2(c) — Exact Heston (1993) Limit (in Standardized $Y$-Coordinates):**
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
  sorry
/-- **Theorem 1.2(c) — Heston (1993) Variance-Equation Identity via Kernel Rate $\lambda_0 = \kappa$:**
Setting $K = 1, c_0 = 1, \lambda_0 = \kappa, \kappa_{\mathrm{model}} = 0, \lambda_v = 0$
recovers the Heston (1993) variance-factor Riccati ODE $\dot{\psi}_0 = \mathrm{hestonRiccatiRHS}(\rho, \nu, \kappa, u, D)$
alone (without asserting a constant-term $\phi$-equation). -/
theorem heston_riccati_exact_limit_via_rate (μJ ρ ν κ u D : ℂ) :
    let c : Fin 1 → ℂ := fun _ => 1
    let lam : Fin 1 → ℂ := fun _ => κ
    let ψ : Fin 1 → ℂ := fun _ => D
    riccatiRHS_rough c lam 0 μJ ρ ν 0 u ψ 0 = hestonRiccatiRHS ρ ν κ u D := by
  sorry
/-- **Theorem 1.2(c) — Constant-Term $\phi$-ODE Identity for the Black–Scholes–Merton Characteristic Exponent:**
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
  sorry
/-- **Theorem 1.2(c) — Exact Bates-SVJ-VP Limit (in Standardized $Y$-Coordinates):**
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
  sorry
end RiccatiMartingale
section MinVarianceDelta
open Finset MeasureTheory
/-- Summed $Y$-basis rough-factor vega $\mathcal{V}_t^{\mathrm{rough}} = \sum_{j=0}^{K-1} \partial_{Y^{(j)}} C$. -/
def vegaRoughSum {K : ℕ} (dCY : Fin K → ℝ) : ℝ :=
  ∑ j : Fin K, dCY j
/-- Algebraic scalar expression matching forward quadratic variation density under the separately assumed two-scale model. -/
def quadCovFF (F Vrough Vfast lamV Ej2 : ℝ) : ℝ :=
  F ^ 2 * (Vrough + Vfast) * (1 + lamV * Ej2)
/-- Algebraic scalar expression matching option-forward quadratic covariation density under the separately assumed model. -/
def quadCovCF (F Vrough Vfast CF vegaRough vegaFast ρ ν lamV EjC : ℝ) : ℝ :=
  CF * F ^ 2 * (Vrough + Vfast) +
    ρ * ν * F * (Vrough * vegaRough + Vfast * vegaFast) +
    F * lamV * (Vrough + Vfast) * EjC
/-- Real scalar rational expression `quadCovCF / quadCovFF` (stochastic $\mathbb{Q}$-GKW identification $d\langle C,F\rangle/d\langle F,F\rangle$ rests on external hypotheses outside Lean). -/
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
/-- Single-scale explicit-$V$ cancellation for the scalar rational expression `mvDeltaRaw` (holding scalar inputs fixed; stochastic $\mathbb{Q}$-GKW ratio identification $d\langle C, F\rangle_t / d\langle F, F\rangle_t$ rests on external smooth $L^2$ independent-block model hypotheses outside Lean). -/
theorem mv_delta_single_scale_vt_independent {F V : ℝ} (hF : F ≠ 0) (hV : V ≠ 0)
    (CF vegaRough vegaFast ρ ν lamV EjC Ej2 : ℝ) (hden : 1 + lamV * Ej2 ≠ 0) :
    mvDeltaRaw F V 0 CF vegaRough vegaFast ρ ν lamV EjC Ej2 =
      mvDeltaRough F CF vegaRough ρ ν lamV EjC Ej2 := by
  sorry
/-- $K$-factor $Y$-basis scalar invariance for `mvDeltaRawY` at $V^{\mathrm{fast}} = 0$ (fixed scalar inputs; stochastic $\mathbb{Q}$-GKW identification is external). -/
theorem mv_delta_single_scale_Y_vt_independent {K : ℕ} {F V₁ V₂ : ℝ}
    (hF : F ≠ 0) (hV₁ : V₁ ≠ 0) (hV₂ : V₂ ≠ 0)
    (CF : ℝ) (dCY : Fin K → ℝ) (vegaFast ρ ν lamV EjC Ej2 : ℝ) (hden : 1 + lamV * Ej2 ≠ 0) :
    mvDeltaRawY F V₁ 0 CF dCY vegaFast ρ ν lamV EjC Ej2 =
      mvDeltaRawY F V₂ 0 CF dCY vegaFast ρ ν lamV EjC Ej2 := by
  sorry
/-- Zero partial derivative of the single-scale scalar expression `mvDeltaRaw` w.r.t. $V > 0$ (holding scalar inputs fixed). -/
theorem mv_delta_single_scale_deriv_V_zero {F V : ℝ} (hF : F ≠ 0) (hV : 0 < V)
    (CF vegaRough vegaFast ρ ν lamV EjC Ej2 : ℝ) (hden : 1 + lamV * Ej2 ≠ 0) :
    HasDerivAt (fun v : ℝ => mvDeltaRaw F v 0 CF vegaRough vegaFast ρ ν lamV EjC Ej2) 0 V := by
  sorry
/-- **Theorem 1.3(a) — Residual-Jump Equivalent Form:**
$$\Delta^{\mathrm{MV,rough}} = \frac{\partial C}{\partial F} +
  \frac{\frac{\rho\nu}{F}\mathcal{V}^{\mathrm{rough}} +
    \frac{\lambda_v}{F}(\mathbb{E}[(e^J-1)\Delta_J C] - \frac{\partial C}{\partial F} F \mathbb{E}[(e^J-1)^2])}{1 + \lambda_v \mathbb{E}[(e^J-1)^2]}.$$ -/
theorem mv_delta_single_scale_residual_form {F : ℝ} (hF : F ≠ 0)
    (CF vegaRough ρ ν lamV EjC Ej2 : ℝ) (hden : 1 + lamV * Ej2 ≠ 0) :
    mvDeltaRough F CF vegaRough ρ ν lamV EjC Ej2 =
      CF + ((ρ * ν / F) * vegaRough + (lamV / F) * (EjC - CF * F * Ej2)) / (1 + lamV * Ej2) := by
  sorry
/-- **Theorem 1.3(a) — No-Jump ($\lambda_v = 0$) Hedge-Ratio Identity (Heston Form):**
When $\lambda_v = 0$, $\Delta^{\mathrm{MV,rough}} = \partial_F C + \frac{\rho\nu}{F} \mathcal{V}^{\mathrm{rough}}$,
the Heston-form minimum-variance hedge ratio. This is an algebraic hedge-ratio identity at fixed
Greeks; it does not reduce multifactor rough-volatility dynamics to Heston dynamics. -/
theorem mv_delta_single_scale_heston_limit (F CF vegaRough ρ ν EjC Ej2 : ℝ) :
    mvDeltaRough F CF vegaRough ρ ν 0 EjC Ej2 = CF + (ρ * ν / F) * vegaRough := by
  sorry
/-- **Structural Contrast (Constant Jump Intensity Breaks $V_t$-Cancellation):**
Under state-independent jump intensity $\lambda_t \equiv \lambda_0$, the derivative of
$\Delta^{\mathrm{MV}}$ with respect to $V_t$ equals
$\frac{\lambda_0 (F (F C_F + \rho\nu \mathcal{V}^{\mathrm{rough}}) \mathbb{E}[(e^J-1)^2] - F \mathbb{E}[(e^J-1)\Delta_J C])}{F^2 (V + \lambda_0 \mathbb{E}[(e^J-1)^2])^2}$,
which is generically non-zero whenever $\lambda_0 \ne 0$. -/
theorem mv_delta_constant_intensity_deriv_V {F V : ℝ} (hF : F ≠ 0)
    (CF vegaRough ρ ν lam0 EjC Ej2 : ℝ) (hden : V + lam0 * Ej2 ≠ 0) :
    HasDerivAt (fun v : ℝ => mvDeltaConstIntensity F v CF vegaRough ρ ν lam0 EjC Ej2)
      ((lam0 * ((CF * F + ρ * ν * vegaRough) * Ej2 - EjC)) / (F * (V + lam0 * Ej2) ^ 2)) V := by
  sorry
/-- The dimensionless rough-variance share satisfies $w_t \in [0, 1]$ whenever
$V^{\mathrm{rough}} \ge 0$, $V^{\mathrm{fast}} \ge 0$, and $V^{\mathrm{rough}} + V^{\mathrm{fast}} > 0$. -/
theorem varShare_mem_Icc {Vrough Vfast : ℝ} (hVr : 0 ≤ Vrough) (hVf : 0 ≤ Vfast)
    (hVtot : 0 < Vrough + Vfast) :
    varShare Vrough Vfast ∈ Set.Icc (0 : ℝ) 1 := by
  sorry
/-- Two-scale variance-share affine combination for the scalar expression `mvDeltaRaw` at fixed scalar inputs (convex when $V^{\mathrm{rough}}, V^{\mathrm{fast}} \ge 0$ via `varShare_mem_Icc`; stochastic $\mathbb{Q}$-GKW interpretation is external). -/
theorem mv_delta_two_scale_convex_combination {F Vrough Vfast : ℝ}
    (hF : F ≠ 0) (hVtot : Vrough + Vfast ≠ 0)
    (CF vegaRough vegaFast ρ ν lamV EjC Ej2 : ℝ) (hden : 1 + lamV * Ej2 ≠ 0) :
    mvDeltaRaw F Vrough Vfast CF vegaRough vegaFast ρ ν lamV EjC Ej2 =
      varShare Vrough Vfast * mvDeltaRough F CF vegaRough ρ ν lamV EjC Ej2 +
        (1 - varShare Vrough Vfast) * mvDeltaFast F CF vegaFast ρ ν lamV EjC Ej2 := by
  sorry
/-- **Theorem 1.3(b) — Degree-0 Scaling Identity for the Totalized Quotient `mvDeltaRaw`:** For any $\alpha \ne 0$ at fixed Greeks and jump moments, `mvDeltaRaw` is invariant under $(V^{\mathrm{rough}}, V^{\mathrm{fast}}) \mapsto (\alpha V^{\mathrm{rough}}, \alpha V^{\mathrm{fast}})$. Its ordinary bracket-ratio hedge interpretation requires a nonzero forward bracket ($F \ne 0$, $V^{\mathrm{rough}} + V^{\mathrm{fast}} \ne 0$, $1 + \lambda_v E_{J^2} \ne 0$; at zero total variance the limit can depend on the approach when the rough and fast component hedges differ, so Lean's totalized value $0$ gives no continuous extension in general), and scaling nonnegative variances uses $\alpha > 0$. -/
theorem mv_delta_two_scale_homogeneous_deg_zero {F Vrough Vfast α : ℝ}
    (hα : α ≠ 0) (CF vegaRough vegaFast ρ ν lamV EjC Ej2 : ℝ) :
    mvDeltaRaw F (α * Vrough) (α * Vfast) CF vegaRough vegaFast ρ ν lamV EjC Ej2 =
      mvDeltaRaw F Vrough Vfast CF vegaRough vegaFast ρ ν lamV EjC Ej2 := by
  sorry
/-- **Theorem 1.3(b) — Exact Bias Relative to the Naive Single-Scale Formula:**
Holding the Greeks and jump moments $(C_F, \mathcal{V}^{\mathrm{rough}}, \mathcal{V}^{\mathrm{fast}}, E_{JC}, E_{J^2})$ fixed,
$$\Delta_t^{\mathrm{MV}}(V^{\mathrm{rough}}, V^{\mathrm{fast}}) - \Delta_t^{\mathrm{MV,rough}}
  = (1 - w_t) \cdot \frac{\frac{\rho \nu}{F_t}(\mathcal{V}^{\mathrm{fast}} - \mathcal{V}^{\mathrm{rough}})}{1 + \lambda_v \mathbb{E}[(e^J - 1)^2]}.$$ -/
theorem mv_delta_two_scale_naive_bias {F Vrough Vfast : ℝ}
    (hF : F ≠ 0) (hVtot : Vrough + Vfast ≠ 0)
    (CF vegaRough vegaFast ρ ν lamV EjC Ej2 : ℝ) (hden : 1 + lamV * Ej2 ≠ 0) :
    mvDeltaRaw F Vrough Vfast CF vegaRough vegaFast ρ ν lamV EjC Ej2 -
        mvDeltaRough F CF vegaRough ρ ν lamV EjC Ej2 =
      (1 - varShare Vrough Vfast) *
        (((ρ * ν / F) * (vegaFast - vegaRough)) / (1 + lamV * Ej2)) := by
  sorry
/-- **Theorem 1.3(b) — Exact Partial Derivative w.r.t. $V^{\mathrm{rough}}$:**
Holding the Greeks and jump moments $(C_F, \mathcal{V}^{\mathrm{rough}}, \mathcal{V}^{\mathrm{fast}}, E_{JC}, E_{J^2})$ fixed
(repricing an option while varying state variance also alters these Greeks implicitly),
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
  sorry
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
  sorry
/-- Exact complex characteristic function of negative exponential crash jumps $J \sim -\mathrm{Exp}(1/\mu_J)$:
$\mathbb{E}[e^{i u J}] = \int_0^\infty e^{-i u x} \frac{1}{\mu_J} e^{-x/\mu_J}\,dx = \frac{1}{1 + i u \mu_J}$
for all $\mu_J > 0$ and $u \in \mathbb{C}$ with $\operatorname{Im}(u) < 1 / \mu_J$. -/
theorem exp_jump_char_func {μ : ℝ} (hμ : 0 < μ) {u : ℂ} (hu : u.im < 1 / μ) :
    ∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * u * (x : ℂ)) * ((expJumpDensity μ x : ℝ) : ℂ) =
      1 / (1 + Complex.I * u * (μ : ℂ)) := by
  sorry
/-- **Theorem 1.3(c) — Exact First Moment of Negative Exponential Crash Jumps:**
For $J \sim -\mathrm{Exp}(1/\mu_J)$ ($\mu_J > 0$),
$$\mathbb{E}[e^J - 1] = \int_0^\infty (e^{-x} - 1)\,\frac{1}{\mu_J} e^{-x/\mu_J}\,dx = -\frac{\mu_J}{1 + \mu_J}.$$ -/
theorem exp_jump_first_moment {μ : ℝ} (hμ : 0 < μ) :
    ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) - 1) * expJumpDensity μ x = -μ / (1 + μ) := by
  sorry
/-- **Theorem 1.3(c) — Exact Second Moment of Negative Exponential Crash Jumps:**
For $J \sim -\mathrm{Exp}(1/\mu_J)$ ($\mu_J > 0$),
$$\mathbb{E}[(e^J - 1)^2] = \int_0^\infty (e^{-x} - 1)^2\,\frac{1}{\mu_J} e^{-x/\mu_J}\,dx
  = \frac{2\mu_J^2}{(1 + \mu_J)(1 + 2\mu_J)}.$$ -/
theorem exp_jump_second_moment {μ : ℝ} (hμ : 0 < μ) :
    ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) - 1) ^ 2 * expJumpDensity μ x =
      2 * μ ^ 2 / ((1 + μ) * (1 + 2 * μ)) := by
  sorry
/-- Exact first moment of upward exponential jumps $J_{\mathrm{up}} \sim \mathrm{Exp}(1/\mu_{\mathrm{up}})$
(`MS-ARJ-DE`), requiring $\mu_{\mathrm{up}} < 1$:
$\mathbb{E}[e^{J_{\mathrm{up}}} - 1] = \frac{\mu_{\mathrm{up}}}{1 - \mu_{\mathrm{up}}}$. -/
theorem exp_up_jump_first_moment {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∫ x in Set.Ioi (0 : ℝ), (Real.exp x - 1) * expJumpDensity μ x = μ / (1 - μ) := by
  sorry
/-- Exact second moment of upward exponential jumps $J_{\mathrm{up}} \sim \mathrm{Exp}(1/\mu_{\mathrm{up}})$
(`MS-ARJ-DE`), requiring $\mu_{\mathrm{up}} < 1/2$:
$\mathbb{E}[(e^{J_{\mathrm{up}}} - 1)^2] = \frac{2\mu_{\mathrm{up}}^2}{(1 - \mu_{\mathrm{up}})(1 - 2\mu_{\mathrm{up}})}$. -/
theorem exp_up_jump_second_moment {μ : ℝ} (hμ0 : 0 < μ) (hμ_half : μ < 1 / 2) :
    ∫ x in Set.Ioi (0 : ℝ), (Real.exp x - 1) ^ 2 * expJumpDensity μ x =
      2 * μ ^ 2 / ((1 - μ) * (1 - 2 * μ)) := by
  sorry
/-- **Theorem 1.3(3) — Exact Factor Derivative w.r.t. $Y^{(k)}$:**
$\frac{\partial \varphi}{\partial Y^{(k)}} = c_k \psi_k\,\varphi$. -/
theorem affineCharFunc_hasDerivAt_Y {K : ℕ} (φ Dfast : ℂ) (c ψ Y : Fin K → ℂ) (Vfast : ℂ)
    (k : Fin K) :
    HasDerivAt (fun y : ℂ => affineCharFunc φ Dfast c ψ (Function.update Y k y) Vfast)
      (c k * ψ k * affineCharFunc φ Dfast c ψ Y Vfast) (Y k) := by
  sorry
/-- **Theorem 1.3(3) — Single-Solve Rough Vega Sum Identity:**
$\sum_{k=0}^{K-1} (c_k \psi_k\,\varphi) = (\sum_{k=0}^{K-1} c_k \psi_k)\,\varphi = W\,\varphi$. -/
theorem affineCharFunc_sum_Y_deriv {K : ℕ} (φ Dfast : ℂ) (c ψ Y : Fin K → ℂ) (Vfast : ℂ) :
    (∑ k : Fin K, c k * ψ k * affineCharFunc φ Dfast c ψ Y Vfast) =
      (∑ k : Fin K, c k * ψ k) * affineCharFunc φ Dfast c ψ Y Vfast := by
  sorry
/-- **Theorem 1.3(3) — Exact Factor Derivative w.r.t. $V^{\mathrm{fast}}$:**
$\frac{\partial \varphi}{\partial V^{\mathrm{fast}}} = D_{\mathrm{fast}}\,\varphi$. -/
theorem affineCharFunc_hasDerivAt_Vfast {K : ℕ} (φ Dfast : ℂ) (c ψ Y : Fin K → ℂ) (Vfast : ℂ) :
    HasDerivAt (fun vf : ℂ => affineCharFunc φ Dfast c ψ Y vf)
      (Dfast * affineCharFunc φ Dfast c ψ Y Vfast) Vfast := by
  sorry
theorem ntbHalfWidth_nonneg {cNtb κTc : ℝ} (hc : 0 ≤ cNtb) (hκ : 0 ≤ κTc) (F Γ : ℝ) :
    0 ≤ ntbHalfWidth cNtb κTc F Γ := by
  sorry
/-- Exact scale invariance of the cube-root no-trade-band half-width: under unit rescaling
$F \mapsto \alpha F$ and $\Gamma = \partial_F^2 C \mapsto \Gamma / \alpha$ ($\alpha \ne 0$),
the dollar-gamma product $F \Gamma$ and hence $\delta_{\mathrm{NTB}}$ are strictly invariant. -/
theorem ntbHalfWidth_scale_invariant (cNtb κTc F Γ : ℝ) {α : ℝ} (hα : α ≠ 0) :
    ntbHalfWidth cNtb κTc (α * F) (Γ / α) = ntbHalfWidth cNtb κTc F Γ := by
  sorry
/-- The clamped hedge holding always lies inside the target band $[\Delta - \delta, \Delta + \delta]$. -/
theorem ntbClamp_mem_band (hPrev Δ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Δ - δ ≤ ntbClamp hPrev Δ δ ∧ ntbClamp hPrev Δ δ ≤ Δ + δ := by
  sorry
/-- Exact no-trade property: `ntbClamp hPrev Δ δ = hPrev` iff $|h_{\mathrm{prev}} - \Delta| \le \delta$. -/
theorem ntbClamp_eq_self_iff (hPrev Δ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ntbClamp hPrev Δ δ = hPrev ↔ |hPrev - Δ| ≤ δ := by
  sorry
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
    (∀ K : ℝ, callPrice μ F₁ K ≤ callPrice μ F₂ K) := by
  sorry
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
  sorry
/-- Exact first derivative of SSVI total implied variance w.r.t. log-moneyness $k$. -/
theorem ssviTotalVar_hasDerivAt (k θ φ ρ : ℝ) (hρ : |ρ| < 1) :
    HasDerivAt (fun x : ℝ => ssviTotalVar x θ φ ρ) (ssviTotalVarDeriv k θ φ ρ) k := by
  sorry
/-- Exact closed-form second derivative identity for SSVI total implied variance w.r.t.
log-moneyness $k$ for $|\rho| < 1$ (strict convexity $w''(k) > 0$ is proved under the sufficient
conditions $\theta > 0$ and $\varphi > 0$ in the library theorem `ssviTotalVarSecondDeriv_pos`,
which is not selected in `comparator.json`; on $|\rho| < 1$, positivity holds whenever
$\theta > 0$ and $\varphi \ne 0$). -/
theorem ssviTotalVarDeriv_hasDerivAt (k θ φ ρ : ℝ) (hρ : |ρ| < 1) :
    HasDerivAt (fun x : ℝ => ssviTotalVarDeriv x θ φ ρ) (ssviTotalVarSecondDeriv k θ φ ρ) k := by
  sorry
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
  sorry
/-- SSVI-specific uniform wing-slope bound: under the smooth positive-slice domain
$\theta > 0$, $\varphi > 0$, $|\rho| < 1$ and the strict Gatheral–Jacquier (2014) Theorem 4.2
condition $\theta \varphi (1 + |\rho|) < 4$, we have $|w'(k)| < 2$ for every $k \in \mathbb{R}$.

This model-specific derivative inequality is distinct from Roger Lee's (2004) general asymptotic
moment-formula bound $\limsup_{|k| \to \infty} w(k)/|k| \le 2$, which it implies for SSVI under
this condition. -/
theorem ssvi_wing_slope_bound (k : ℝ) {θ φ ρ : ℝ}
    (hθ : 0 < θ) (hφ : 0 < φ) (hρ : |ρ| < 1) (hlin : θ * φ * (1 + |ρ|) < 4) :
    |ssviTotalVarDeriv k θ φ ρ| < 2 := by
  sorry
/-- **Pointwise Durrleman Density Positivity (Lean-Checked Pointwise Strengthening of Gatheral–Jacquier 2014, Thm. 4.2):**
Under $\theta > 0$, $\varphi > 0$, $|\rho| < 1$, $\theta \varphi (1 + |\rho|) \le 4$, and
$\theta \varphi^2 (1 + |\rho|) \le 4$, the Durrleman density function is strictly positive
(`0 < ssviDurrlemanG k θ φ ρ`) for **every** log-moneyness $k \in \mathbb{R}$. This is a
Lean-checked pointwise strengthening of the Gatheral–Jacquier (2014, Thm. 4.2) inequality at the
boundary $\theta \varphi (1 + |\rho|) = 4$; no novelty is claimed relative to later SVI/SSVI
no-arbitrage work. It does not itself conclude a quantitative lower bound or formalize the separate
option-price right-tail limit $d_+ \to -\infty$ needed for full absence of butterfly arbitrage
(for which Gatheral and Jacquier's Theorem 4.2 assumes the sufficient strict condition
$\theta \varphi (1 + |\rho|) < 4$, used as a hypothesis by `ssvi_wing_slope_bound`; note that
$\theta \varphi (1 + |\rho|) < 4$ is sufficient rather than necessary for $d_+ \to -\infty$, since
the right-wing slope is $\theta \varphi (1 + \rho)/2$). -/
theorem ssvi_thm42_durrleman_pos (k : ℝ) {θ φ ρ : ℝ}
    (hθ : 0 < θ) (hφ : 0 < φ) (hρ : |ρ| < 1)
    (hlin : θ * φ * (1 + |ρ|) ≤ 4) (hquad : θ * φ ^ 2 * (1 + |ρ|) ≤ 4) :
    0 < ssviDurrlemanG k θ φ ρ := by
  sorry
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
/-- Single-solve frozen-grid finite COS-sum partial derivatives w.r.t. $Y^{(k)}$ (summing to the $W_m$ accumulator) and $V^{\mathrm{fast}}$ ($D_{\mathrm{fast},m}$ accumulator). -/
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
  sorry
end COSDifferentiation
end OptionPricingMSARJ
