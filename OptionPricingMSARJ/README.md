# `OptionPricingMSARJ`: Pure-Kernel Lean 4 Formalization of Multi-Scale Affine Rough-Jump (`MS-ARJ`) Option Pricing and Minimum-Variance Hedging

Unconditional pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of the core structural theorems of **Multi-Scale Affine Rough-Jump (`MS-ARJ`) Option Pricing and Minimum-Variance No-Trade-Band Hedging**.

**Provenance & Review Status:** Generated and checked by AI systems. **No human mathematician has yet refereed the proof.**

Every declaration in `Solution.lean` and the `OptionPricingMSARJ` proof library is proved from first principles with **zero `sorry`**, **zero `admit`**, **zero custom axioms**, **zero `opaque`/`unsafe`/`implemented_by`/`extern`**, and **zero `native_decide`** (`allow_native_decide: false`; `Lean.ofReduceBool` and `Lean.trustCompiler` absent; all `226` declarations explicitly listed in [Verify.lean](Verify.lean) depend on at most `{propext, Classical.choice, Quot.sound}`). The separate specification [../Challenge.lean](../Challenge.lean) intentionally contains 65 `sorry` placeholders checked against `Solution.lean` by Comparator per `comparator.json`.

## File Layout & Formalized Results

0. **[Defs.lean](Defs.lean) — Unified Public Specification Definitions (63 declarations):**
   - Pure term-mode definitions and structures shared across all pillars, matching [../Challenge.lean](../Challenge.lean) in imports, section scopes, and declaration order.

1. **[Basic.lean](Basic.lean) — Foundational Real/Complex Helpers & Grid Specifications (25 declarations; 3 core definitions live in `Defs.lean`):**
   - Strict real exponential inequalities (`exp_neg_lt_one`, `one_sub_exp_neg_pos`, `one_sub_exp_neg_lt_self`, `one_add_mul_exp_neg_lt_one`, `two_mul_exp_neg_aux_pos`).
   - Exact exponential-integrator basis functions `phi1` and `phi2` with unconditional positivity and strict ordering $0 < \varphi_1(z) - \varphi_2(z) < \varphi_2(z) < \varphi_1(z)$ for all $z > 0$ (`phi1_pos`, `phi2_pos`, `phi1_sub_phi2_pos`, `phi1_sub_phi2_lt_phi2`).
   - Closed-form complex principal square root `principalSqrtPosRe` with $\operatorname{Re}(\sqrt{z}) \ge 0$ (`principalSqrtPosRe_sq`, `principalSqrtPosRe_sq_of_re_pos`).
   - Deterministic Theorem 1.1 log-grid specifications (`LiftGridSpec`, `LiftGridSpec.ofBounds`, `specK3`, `specK4`, `specK5`).

2. **[KernelLift.lean](KernelLift.lean) — Theorem 1.1: Complete Monotonicity, Positivity, Continuous Heston Boundary Limit, & 3-Way $L^1([0,1])$ Split (40 declarations; 5 core definitions live in `Defs.lean`):**
   - Exact geometric-tail-summed log-trapezoid map (`liftWeight`, `liftRate`, `kernelLift`, `kernelLiftSpec`) and fractional Volterra kernel (`exactKernel`).
   - Exact geometric left-tail 0th and 1st Laplace moment-matching `HasSum` identities (`liftWeight_zero_hasSum`, `liftWeight_mul_rate_zero_hasSum`).
   - Strict positivity and strict rate ordering for $h > 0, H \in (0, 1/2)$ (`liftWeight_pos`, `liftRate_pos`, `liftRate_strictMono`, `kernelLift_pos`, `kernelLiftSpec_pos`).
   - **Strict Complete Monotonicity** via Mathlib `iteratedDeriv` (`iteratedDeriv_kernelLift`, `kernel_lift_completely_monotone_eq`, `kernel_lift_completely_monotone`, `kernel_lift_completely_monotone_spec`): $(-1)^m \frac{d^m}{dt^m} K_H^{(K)}(t) = \sum_{j=0}^{K-1} c_j \lambda_j^m e^{-\lambda_j t} > 0$ for every $m \in \mathbb{N}$ and every $t \in \mathbb{R}$.
   - **Continuous Heston Boundary Limit ($H \to (1/2)^-$)** (`liftWeight_zero_tendsto_one`, `liftRate_zero_tendsto_zero`, `liftWeight_succ_tendsto_zero`, `kernel_lift_limit_half`, `kernel_lift_uniform_bound`, `kernel_lift_uniform_limit_half`): pointwise and uniform convergence $K_H^{(K)} \to 1$ on every compact $[0, T]$.
   - **Euler Reflection Pole Cancellation & Exact 3-Way $L^1([0,1])$ Split** (`gamma_reflection_pole_cancel`, `exactKernel_head_integral`, `kernelLift_head_integral_exact`, `kernelLift_head_integral_le`, `kernel_lift_l1_three_way_split`, `kernel_lift_l1_three_way_closed_head`).

3. **[RiccatiMartingale.lean](RiccatiMartingale.lean) — Theorem 1.2: Standardized $Y$-Basis Riccati ODE, Martingale Conservation, Nested Limits, & Split-Linear Unconditional A-Stability (33 declarations; 31 core definitions/structures live in `Defs.lean`):**
   - Full standardized $Y$-basis two-scale affine `MS-ARJ` and double-exponential `MS-ARJ-DE` Riccati systems (`riccatiRHS_rough`, `riccatiRHS_fast`, `riccatiRHS_phi`, `riccatiRHS_rough_DE`, `riccatiRHS_fast_DE`, `riccatiRHS_phi_DE`) plus closed-form CIR fast-shock ODE verification (`cirFastD`, `cirFastD_hasDerivAt`).
   - **Theorem 1.2(a) — Exact Algebraic $Y$-Basis Itô Drift Cancellation** for all $K \in \mathbb{N}$ (`y_basis_ito_drift_zero`, `y_basis_ito_drift_zero_DE`).
   - **Theorem 1.2(b) — Exact Martingale Fixed Points & Discrete IET Preservation:** `riccati_martingale_fixed_point`, `riccati_martingale_fixed_point_DE`, `riccati_normalization_zero`, `cirFastD_neg_I`, exact scalar-quadratic Citardauq collapse (`ietStep_satisfies_quadratic`), non-degenerate denominator (`iet_step_martingale_denom_ne_zero`), and all-steps zero-state / $\varphi(-i; T) \equiv 1$ preservation (`iet_step_preserves_martingale`, `iet_run_preserves_martingale`, with genuine non-zero Citardauq denominators at each step whenever $\operatorname{Re}(1 - \gamma_n(\rho\nu - \kappa)) > 0$ by `iet_step_martingale_denom_ne_zero`).
   - **Theorem 1.2(c) — Exact Nested Degenerations:** Heston (1993) (`heston_riccati_exact_limit`, `heston_riccati_exact_limit_via_rate`), Black–Scholes–Merton (1973) constant-term $\phi$-ODE identity (`bsm_riccati_phi_rhs_exact`, `bsm_exact_char_exponent`; not a recovery of the complete affine characteristic function), and Bates-SVJ-VP (`bates_vp_riccati_exact_limit`).
   - **Theorem 1.2(d) — Exact Unconditional A-Stability (Split Scalar Linear Test Equation):** pure real contraction in $(0, 1)$ (`iet_pure_decay_in_unit_interval`), full complex closed left-half-plane A-stability $|R_{\mathrm{IET}}(z, \zeta)| < 1$ for all $z > 0, \operatorname{Re}(\zeta) \le 0$ (`iet_unconditional_A_stability`), and trapezoidal boundary A-stability (`iet_trapezoidal_A_stability`).

4. **[MinVarianceDelta.lean](MinVarianceDelta.lean) — Theorem 1.3: $Q$-GKW Minimum-Variance Delta, Exact Exponential Jump Moments, Finite COS-Sum Accumulators, & `MV-NTB` (32 declarations; 14 core definitions live in `Defs.lean`):**
   - **Theorem 1.3(a) — Exact Single-Scale $V_t$-Cancellation (algebraic bracket-ratio statements holding the Greeks and jump moments $(C_F, \mathcal{V}^{\mathrm{rough}}, \mathcal{V}^{\mathrm{fast}}, E_{JC}, E_{J^2})$ fixed; repricing an option while varying state variance also alters these Greeks implicitly):** `mv_delta_single_scale_vt_independent`, `mv_delta_single_scale_Y_vt_independent`, `mv_delta_single_scale_deriv_V_zero` ($\partial \Delta^{\mathrm{MV}} / \partial V_t \equiv 0$), `mv_delta_single_scale_residual_form`, `mv_delta_single_scale_heston_limit`, and constant-intensity contrast `mv_delta_constant_intensity_deriv_V`.
   - **Theorem 1.3(b) — Exact Two-Scale Variance-Share Convex Combination (same fixed-Greeks convention):** `varShare_mem_Icc`, `mv_delta_two_scale_convex_combination`, strict degree-0 homogeneity (`mv_delta_two_scale_homogeneous_deg_zero`, `mv_delta_two_scale_deriv_scale_zero`), reduction to Part (a) at $w_t = 1$ (`mv_delta_two_scale_reduces_to_single_scale`), exact naive single-scale bias law (`mv_delta_two_scale_naive_bias`, `mv_delta_two_scale_naive_bias_unit_spot`), and non-zero rough-variance sensitivity (`mv_delta_two_scale_deriv_Vrough`, `mv_delta_two_scale_deriv_Vrough_ne_zero`).
   - **Theorem 1.3(c) — Measure-Theoretic Exponential Jump Moments (Lebesgue Integrals on $(0, \infty)$):** `exp_density_integral_one`, `exp_jump_laplace_real`, complex CF `exp_jump_char_func`, `exp_jump_first_moment` ($-\frac{\mu_J}{1+\mu_J}$), `exp_jump_second_moment` ($\frac{2\mu_J^2}{(1+\mu_J)(1+2\mu_J)}$), and upward `MS-ARJ-DE` moments (`exp_up_jump_first_moment` for $\mu_{\mathrm{up}} < 1$, `exp_up_jump_second_moment` for $\mu_{\mathrm{up}} < 1/2$).
   - **Section 3.3 — Single-Riccati-Solve Factor Vegas, Finite COS-Sum Differentiated Accumulators, & Cube-Root No-Trade Band:** `affineCharFunc_hasDerivAt_Y`, `affineCharFunc_sum_Y_deriv`, `affineCharFunc_hasDerivAt_Vfast`, `cosSumPrice_single_solve_accumulators`, `ntbHalfWidth_nonneg`, `ntbHalfWidth_scale_invariant`, `ntbClamp_mem_band`, `ntbClamp_eq_self_iff`.

5. **[StaticNoArbitrage.lean](StaticNoArbitrage.lean) — Exact 6-Law Martingale Static No-Arbitrage & Gatheral–Jacquier (2014) SSVI Sufficiency (33 declarations; 10 core definitions live in `Defs.lean`):**
   - Measure-theoretic proofs over arbitrary probability spaces `(Ω, m₀, μ)` (`[IsProbabilityMeasure μ]`) of all 6 static no-arbitrage laws: Put–Call Parity (`martingale_put_call_parity`, `martingale_disc_put_call_parity`), Intrinsic & Upper Bounds (`martingale_call_bounds`), Strike Monotonicity (`martingale_strike_monotonicity`), Call-Spread Slope (`martingale_call_spread_slope`), Butterfly Convexity (`martingale_butterfly_convexity`, `martingale_butterfly_slope_mono`), and Calendar Monotonicity via `MeasureTheory.setIntegral_condExp` (`martingale_calendar_monotonicity`, `martingale_normalized_calendar_monotonicity`, `finite_martingale_calendar_monotonicity`), bundled in `martingale_all_six_static_no_arbitrage_laws`.
   - Gatheral–Jacquier (2014) SSVI exact first/second log-moneyness derivatives (`ssviTotalVar_hasDerivAt`, `ssviTotalVarDeriv_hasDerivAt`, plus library strict-convexity theorem `ssviTotalVarSecondDeriv_pos` under $\theta, \varphi > 0$), **Theorem 4.1** pointwise $\theta$-derivative non-negativity component $\partial_\theta w(k, \theta) \ge 0$ (`ssviTotalVarThetaDeriv`, `ssvi_thm41_calendar_deriv_nonneg`, `ssvi_thm41_calendar_hasDerivAt_nonneg`; full surface-level calendar monotonicity over maturity additionally requires $\theta(T)$ non-decreasing in maturity $T$), an SSVI-specific uniform wing-slope bound $|w'(k)| < 2$ for every $k$ under the hypothesis $\theta\varphi(1+|\rho|) < 4$ (`ssvi_wing_slope_bound`; a model-specific derivative inequality, distinct from Lee's (2004) general asymptotic moment-formula bound), and **Theorem 4.2** pointwise Durrleman density positivity $g(k) > 0$ everywhere on $\mathbb{R}$ (`ssvi_thm42_durrleman_pos` under $\theta > 0, \varphi > 0, |\rho| < 1, \theta\varphi(1+|\rho|) \le 4$, and $\theta\varphi^2(1+|\rho|) \le 4$; full absence of butterfly arbitrage additionally requires the separate option-price right-tail limit $d_+ \to -\infty$, for which Gatheral and Jacquier's Theorem 4.2 assumes the sufficient strict condition $\theta\varphi(1+|\rho|) < 4$).

6. **[Sanity.lean](Sanity.lean) (191 theorems):** Kernel-bound non-vacuity witnesses (`65/65`) for all 65 compared theorems in [../Challenge.lean](../Challenge.lean) plus `126` affirmative and negative tests covering all `63` primary specification definitions and structures in `Defs.lean` / `Challenge.lean` (note that auxiliary library definitions outside `Defs.lean`, such as `LiftGridSpec` and `discCallPrice`, are not included in this `63`-definition denominator).

7. **[Verify.lean](Verify.lean):** Kernel `#check @...` and `#print axioms ...` audit covering all `226` declarations explicitly listed in `Verify.lean` (`63 + 25 + 40 + 33 + 32 + 33` across `OptionPricingMSARJ`; `axioms.out`: all `226` depend on `{propext, Classical.choice, Quot.sound}` only).

## Build and Verification

From the package root, note that default Lake targets in `lakefile.toml` build `OptionPricingMSARJ`, `Challenge`, and `Solution` only; `OptionPricingMSARJ.Sanity` and `OptionPricingMSARJ.Verify` are outside the default import closure and must be built explicitly:

```bash
# 1. Build default library and comparator targets (OptionPricingMSARJ, Challenge, Solution)
lake build

# 2. Elaborate all 191 sanity/witness theorems and audit all 226 declarations
lake build OptionPricingMSARJ.Sanity OptionPricingMSARJ.Verify

# 3. Reproduce the #check and #print axioms transcript matching OptionPricingMSARJ/axioms.out
lake env lean OptionPricingMSARJ/Verify.lean

# 4a. Trigger the pinned Palomar preflight workflow (../.github/workflows/palomar-preflight.yml)
gh workflow run palomar-preflight.yml

# 4b. Or inspect Solution axioms locally for all 65 theorems listed in comparator.json
python3 -c 'import json; c=json.load(open("comparator.json")); print("import Solution\n" + "\n".join(f"#print axioms {t}" for t in c["theorem_names"]))' | lake env lean --stdin
```

Full Palomar Comparator theorem-signature and transitive-definition comparison between `Challenge.lean` and `Solution.lean` against `comparator.json` (65/65 compared theorems, standard axioms only) is pinned in [../.github/workflows/palomar-preflight.yml](../.github/workflows/palomar-preflight.yml) (`PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@14aa8d6b3c2f14a8540605e37144560b9a00e7e7`, `comparator_config_path: "comparator.json"`).
