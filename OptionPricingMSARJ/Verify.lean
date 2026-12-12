/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptionPricingMSARJ

/-!
# Kernel Type and Axiom Verification Audit for `OptionPricingMSARJ`

Verifies via `#check` and `#print axioms` that all `232` explicitly listed declarations
(explicitly authored structures, definitions, and theorems across `Defs`, `Basic`, `KernelLift`,
`RiccatiMartingale`, `MinVarianceDelta`, and `StaticNoArbitrage`; compiler-generated structure
projections such as `IETState.A`, `IETState.W`, `IETState.φ`, and `IETState.ψ` are not separately
queried here) compile cleanly and depend ONLY on Lean 4's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) — NEVER `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
or any custom axiom.
-/

-- 1. Foundational Real/Complex Helpers & Grid Specifications (`Basic.lean`, 30 declarations)
#check @OptionPricingMSARJ.exp_neg_lt_one
#check @OptionPricingMSARJ.exp_neg_le_one
#check @OptionPricingMSARJ.one_sub_exp_neg_pos
#check @OptionPricingMSARJ.one_sub_exp_neg_lt_self
#check @OptionPricingMSARJ.one_add_mul_exp_neg_lt_one
#check @OptionPricingMSARJ.exp_neg_quad_aux_pos
#check @OptionPricingMSARJ.two_mul_exp_neg_aux_pos
#check @OptionPricingMSARJ.phi1
#check @OptionPricingMSARJ.phi2
#check @OptionPricingMSARJ.phi1_zero
#check @OptionPricingMSARJ.phi2_zero
#check @OptionPricingMSARJ.exp_neg_add_mul_phi1
#check @OptionPricingMSARJ.phi1_pos
#check @OptionPricingMSARJ.phi2_pos
#check @OptionPricingMSARJ.phi1_sub_phi2_pos
#check @OptionPricingMSARJ.phi2_lt_phi1
#check @OptionPricingMSARJ.phi1_sub_phi2_lt_phi2
#check @OptionPricingMSARJ.phi1_sub_phi2_le_phi2
#check @OptionPricingMSARJ.phi2_le_half
#check @OptionPricingMSARJ.mul_phi1_hasDerivAt
#check @OptionPricingMSARJ.principalSqrtPosRe
#check @OptionPricingMSARJ.principalSqrtPosRe_re_nonneg
#check @OptionPricingMSARJ.principalSqrtPosRe_sq
#check @OptionPricingMSARJ.principalSqrtPosRe_zero
#check @OptionPricingMSARJ.principalSqrtPosRe_sq_of_re_pos
#check @OptionPricingMSARJ.LiftGridSpec
#check @OptionPricingMSARJ.LiftGridSpec.ofBounds
#check @OptionPricingMSARJ.specK3
#check @OptionPricingMSARJ.specK4
#check @OptionPricingMSARJ.specK5

#print axioms OptionPricingMSARJ.exp_neg_lt_one
#print axioms OptionPricingMSARJ.exp_neg_le_one
#print axioms OptionPricingMSARJ.one_sub_exp_neg_pos
#print axioms OptionPricingMSARJ.one_sub_exp_neg_lt_self
#print axioms OptionPricingMSARJ.one_add_mul_exp_neg_lt_one
#print axioms OptionPricingMSARJ.exp_neg_quad_aux_pos
#print axioms OptionPricingMSARJ.two_mul_exp_neg_aux_pos
#print axioms OptionPricingMSARJ.phi1
#print axioms OptionPricingMSARJ.phi2
#print axioms OptionPricingMSARJ.phi1_zero
#print axioms OptionPricingMSARJ.phi2_zero
#print axioms OptionPricingMSARJ.exp_neg_add_mul_phi1
#print axioms OptionPricingMSARJ.phi1_pos
#print axioms OptionPricingMSARJ.phi2_pos
#print axioms OptionPricingMSARJ.phi1_sub_phi2_pos
#print axioms OptionPricingMSARJ.phi2_lt_phi1
#print axioms OptionPricingMSARJ.phi1_sub_phi2_lt_phi2
#print axioms OptionPricingMSARJ.phi1_sub_phi2_le_phi2
#print axioms OptionPricingMSARJ.phi2_le_half
#print axioms OptionPricingMSARJ.mul_phi1_hasDerivAt
#print axioms OptionPricingMSARJ.principalSqrtPosRe
#print axioms OptionPricingMSARJ.principalSqrtPosRe_re_nonneg
#print axioms OptionPricingMSARJ.principalSqrtPosRe_sq
#print axioms OptionPricingMSARJ.principalSqrtPosRe_zero
#print axioms OptionPricingMSARJ.principalSqrtPosRe_sq_of_re_pos
#print axioms OptionPricingMSARJ.LiftGridSpec
#print axioms OptionPricingMSARJ.LiftGridSpec.ofBounds
#print axioms OptionPricingMSARJ.specK3
#print axioms OptionPricingMSARJ.specK4
#print axioms OptionPricingMSARJ.specK5

-- 2. Theorem 1.1: Complete Monotonicity, Positivity, H -> (1/2)^- Limit, & L^1 Split (`KernelLift.lean`, 45 declarations)
#check @OptionPricingMSARJ.betaOfH
#check @OptionPricingMSARJ.liftWeight
#check @OptionPricingMSARJ.liftRate
#check @OptionPricingMSARJ.kernelLift
#check @OptionPricingMSARJ.kernelLiftSpec
#check @OptionPricingMSARJ.exactKernel
#check @OptionPricingMSARJ.betaOfH_pos
#check @OptionPricingMSARJ.betaOfH_lt_half
#check @OptionPricingMSARJ.sin_pi_beta_pos
#check @OptionPricingMSARJ.liftWeight_pos
#check @OptionPricingMSARJ.liftRate_pos
#check @OptionPricingMSARJ.liftRate_zero_lt_exp_s0
#check @OptionPricingMSARJ.liftRate_strictMono
#check @OptionPricingMSARJ.kernelLift_pos
#check @OptionPricingMSARJ.kernelLiftSpec_pos
#check @OptionPricingMSARJ.kernelLift_le_sum_weights
#check @OptionPricingMSARJ.liftWeight_zero_hasSum
#check @OptionPricingMSARJ.liftWeight_mul_rate_zero_hasSum
#check @OptionPricingMSARJ.iteratedDeriv_exp_sum
#check @OptionPricingMSARJ.iteratedDeriv_kernelLift
#check @OptionPricingMSARJ.kernel_lift_completely_monotone_eq
#check @OptionPricingMSARJ.kernel_lift_completely_monotone
#check @OptionPricingMSARJ.kernel_lift_completely_monotone_spec
#check @OptionPricingMSARJ.tendsto_betaOfH_zero_right
#check @OptionPricingMSARJ.tendsto_sin_pi_div_pi_mul
#check @OptionPricingMSARJ.tendsto_one_sub_exp_neg_div
#check @OptionPricingMSARJ.liftWeight_zero_tendsto_one
#check @OptionPricingMSARJ.liftRate_zero_tendsto_zero
#check @OptionPricingMSARJ.liftWeight_succ_tendsto_zero
#check @OptionPricingMSARJ.kernel_lift_limit_half
#check @OptionPricingMSARJ.kernel_lift_uniform_bound
#check @OptionPricingMSARJ.kernel_lift_uniform_limit_half
#check @OptionPricingMSARJ.exactKernel_eq_beta
#check @OptionPricingMSARJ.exactKernel_pos
#check @OptionPricingMSARJ.exactKernel_nonneg
#check @OptionPricingMSARJ.gamma_reflection_pole_cancel
#check @OptionPricingMSARJ.exactKernel_intervalIntegrable
#check @OptionPricingMSARJ.kernelLift_continuous
#check @OptionPricingMSARJ.kernelLift_intervalIntegrable
#check @OptionPricingMSARJ.kernel_diff_abs_intervalIntegrable
#check @OptionPricingMSARJ.exactKernel_head_integral
#check @OptionPricingMSARJ.kernelLift_head_integral_exact
#check @OptionPricingMSARJ.kernelLift_head_integral_le
#check @OptionPricingMSARJ.kernel_lift_l1_three_way_split
#check @OptionPricingMSARJ.kernel_lift_l1_three_way_closed_head

#print axioms OptionPricingMSARJ.betaOfH
#print axioms OptionPricingMSARJ.liftWeight
#print axioms OptionPricingMSARJ.liftRate
#print axioms OptionPricingMSARJ.kernelLift
#print axioms OptionPricingMSARJ.kernelLiftSpec
#print axioms OptionPricingMSARJ.exactKernel
#print axioms OptionPricingMSARJ.betaOfH_pos
#print axioms OptionPricingMSARJ.betaOfH_lt_half
#print axioms OptionPricingMSARJ.sin_pi_beta_pos
#print axioms OptionPricingMSARJ.liftWeight_pos
#print axioms OptionPricingMSARJ.liftRate_pos
#print axioms OptionPricingMSARJ.liftRate_zero_lt_exp_s0
#print axioms OptionPricingMSARJ.liftRate_strictMono
#print axioms OptionPricingMSARJ.kernelLift_pos
#print axioms OptionPricingMSARJ.kernelLiftSpec_pos
#print axioms OptionPricingMSARJ.kernelLift_le_sum_weights
#print axioms OptionPricingMSARJ.liftWeight_zero_hasSum
#print axioms OptionPricingMSARJ.liftWeight_mul_rate_zero_hasSum
#print axioms OptionPricingMSARJ.iteratedDeriv_exp_sum
#print axioms OptionPricingMSARJ.iteratedDeriv_kernelLift
#print axioms OptionPricingMSARJ.kernel_lift_completely_monotone_eq
#print axioms OptionPricingMSARJ.kernel_lift_completely_monotone
#print axioms OptionPricingMSARJ.kernel_lift_completely_monotone_spec
#print axioms OptionPricingMSARJ.tendsto_betaOfH_zero_right
#print axioms OptionPricingMSARJ.tendsto_sin_pi_div_pi_mul
#print axioms OptionPricingMSARJ.tendsto_one_sub_exp_neg_div
#print axioms OptionPricingMSARJ.liftWeight_zero_tendsto_one
#print axioms OptionPricingMSARJ.liftRate_zero_tendsto_zero
#print axioms OptionPricingMSARJ.liftWeight_succ_tendsto_zero
#print axioms OptionPricingMSARJ.kernel_lift_limit_half
#print axioms OptionPricingMSARJ.kernel_lift_uniform_bound
#print axioms OptionPricingMSARJ.kernel_lift_uniform_limit_half
#print axioms OptionPricingMSARJ.exactKernel_eq_beta
#print axioms OptionPricingMSARJ.exactKernel_pos
#print axioms OptionPricingMSARJ.exactKernel_nonneg
#print axioms OptionPricingMSARJ.gamma_reflection_pole_cancel
#print axioms OptionPricingMSARJ.exactKernel_intervalIntegrable
#print axioms OptionPricingMSARJ.kernelLift_continuous
#print axioms OptionPricingMSARJ.kernelLift_intervalIntegrable
#print axioms OptionPricingMSARJ.kernel_diff_abs_intervalIntegrable
#print axioms OptionPricingMSARJ.exactKernel_head_integral
#print axioms OptionPricingMSARJ.kernelLift_head_integral_exact
#print axioms OptionPricingMSARJ.kernelLift_head_integral_le
#print axioms OptionPricingMSARJ.kernel_lift_l1_three_way_split
#print axioms OptionPricingMSARJ.kernel_lift_l1_three_way_closed_head

-- 3. Theorem 1.2: Standardized Y-Basis Riccati ODE, Martingale Conservation, Nested Limits, & A-Stability (`RiccatiMartingale.lean`, 68 declarations)
#check @OptionPricingMSARJ.kappaDown
#check @OptionPricingMSARJ.psiJumpDown
#check @OptionPricingMSARJ.kappaUp
#check @OptionPricingMSARJ.psiJumpUp
#check @OptionPricingMSARJ.alpha0
#check @OptionPricingMSARJ.alpha0DE
#check @OptionPricingMSARJ.alpha1
#check @OptionPricingMSARJ.alpha2
#check @OptionPricingMSARJ.riccatiF
#check @OptionPricingMSARJ.riccatiFDE
#check @OptionPricingMSARJ.weightedSum
#check @OptionPricingMSARJ.riccatiRHS_rough
#check @OptionPricingMSARJ.riccatiRHS_fast
#check @OptionPricingMSARJ.riccatiRHS_phi
#check @OptionPricingMSARJ.riccatiRHS_rough_DE
#check @OptionPricingMSARJ.riccatiRHS_fast_DE
#check @OptionPricingMSARJ.riccatiRHS_phi_DE
#check @OptionPricingMSARJ.cirFastD
#check @OptionPricingMSARJ.cirFastD_zero_tau
#check @OptionPricingMSARJ.cirFastD_hasDerivAt
#check @OptionPricingMSARJ.itoDriftResidual
#check @OptionPricingMSARJ.y_basis_ito_drift_zero
#check @OptionPricingMSARJ.itoDriftResidualDE
#check @OptionPricingMSARJ.y_basis_ito_drift_zero_DE
#check @OptionPricingMSARJ.one_add_ofReal_ne_zero_of_pos
#check @OptionPricingMSARJ.one_sub_ofReal_ne_zero_of_lt_one
#check @OptionPricingMSARJ.psiJumpDown_zero
#check @OptionPricingMSARJ.psiJumpDown_neg_I
#check @OptionPricingMSARJ.psiJumpUp_zero
#check @OptionPricingMSARJ.psiJumpUp_neg_I
#check @OptionPricingMSARJ.alpha0_zero
#check @OptionPricingMSARJ.alpha0_neg_I
#check @OptionPricingMSARJ.alpha0DE_zero
#check @OptionPricingMSARJ.alpha0DE_neg_I
#check @OptionPricingMSARJ.riccati_martingale_fixed_point
#check @OptionPricingMSARJ.riccati_martingale_fixed_point_DE
#check @OptionPricingMSARJ.riccati_normalization_zero
#check @OptionPricingMSARJ.cirFastD_neg_I
#check @OptionPricingMSARJ.ietW2
#check @OptionPricingMSARJ.ietW1
#check @OptionPricingMSARJ.ietGamma
#check @OptionPricingMSARJ.ietW2_pos
#check @OptionPricingMSARJ.ietW1_pos
#check @OptionPricingMSARJ.ietGamma_pos
#check @OptionPricingMSARJ.ietGamma_le_half_sum
#check @OptionPricingMSARJ.iet_step_guard_strip_and_martingale_denom
#check @OptionPricingMSARJ.volterraInputG0
#check @OptionPricingMSARJ.volterraInputG0_admissible_of_factor_guards
#check @OptionPricingMSARJ.IETState
#check @OptionPricingMSARJ.ietZeroState
#check @OptionPricingMSARJ.ietInitState
#check @OptionPricingMSARJ.ietStep
#check @OptionPricingMSARJ.ietRun
#check @OptionPricingMSARJ.ietStep_satisfies_quadratic
#check @OptionPricingMSARJ.iet_step_martingale_denom_ne_zero
#check @OptionPricingMSARJ.iet_step_preserves_martingale
#check @OptionPricingMSARJ.iet_run_preserves_martingale
#check @OptionPricingMSARJ.hestonRiccatiRHS
#check @OptionPricingMSARJ.batesVPRiccatiRHS
#check @OptionPricingMSARJ.heston_riccati_exact_limit
#check @OptionPricingMSARJ.heston_riccati_exact_limit_via_rate
#check @OptionPricingMSARJ.bsm_riccati_phi_rhs_exact
#check @OptionPricingMSARJ.bsm_exact_char_exponent
#check @OptionPricingMSARJ.bates_vp_riccati_exact_limit
#check @OptionPricingMSARJ.ietAmplification
#check @OptionPricingMSARJ.iet_pure_decay_in_unit_interval
#check @OptionPricingMSARJ.iet_unconditional_A_stability
#check @OptionPricingMSARJ.iet_trapezoidal_A_stability

#print axioms OptionPricingMSARJ.kappaDown
#print axioms OptionPricingMSARJ.psiJumpDown
#print axioms OptionPricingMSARJ.kappaUp
#print axioms OptionPricingMSARJ.psiJumpUp
#print axioms OptionPricingMSARJ.alpha0
#print axioms OptionPricingMSARJ.alpha0DE
#print axioms OptionPricingMSARJ.alpha1
#print axioms OptionPricingMSARJ.alpha2
#print axioms OptionPricingMSARJ.riccatiF
#print axioms OptionPricingMSARJ.riccatiFDE
#print axioms OptionPricingMSARJ.weightedSum
#print axioms OptionPricingMSARJ.riccatiRHS_rough
#print axioms OptionPricingMSARJ.riccatiRHS_fast
#print axioms OptionPricingMSARJ.riccatiRHS_phi
#print axioms OptionPricingMSARJ.riccatiRHS_rough_DE
#print axioms OptionPricingMSARJ.riccatiRHS_fast_DE
#print axioms OptionPricingMSARJ.riccatiRHS_phi_DE
#print axioms OptionPricingMSARJ.cirFastD
#print axioms OptionPricingMSARJ.cirFastD_zero_tau
#print axioms OptionPricingMSARJ.cirFastD_hasDerivAt
#print axioms OptionPricingMSARJ.itoDriftResidual
#print axioms OptionPricingMSARJ.y_basis_ito_drift_zero
#print axioms OptionPricingMSARJ.itoDriftResidualDE
#print axioms OptionPricingMSARJ.y_basis_ito_drift_zero_DE
#print axioms OptionPricingMSARJ.one_add_ofReal_ne_zero_of_pos
#print axioms OptionPricingMSARJ.one_sub_ofReal_ne_zero_of_lt_one
#print axioms OptionPricingMSARJ.psiJumpDown_zero
#print axioms OptionPricingMSARJ.psiJumpDown_neg_I
#print axioms OptionPricingMSARJ.psiJumpUp_zero
#print axioms OptionPricingMSARJ.psiJumpUp_neg_I
#print axioms OptionPricingMSARJ.alpha0_zero
#print axioms OptionPricingMSARJ.alpha0_neg_I
#print axioms OptionPricingMSARJ.alpha0DE_zero
#print axioms OptionPricingMSARJ.alpha0DE_neg_I
#print axioms OptionPricingMSARJ.riccati_martingale_fixed_point
#print axioms OptionPricingMSARJ.riccati_martingale_fixed_point_DE
#print axioms OptionPricingMSARJ.riccati_normalization_zero
#print axioms OptionPricingMSARJ.cirFastD_neg_I
#print axioms OptionPricingMSARJ.ietW2
#print axioms OptionPricingMSARJ.ietW1
#print axioms OptionPricingMSARJ.ietGamma
#print axioms OptionPricingMSARJ.ietW2_pos
#print axioms OptionPricingMSARJ.ietW1_pos
#print axioms OptionPricingMSARJ.ietGamma_pos
#print axioms OptionPricingMSARJ.ietGamma_le_half_sum
#print axioms OptionPricingMSARJ.iet_step_guard_strip_and_martingale_denom
#print axioms OptionPricingMSARJ.volterraInputG0
#print axioms OptionPricingMSARJ.volterraInputG0_admissible_of_factor_guards
#print axioms OptionPricingMSARJ.IETState
#print axioms OptionPricingMSARJ.ietZeroState
#print axioms OptionPricingMSARJ.ietInitState
#print axioms OptionPricingMSARJ.ietStep
#print axioms OptionPricingMSARJ.ietRun
#print axioms OptionPricingMSARJ.ietStep_satisfies_quadratic
#print axioms OptionPricingMSARJ.iet_step_martingale_denom_ne_zero
#print axioms OptionPricingMSARJ.iet_step_preserves_martingale
#print axioms OptionPricingMSARJ.iet_run_preserves_martingale
#print axioms OptionPricingMSARJ.hestonRiccatiRHS
#print axioms OptionPricingMSARJ.batesVPRiccatiRHS
#print axioms OptionPricingMSARJ.heston_riccati_exact_limit
#print axioms OptionPricingMSARJ.heston_riccati_exact_limit_via_rate
#print axioms OptionPricingMSARJ.bsm_riccati_phi_rhs_exact
#print axioms OptionPricingMSARJ.bsm_exact_char_exponent
#print axioms OptionPricingMSARJ.bates_vp_riccati_exact_limit
#print axioms OptionPricingMSARJ.ietAmplification
#print axioms OptionPricingMSARJ.iet_pure_decay_in_unit_interval
#print axioms OptionPricingMSARJ.iet_unconditional_A_stability
#print axioms OptionPricingMSARJ.iet_trapezoidal_A_stability

-- 4. Theorem 1.3: Risk-Neutral Q-GKW MV Delta, Exact Jump Moments, & MV-NTB (`MinVarianceDelta.lean`, 46 declarations)
#check @OptionPricingMSARJ.vegaRoughSum
#check @OptionPricingMSARJ.quadCovFF
#check @OptionPricingMSARJ.quadCovCF
#check @OptionPricingMSARJ.mvDeltaRaw
#check @OptionPricingMSARJ.mvDeltaRawY
#check @OptionPricingMSARJ.mvDeltaRough
#check @OptionPricingMSARJ.mvDeltaFast
#check @OptionPricingMSARJ.varShare
#check @OptionPricingMSARJ.mvDeltaConstIntensity
#check @OptionPricingMSARJ.mv_delta_single_scale_vt_independent
#check @OptionPricingMSARJ.mv_delta_single_scale_Y_vt_independent
#check @OptionPricingMSARJ.mv_delta_single_scale_deriv_V_zero
#check @OptionPricingMSARJ.mv_delta_single_scale_residual_form
#check @OptionPricingMSARJ.mv_delta_single_scale_heston_limit
#check @OptionPricingMSARJ.mv_delta_constant_intensity_deriv_V
#check @OptionPricingMSARJ.varShare_mem_Icc
#check @OptionPricingMSARJ.mv_delta_two_scale_convex_combination
#check @OptionPricingMSARJ.mv_delta_two_scale_homogeneous_deg_zero
#check @OptionPricingMSARJ.mv_delta_two_scale_deriv_scale_zero
#check @OptionPricingMSARJ.mv_delta_two_scale_reduces_to_single_scale
#check @OptionPricingMSARJ.mv_delta_two_scale_naive_bias
#check @OptionPricingMSARJ.mv_delta_two_scale_naive_bias_unit_spot
#check @OptionPricingMSARJ.mv_delta_two_scale_deriv_Vrough
#check @OptionPricingMSARJ.mv_delta_two_scale_deriv_Vrough_ne_zero
#check @OptionPricingMSARJ.expJumpDensity
#check @OptionPricingMSARJ.exp_density_integral_one
#check @OptionPricingMSARJ.exp_jump_laplace_real
#check @OptionPricingMSARJ.exp_jump_char_func
#check @OptionPricingMSARJ.exp_jump_first_moment
#check @OptionPricingMSARJ.exp_jump_second_moment
#check @OptionPricingMSARJ.exp_jump_second_moment_pos
#check @OptionPricingMSARJ.mv_denom_pos_of_exp_jump
#check @OptionPricingMSARJ.exp_up_jump_first_moment
#check @OptionPricingMSARJ.exp_up_jump_second_moment
#check @OptionPricingMSARJ.affineCharFunc
#check @OptionPricingMSARJ.affineCharFunc_hasDerivAt_Y
#check @OptionPricingMSARJ.affineCharFunc_sum_Y_deriv
#check @OptionPricingMSARJ.affineCharFunc_hasDerivAt_Vfast
#check @OptionPricingMSARJ.ntbHalfWidth
#check @OptionPricingMSARJ.ntbClamp
#check @OptionPricingMSARJ.ntbHalfWidth_nonneg
#check @OptionPricingMSARJ.ntbHalfWidth_scale_invariant
#check @OptionPricingMSARJ.ntbClamp_mem_band
#check @OptionPricingMSARJ.ntbClamp_eq_self_iff
#check @OptionPricingMSARJ.cosSumPrice
#check @OptionPricingMSARJ.cosSumPrice_single_solve_accumulators

#print axioms OptionPricingMSARJ.vegaRoughSum
#print axioms OptionPricingMSARJ.quadCovFF
#print axioms OptionPricingMSARJ.quadCovCF
#print axioms OptionPricingMSARJ.mvDeltaRaw
#print axioms OptionPricingMSARJ.mvDeltaRawY
#print axioms OptionPricingMSARJ.mvDeltaRough
#print axioms OptionPricingMSARJ.mvDeltaFast
#print axioms OptionPricingMSARJ.varShare
#print axioms OptionPricingMSARJ.mvDeltaConstIntensity
#print axioms OptionPricingMSARJ.mv_delta_single_scale_vt_independent
#print axioms OptionPricingMSARJ.mv_delta_single_scale_Y_vt_independent
#print axioms OptionPricingMSARJ.mv_delta_single_scale_deriv_V_zero
#print axioms OptionPricingMSARJ.mv_delta_single_scale_residual_form
#print axioms OptionPricingMSARJ.mv_delta_single_scale_heston_limit
#print axioms OptionPricingMSARJ.mv_delta_constant_intensity_deriv_V
#print axioms OptionPricingMSARJ.varShare_mem_Icc
#print axioms OptionPricingMSARJ.mv_delta_two_scale_convex_combination
#print axioms OptionPricingMSARJ.mv_delta_two_scale_homogeneous_deg_zero
#print axioms OptionPricingMSARJ.mv_delta_two_scale_deriv_scale_zero
#print axioms OptionPricingMSARJ.mv_delta_two_scale_reduces_to_single_scale
#print axioms OptionPricingMSARJ.mv_delta_two_scale_naive_bias
#print axioms OptionPricingMSARJ.mv_delta_two_scale_naive_bias_unit_spot
#print axioms OptionPricingMSARJ.mv_delta_two_scale_deriv_Vrough
#print axioms OptionPricingMSARJ.mv_delta_two_scale_deriv_Vrough_ne_zero
#print axioms OptionPricingMSARJ.expJumpDensity
#print axioms OptionPricingMSARJ.exp_density_integral_one
#print axioms OptionPricingMSARJ.exp_jump_laplace_real
#print axioms OptionPricingMSARJ.exp_jump_char_func
#print axioms OptionPricingMSARJ.exp_jump_first_moment
#print axioms OptionPricingMSARJ.exp_jump_second_moment
#print axioms OptionPricingMSARJ.exp_jump_second_moment_pos
#print axioms OptionPricingMSARJ.mv_denom_pos_of_exp_jump
#print axioms OptionPricingMSARJ.exp_up_jump_first_moment
#print axioms OptionPricingMSARJ.exp_up_jump_second_moment
#print axioms OptionPricingMSARJ.affineCharFunc
#print axioms OptionPricingMSARJ.affineCharFunc_hasDerivAt_Y
#print axioms OptionPricingMSARJ.affineCharFunc_sum_Y_deriv
#print axioms OptionPricingMSARJ.affineCharFunc_hasDerivAt_Vfast
#print axioms OptionPricingMSARJ.ntbHalfWidth
#print axioms OptionPricingMSARJ.ntbClamp
#print axioms OptionPricingMSARJ.ntbHalfWidth_nonneg
#print axioms OptionPricingMSARJ.ntbHalfWidth_scale_invariant
#print axioms OptionPricingMSARJ.ntbClamp_mem_band
#print axioms OptionPricingMSARJ.ntbClamp_eq_self_iff
#print axioms OptionPricingMSARJ.cosSumPrice
#print axioms OptionPricingMSARJ.cosSumPrice_single_solve_accumulators

-- 5. Exact 6-Law Martingale Static No-Arbitrage & Gatheral–Jacquier SSVI (`StaticNoArbitrage.lean`, 43 declarations)
#check @OptionPricingMSARJ.callPayoff
#check @OptionPricingMSARJ.putPayoff
#check @OptionPricingMSARJ.payoff_put_call_parity
#check @OptionPricingMSARJ.callPayoff_nonneg
#check @OptionPricingMSARJ.sub_le_callPayoff
#check @OptionPricingMSARJ.callPayoff_le_self
#check @OptionPricingMSARJ.callPayoff_antitone
#check @OptionPricingMSARJ.callPayoff_spread_bounds
#check @OptionPricingMSARJ.callPayoff_butterfly_convex
#check @OptionPricingMSARJ.callPrice
#check @OptionPricingMSARJ.putPrice
#check @OptionPricingMSARJ.discCallPrice
#check @OptionPricingMSARJ.discPutPrice
#check @OptionPricingMSARJ.integrable_callPayoff
#check @OptionPricingMSARJ.integrable_putPayoff
#check @OptionPricingMSARJ.martingale_put_call_parity
#check @OptionPricingMSARJ.martingale_disc_put_call_parity
#check @OptionPricingMSARJ.martingale_call_bounds
#check @OptionPricingMSARJ.martingale_strike_monotonicity
#check @OptionPricingMSARJ.martingale_call_spread_slope
#check @OptionPricingMSARJ.martingale_butterfly_convexity
#check @OptionPricingMSARJ.martingale_butterfly_slope_mono
#check @OptionPricingMSARJ.martingale_calendar_monotonicity
#check @OptionPricingMSARJ.martingale_normalized_calendar_monotonicity
#check @OptionPricingMSARJ.finite_martingale_calendar_monotonicity
#check @OptionPricingMSARJ.martingale_all_six_static_no_arbitrage_laws
#check @OptionPricingMSARJ.ssviRad
#check @OptionPricingMSARJ.ssviTotalVar
#check @OptionPricingMSARJ.ssviTotalVarDeriv
#check @OptionPricingMSARJ.ssviTotalVarSecondDeriv
#check @OptionPricingMSARJ.ssviTotalVarThetaDeriv
#check @OptionPricingMSARJ.ssviDurrlemanG
#check @OptionPricingMSARJ.ssviRad_sq
#check @OptionPricingMSARJ.ssviRad_pos
#check @OptionPricingMSARJ.ssviTotalVar_at_zero
#check @OptionPricingMSARJ.ssviTotalVar_pos
#check @OptionPricingMSARJ.ssviTotalVar_hasDerivAt
#check @OptionPricingMSARJ.ssviTotalVarDeriv_hasDerivAt
#check @OptionPricingMSARJ.ssviTotalVarSecondDeriv_pos
#check @OptionPricingMSARJ.ssvi_thm41_calendar_deriv_nonneg
#check @OptionPricingMSARJ.ssvi_thm41_calendar_hasDerivAt_nonneg
#check @OptionPricingMSARJ.ssvi_wing_slope_bound
#check @OptionPricingMSARJ.ssvi_thm42_durrleman_pos

#print axioms OptionPricingMSARJ.callPayoff
#print axioms OptionPricingMSARJ.putPayoff
#print axioms OptionPricingMSARJ.payoff_put_call_parity
#print axioms OptionPricingMSARJ.callPayoff_nonneg
#print axioms OptionPricingMSARJ.sub_le_callPayoff
#print axioms OptionPricingMSARJ.callPayoff_le_self
#print axioms OptionPricingMSARJ.callPayoff_antitone
#print axioms OptionPricingMSARJ.callPayoff_spread_bounds
#print axioms OptionPricingMSARJ.callPayoff_butterfly_convex
#print axioms OptionPricingMSARJ.callPrice
#print axioms OptionPricingMSARJ.putPrice
#print axioms OptionPricingMSARJ.discCallPrice
#print axioms OptionPricingMSARJ.discPutPrice
#print axioms OptionPricingMSARJ.integrable_callPayoff
#print axioms OptionPricingMSARJ.integrable_putPayoff
#print axioms OptionPricingMSARJ.martingale_put_call_parity
#print axioms OptionPricingMSARJ.martingale_disc_put_call_parity
#print axioms OptionPricingMSARJ.martingale_call_bounds
#print axioms OptionPricingMSARJ.martingale_strike_monotonicity
#print axioms OptionPricingMSARJ.martingale_call_spread_slope
#print axioms OptionPricingMSARJ.martingale_butterfly_convexity
#print axioms OptionPricingMSARJ.martingale_butterfly_slope_mono
#print axioms OptionPricingMSARJ.martingale_calendar_monotonicity
#print axioms OptionPricingMSARJ.martingale_normalized_calendar_monotonicity
#print axioms OptionPricingMSARJ.finite_martingale_calendar_monotonicity
#print axioms OptionPricingMSARJ.martingale_all_six_static_no_arbitrage_laws
#print axioms OptionPricingMSARJ.ssviRad
#print axioms OptionPricingMSARJ.ssviTotalVar
#print axioms OptionPricingMSARJ.ssviTotalVarDeriv
#print axioms OptionPricingMSARJ.ssviTotalVarSecondDeriv
#print axioms OptionPricingMSARJ.ssviTotalVarThetaDeriv
#print axioms OptionPricingMSARJ.ssviDurrlemanG
#print axioms OptionPricingMSARJ.ssviRad_sq
#print axioms OptionPricingMSARJ.ssviRad_pos
#print axioms OptionPricingMSARJ.ssviTotalVar_at_zero
#print axioms OptionPricingMSARJ.ssviTotalVar_pos
#print axioms OptionPricingMSARJ.ssviTotalVar_hasDerivAt
#print axioms OptionPricingMSARJ.ssviTotalVarDeriv_hasDerivAt
#print axioms OptionPricingMSARJ.ssviTotalVarSecondDeriv_pos
#print axioms OptionPricingMSARJ.ssvi_thm41_calendar_deriv_nonneg
#print axioms OptionPricingMSARJ.ssvi_thm41_calendar_hasDerivAt_nonneg
#print axioms OptionPricingMSARJ.ssvi_wing_slope_bound
#print axioms OptionPricingMSARJ.ssvi_thm42_durrleman_pos
