/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptionPricingMSARJ

import Mathlib.Tactic

/-!
# Sanity Tests and Kernel-Bound Hypothesis-Satisfiability Witnesses (`OptionPricingMSARJ.Sanity`)

Covers 100% of the Trusted Definition Surface of `Challenge.lean` with concrete affirmative
and negative tests (64/64 definitions and structures) plus exact kernel-bound
hypothesis-satisfiability witnesses (`∃ ..., True`) for all 67 compared theorems in `Challenge.lean`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace OptionPricingMSARJ.Sanity

open Filter Topology Finset MeasureTheory

/-! ## Part 1: Affirmative and Negative Definition Tests (64/64 Definitions & Structures) -/

/-! ### Section 1.1: `Basic` (3 definitions) -/

theorem phi1_aff : phi1 0 = 1 := phi1_zero

theorem phi1_neg : phi1 0 ≠ 0 := by
  rw [phi1_zero]
  norm_num

theorem phi2_aff : phi2 0 = 1 / 2 := phi2_zero

theorem phi2_neg : phi2 0 ≠ 1 := by
  rw [phi2_zero]
  norm_num

theorem principalSqrtPosRe_aff : principalSqrtPosRe 0 = 0 := principalSqrtPosRe_zero

theorem principalSqrtPosRe_neg : principalSqrtPosRe 1 ≠ 0 := by
  intro h
  have hsq := principalSqrtPosRe_sq (1 : ℂ)
  rw [h] at hsq
  norm_num at hsq

/-! ### Section 1.2: `KernelLift` (5 definitions) -/

theorem betaOfH_aff : betaOfH (1 / 4) = 1 / 4 := by
  unfold betaOfH
  norm_num

theorem betaOfH_neg : betaOfH (1 / 4) ≠ 0 := by
  unfold betaOfH
  norm_num

theorem liftWeight_aff : 0 < liftWeight 0 1 (1 / 4) 0 :=
  liftWeight_pos 0 (by norm_num) (by norm_num) (by norm_num) 0

theorem liftWeight_neg : liftWeight 0 1 (1 / 4) 0 ≠ 0 :=
  (liftWeight_pos 0 (by norm_num) (by norm_num) (by norm_num) 0).ne'

theorem liftRate_aff : liftRate 0 1 (1 / 4) 1 = Real.exp 1 := by
  simp [liftRate]

theorem liftRate_neg : liftRate 0 1 (1 / 4) 0 ≠ 0 :=
  (liftRate_pos 0 (by norm_num) (by norm_num) 0).ne'

theorem kernelLift_aff : 0 < kernelLift 2 0 1 (1 / 4) 0 :=
  kernelLift_pos (by omega) 0 (by norm_num) (by norm_num) (by norm_num) 0

theorem kernelLift_neg : kernelLift 2 0 1 (1 / 4) 0 ≠ 0 :=
  (kernelLift_pos (by omega) 0 (by norm_num) (by norm_num) (by norm_num) 0).ne'

theorem exactKernel_aff : exactKernel (1 / 2) 1 = 1 := by
  unfold exactKernel
  rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Real.rpow_zero, Real.Gamma_one, div_one]

theorem exactKernel_neg : exactKernel (1 / 2) 1 ≠ 0 := by
  rw [exactKernel_aff]
  norm_num

/-! ### Section 1.3: `RiccatiMartingale` (31 definitions & structures) -/

theorem kappaDown_aff : kappaDown 1 = -(1 / 2 : ℂ) := by
  unfold kappaDown
  norm_num

theorem kappaDown_neg : kappaDown 1 ≠ 0 := by
  unfold kappaDown
  norm_num

theorem psiJumpDown_aff : psiJumpDown 1 0 = 0 := psiJumpDown_zero 1

theorem psiJumpDown_neg : psiJumpDown (1 / 2) Complex.I ≠ 0 := by
  unfold psiJumpDown kappaDown
  rw [Complex.I_mul_I]
  norm_num

theorem kappaUp_aff : kappaUp (1 / 2) = 1 := by
  unfold kappaUp
  norm_num

theorem kappaUp_neg : kappaUp (1 / 2) ≠ 0 := by
  unfold kappaUp
  norm_num

theorem psiJumpUp_aff : psiJumpUp (1 / 2) 0 = 0 := psiJumpUp_zero (1 / 2)

theorem psiJumpUp_neg : psiJumpUp (1 / 2) Complex.I ≠ 0 := by
  unfold psiJumpUp kappaUp
  rw [Complex.I_mul_I]
  norm_num

theorem alpha0_aff : alpha0 0 0 0 = 0 := alpha0_zero 0 0

theorem alpha0_neg : alpha0 0 0 Complex.I ≠ 0 := by
  unfold alpha0
  rw [Complex.I_sq, Complex.I_mul_I]
  norm_num

theorem alpha0DE_aff : alpha0DE 0 0 0 0 0 = 0 := alpha0DE_zero 0 0 0 0

theorem alpha0DE_neg : alpha0DE 0 0 0 0 Complex.I ≠ 0 := by
  unfold alpha0DE alpha0
  rw [Complex.I_sq, Complex.I_mul_I]
  norm_num

theorem alpha1_aff : alpha1 0 0 1 0 = -1 := by
  unfold alpha1
  simp

theorem alpha1_neg : alpha1 0 0 1 0 ≠ 0 := by
  rw [alpha1_aff]
  norm_num

theorem alpha2_aff : alpha2 2 = 2 := by
  unfold alpha2
  norm_num

theorem alpha2_neg : alpha2 2 ≠ 0 := by
  unfold alpha2
  norm_num

theorem riccatiF_aff : riccatiF 0 0 0 2 0 0 1 = 2 := by
  unfold riccatiF
  rw [alpha0_zero]
  simp only [alpha1, alpha2, mul_zero, zero_mul, sub_zero, zero_add, one_pow, mul_one]
  norm_num

theorem riccatiF_neg : riccatiF 0 0 0 2 0 0 1 ≠ 0 := by
  rw [riccatiF_aff]
  norm_num

theorem riccatiFDE_aff : riccatiFDE 0 0 0 0 0 2 0 0 1 = 2 := by
  unfold riccatiFDE
  rw [alpha0DE_zero]
  simp only [alpha1, alpha2, mul_zero, zero_mul, sub_zero, zero_add, one_pow, mul_one]
  norm_num

theorem riccatiFDE_neg : riccatiFDE 0 0 0 0 0 2 0 0 1 ≠ 0 := by
  rw [riccatiFDE_aff]
  norm_num

theorem weightedSum_aff : weightedSum (fun _ : Fin 1 => (2 : ℂ)) (fun _ => 3) = 6 := by
  unfold weightedSum
  simp only [Fin.sum_univ_one]
  norm_num

theorem weightedSum_neg : weightedSum (fun _ : Fin 1 => (2 : ℂ)) (fun _ => 3) ≠ 0 := by
  rw [weightedSum_aff]
  norm_num

theorem riccatiRHS_rough_aff :
    riccatiRHS_rough (fun _ : Fin 1 => (1 : ℂ)) (fun _ => 2) 0 0 0 0 0 0 (fun _ => 3) 0 = -6 := by
  unfold riccatiRHS_rough riccatiF weightedSum
  rw [alpha0_zero]
  simp only [alpha1, alpha2, Fin.sum_univ_one, mul_zero, zero_mul, sub_zero, add_zero, zero_add,
    zero_pow two_ne_zero]
  norm_num

theorem riccatiRHS_rough_neg :
    riccatiRHS_rough (fun _ : Fin 1 => (1 : ℂ)) (fun _ => 2) 0 0 0 0 0 0 (fun _ => 3) 0 ≠ 0 := by
  rw [riccatiRHS_rough_aff]
  norm_num

theorem riccatiRHS_fast_aff : riccatiRHS_fast 0 0 0 2 1 0 1 = 1 := by
  unfold riccatiRHS_fast
  rw [alpha0_zero]
  simp only [alpha2, mul_zero, zero_mul, zero_sub, zero_add, one_pow, mul_one]
  norm_num

theorem riccatiRHS_fast_neg : riccatiRHS_fast 0 0 0 2 1 0 1 ≠ 0 := by
  rw [riccatiRHS_fast_aff]
  norm_num

theorem riccatiRHS_phi_aff :
    riccatiRHS_phi (fun _ : Fin 1 => (1 : ℂ)) 0 0 0 0 0 2 3 0 (fun _ => 1) = 6 := by
  unfold riccatiRHS_phi weightedSum
  simp only [Fin.sum_univ_one, zero_mul, zero_add, one_mul]
  norm_num

theorem riccatiRHS_phi_neg :
    riccatiRHS_phi (fun _ : Fin 1 => (1 : ℂ)) 0 0 0 0 0 2 3 0 (fun _ => 1) ≠ 0 := by
  rw [riccatiRHS_phi_aff]
  norm_num

theorem riccatiRHS_rough_DE_aff :
    riccatiRHS_rough_DE (fun _ : Fin 1 => (1 : ℂ)) (fun _ => 2) 0 0 0 0 0 0 0 0 (fun _ => 3) 0 =
      -6 := by
  unfold riccatiRHS_rough_DE riccatiFDE weightedSum
  rw [alpha0DE_zero]
  simp only [alpha1, alpha2, Fin.sum_univ_one, mul_zero, zero_mul, sub_zero, add_zero, zero_add,
    zero_pow two_ne_zero]
  norm_num

theorem riccatiRHS_rough_DE_neg :
    riccatiRHS_rough_DE (fun _ : Fin 1 => (1 : ℂ)) (fun _ => 2) 0 0 0 0 0 0 0 0 (fun _ => 3) 0 ≠
      0 := by
  rw [riccatiRHS_rough_DE_aff]
  norm_num

theorem riccatiRHS_fast_DE_aff : riccatiRHS_fast_DE 0 0 0 0 0 2 1 0 1 = 1 := by
  unfold riccatiRHS_fast_DE
  rw [alpha0DE_zero]
  simp only [alpha2, mul_zero, zero_mul, zero_sub, zero_add, one_pow, mul_one]
  norm_num

theorem riccatiRHS_fast_DE_neg : riccatiRHS_fast_DE 0 0 0 0 0 2 1 0 1 ≠ 0 := by
  rw [riccatiRHS_fast_DE_aff]
  norm_num

theorem riccatiRHS_phi_DE_aff :
    riccatiRHS_phi_DE (fun _ : Fin 1 => (1 : ℂ)) 0 0 0 0 0 0 0 2 3 0 (fun _ => 1) = 6 := by
  unfold riccatiRHS_phi_DE weightedSum
  simp only [Fin.sum_univ_one, zero_mul, zero_add, one_mul]
  norm_num

theorem riccatiRHS_phi_DE_neg :
    riccatiRHS_phi_DE (fun _ : Fin 1 => (1 : ℂ)) 0 0 0 0 0 0 0 2 3 0 (fun _ => 1) ≠ 0 := by
  rw [riccatiRHS_phi_DE_aff]
  norm_num

theorem cirFastD_aff : cirFastD 0 0 0 1 1 0 0 = 0 := cirFastD_zero_tau 0 0 0 1 1 0

theorem cirFastD_neg : cirFastD 0 0 0 2 3 Complex.I 1 ≠ 0 := by
  have hα : alpha0 0 0 Complex.I = 1 := by
    unfold alpha0
    rw [Complex.I_sq, Complex.I_mul_I]
    norm_num
  have h1 : principalSqrtPosRe (1 : ℂ) = 1 := by
    simpa using principalSqrtPosRe_sq_of_re_pos (w := (1 : ℂ)) (by simp)
  have hval : cirFastD 0 0 0 2 3 Complex.I 1 =
      (((1 / 2 : ℝ) * ((1 - Real.exp (-1)) / (1 - (1 / 2) * Real.exp (-1))) : ℝ) : ℂ) := by
    unfold cirFastD
    simp only [mul_zero, zero_mul, sub_zero, hα]
    rw [show (3 : ℂ) ^ 2 - 2 * (2 : ℂ) ^ 2 * 1 = 1 by norm_num, h1, neg_mul, one_mul,
        show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp,
        show ((3 : ℂ) - 1) / (2 : ℂ) ^ 2 = (1 / 2 : ℂ) by norm_num,
        show ((3 : ℂ) - 1) / (3 + 1) = (1 / 2 : ℂ) by norm_num]
    push_cast
    rfl
  rw [hval]
  intro h
  have hr := congr_arg Complex.re h
  simp only [Complex.ofReal_re, Complex.zero_re] at hr
  have he1 : Real.exp (-1) < 1 := exp_neg_lt_one zero_lt_one
  have he0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hpos : 0 < (1 / 2 : ℝ) * ((1 - Real.exp (-1)) / (1 - (1 / 2) * Real.exp (-1))) :=
    mul_pos (by norm_num) (div_pos (by linarith) (by linarith))
  linarith

theorem itoDriftResidual_aff :
    itoDriftResidual (0 : Fin 1 → ℂ) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = 0 := by
  unfold itoDriftResidual weightedSum
  rw [alpha0_zero]
  simp

theorem itoDriftResidual_neg :
    itoDriftResidual (0 : Fin 1 → ℂ) 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 ≠ 0 := by
  have h : itoDriftResidual (0 : Fin 1 → ℂ) 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 = -1 := by
    unfold itoDriftResidual weightedSum
    rw [alpha0_zero]
    simp
  rw [h]
  norm_num

theorem itoDriftResidualDE_aff :
    itoDriftResidualDE (0 : Fin 1 → ℂ) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = 0 := by
  unfold itoDriftResidualDE weightedSum
  rw [alpha0DE_zero]
  simp

theorem itoDriftResidualDE_neg :
    itoDriftResidualDE (0 : Fin 1 → ℂ) 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 ≠ 0 := by
  have h : itoDriftResidualDE (0 : Fin 1 → ℂ) 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 = -1 := by
    unfold itoDriftResidualDE weightedSum
    rw [alpha0DE_zero]
    simp
  rw [h]
  norm_num

theorem ietW2_aff : ietW2 2 0 = 1 := by
  unfold ietW2
  rw [zero_mul, phi2_zero]
  norm_num

theorem ietW2_neg : ietW2 2 0 ≠ 0 := by
  rw [ietW2_aff]
  norm_num

theorem ietW1_aff : ietW1 2 0 = 1 := by
  unfold ietW1
  rw [zero_mul, phi1_zero, phi2_zero]
  norm_num

theorem ietW1_neg : ietW1 2 0 ≠ 0 := by
  rw [ietW1_aff]
  norm_num

theorem ietGamma_aff : ietGamma (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 0) 2 = 1 := by
  unfold ietGamma
  simp only [Fin.sum_univ_one, one_mul, ietW2_aff]

theorem ietGamma_neg : ietGamma (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 0) 2 ≠ 0 := by
  rw [ietGamma_aff]
  norm_num

theorem ietState_aff : ∃ s : IETState 1, s.W = 0 :=
  ⟨ietZeroState 1, rfl⟩

theorem ietState_neg : ¬ (∀ s : IETState 1, s.W = 0) := by
  intro h
  have h1 := h ⟨0, 1, 0, 0⟩
  norm_num at h1

theorem ietZeroState_aff : (ietZeroState 1).W = 0 := rfl

theorem ietZeroState_neg : ietZeroState 1 ≠ ⟨0, 1, 0, 0⟩ := by
  intro h
  have hW := congr_arg IETState.W h
  simp [ietZeroState] at hW

theorem ietInitState_aff : (ietInitState 1 0 0 0).A = 0 := by
  simp [ietInitState, alpha0_zero]

theorem ietInitState_neg : (ietInitState 1 0 0 Complex.I).A ≠ 0 := by
  simp only [ietInitState, alpha0]
  rw [Complex.I_sq, Complex.I_mul_I]
  norm_num

theorem ietStep_aff :
    ietStep (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 0) 0 0 0 0 0 0 0 (-Complex.I) 1
      (ietZeroState 1) = ietZeroState 1 :=
  iet_step_preserves_martingale _ _ 0 0 0 0 0 0 (by norm_num) 1

theorem ietStep_neg :
    (ietStep (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 0) 0 0 0 0 0 0 0 Complex.I 2
      (ietZeroState 1)).W ≠ 0 := by
  have hα0 : alpha0 0 0 Complex.I = 1 := by
    unfold alpha0
    rw [Complex.I_sq, Complex.I_mul_I]
    norm_num
  have hα1 : alpha1 0 0 0 Complex.I = 0 := by simp [alpha1]
  have hα2 : alpha2 0 = 0 := by simp [alpha2]
  have h1 : principalSqrtPosRe (1 : ℂ) = 1 := by
    simpa using principalSqrtPosRe_sq_of_re_pos (w := (1 : ℂ)) (by simp)
  simp only [ietStep, ietZeroState, hα0, hα1, hα2, ietGamma_aff, Complex.ofReal_one,
    Pi.zero_apply, mul_zero, zero_mul, sub_zero, zero_add, Finset.sum_const_zero,
    one_mul, one_pow, h1]
  norm_num

theorem ietRun_aff :
    ietRun (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 0) 0 0 0 0 0 0 0 (-Complex.I) (fun _ => 1) 1 =
      ietZeroState 1 :=
  (iet_run_preserves_martingale _ _ 0 0 0 0 0 0 (by norm_num) (fun _ => 1) 1).1

theorem ietRun_neg :
    (ietRun (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 0) 0 0 0 0 0 0 0 Complex.I (fun _ => 2) 0).A ≠
      0 := by
  simp only [ietRun, ietInitState, alpha0]
  rw [Complex.I_sq, Complex.I_mul_I]
  norm_num

theorem hestonRiccatiRHS_aff : hestonRiccatiRHS 0 2 1 0 1 = 1 := by
  unfold hestonRiccatiRHS
  simp only [mul_zero, zero_mul, zero_pow two_ne_zero, add_zero, zero_sub, zero_add, one_pow,
    mul_one]
  norm_num

theorem hestonRiccatiRHS_neg : hestonRiccatiRHS 0 2 1 0 1 ≠ 0 := by
  rw [hestonRiccatiRHS_aff]
  norm_num

theorem batesVPRiccatiRHS_aff : batesVPRiccatiRHS 0 0 0 2 1 0 1 = 1 := by
  unfold batesVPRiccatiRHS
  rw [psiJumpDown_zero]
  simp only [mul_zero, zero_mul, zero_pow two_ne_zero, add_zero, zero_sub, zero_add, one_pow,
    mul_one]
  norm_num

theorem batesVPRiccatiRHS_neg : batesVPRiccatiRHS 0 0 0 2 1 0 1 ≠ 0 := by
  rw [batesVPRiccatiRHS_aff]
  norm_num

theorem ietAmplification_aff : ietAmplification 0 0 = 1 := by
  unfold ietAmplification
  simp

theorem ietAmplification_neg : ietAmplification 0 0 ≠ 0 := by
  rw [ietAmplification_aff]
  norm_num

theorem volterraInputG0_aff :
    volterraInputG0 (1 / 4 : ℝ) 1 (1 / 4) (fun _ : Fin 1 => 1) (fun _ => 1) (fun _ => 0) 0 =
      1 / 4 := by
  simp [volterraInputG0]

theorem volterraInputG0_neg :
    volterraInputG0 (1 / 4 : ℝ) 1 (1 / 4) (fun _ : Fin 1 => 1) (fun _ => 1) (fun _ => 0) 0 ≠ 0 := by
  rw [volterraInputG0_aff]
  norm_num

/-! ### Section 1.4: `MinVarianceDelta` (13 definitions) -/

theorem vegaRoughSum_aff : vegaRoughSum (fun _ : Fin 2 => (3 : ℝ)) = 6 := by
  unfold vegaRoughSum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem vegaRoughSum_neg : vegaRoughSum (fun _ : Fin 2 => (3 : ℝ)) ≠ 0 := by
  rw [vegaRoughSum_aff]
  norm_num

theorem quadCovFF_aff : quadCovFF 2 1 1 0 0 = 8 := by
  unfold quadCovFF
  norm_num

theorem quadCovFF_neg : quadCovFF 2 1 1 0 0 ≠ 0 := by
  rw [quadCovFF_aff]
  norm_num

theorem quadCovCF_aff : quadCovCF 2 1 1 3 0 0 0 0 0 0 = 24 := by
  unfold quadCovCF
  norm_num

theorem quadCovCF_neg : quadCovCF 2 1 1 3 0 0 0 0 0 0 ≠ 0 := by
  rw [quadCovCF_aff]
  norm_num

theorem mvDeltaRaw_aff : mvDeltaRaw 2 1 1 3 0 0 0 0 0 0 0 = 3 := by
  unfold mvDeltaRaw quadCovCF quadCovFF
  norm_num

theorem mvDeltaRaw_neg : mvDeltaRaw 2 1 1 3 0 0 0 0 0 0 0 ≠ 0 := by
  rw [mvDeltaRaw_aff]
  norm_num

theorem mvDeltaRawY_aff :
    mvDeltaRawY 2 1 0 3 (fun _ : Fin 1 => (0 : ℝ)) 0 0 0 0 0 0 = 3 := by
  unfold mvDeltaRawY mvDeltaRaw quadCovCF quadCovFF vegaRoughSum
  simp only [Fin.sum_univ_one]
  norm_num

theorem mvDeltaRawY_neg :
    mvDeltaRawY 2 1 0 3 (fun _ : Fin 1 => (0 : ℝ)) 0 0 0 0 0 0 ≠ 0 := by
  rw [mvDeltaRawY_aff]
  norm_num

theorem mvDeltaRough_aff : mvDeltaRough 1 2 0 0 0 0 0 0 = 2 := by
  unfold mvDeltaRough
  norm_num

theorem mvDeltaRough_neg : mvDeltaRough 1 2 0 0 0 0 0 0 ≠ 0 := by
  rw [mvDeltaRough_aff]
  norm_num

theorem mvDeltaFast_aff : mvDeltaFast 1 2 0 0 0 0 0 0 = 2 := by
  unfold mvDeltaFast
  norm_num

theorem mvDeltaFast_neg : mvDeltaFast 1 2 0 0 0 0 0 0 ≠ 0 := by
  rw [mvDeltaFast_aff]
  norm_num

theorem varShare_aff : varShare 1 3 = 1 / 4 := by
  unfold varShare
  norm_num

theorem varShare_neg : varShare 1 3 ≠ 0 := by
  rw [varShare_aff]
  norm_num

theorem mvDeltaConstIntensity_aff : mvDeltaConstIntensity 1 1 2 0 0 0 0 0 0 = 2 := by
  unfold mvDeltaConstIntensity
  norm_num

theorem mvDeltaConstIntensity_neg : mvDeltaConstIntensity 1 1 2 0 0 0 0 0 0 ≠ 0 := by
  rw [mvDeltaConstIntensity_aff]
  norm_num

theorem expJumpDensity_aff : expJumpDensity 2 0 = 1 / 2 := by
  unfold expJumpDensity
  simp

theorem expJumpDensity_neg : expJumpDensity 2 0 ≠ 0 := by
  rw [expJumpDensity_aff]
  norm_num

theorem affineCharFunc_aff :
    affineCharFunc (0 : ℂ) 0 (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 0) 0 = 1 := by
  unfold affineCharFunc
  simp

theorem affineCharFunc_neg :
    affineCharFunc (0 : ℂ) 0 (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 0) 0 ≠ 0 := by
  rw [affineCharFunc_aff]
  norm_num

theorem ntbHalfWidth_aff : ntbHalfWidth 2 1 1 1 = 2 := by
  unfold ntbHalfWidth
  rw [show (1 : ℝ) * (1 * 1) ^ 2 = 1 by norm_num, Real.one_rpow, mul_one]

theorem ntbHalfWidth_neg : ntbHalfWidth 2 1 1 1 ≠ 0 := by
  rw [ntbHalfWidth_aff]
  norm_num

theorem ntbClamp_aff : ntbClamp 5 3 1 = 4 := by
  unfold ntbClamp
  norm_num

theorem ntbClamp_neg : ntbClamp 5 3 1 ≠ 5 := by
  rw [ntbClamp_aff]
  norm_num

/-! ### Section 1.5: `StaticNoArbitrage` (10 definitions) -/

theorem callPayoff_aff : callPayoff 6 10 = 4 := by
  unfold callPayoff
  norm_num

theorem callPayoff_neg : callPayoff 6 10 ≠ 0 := by
  rw [callPayoff_aff]
  norm_num

theorem putPayoff_aff : putPayoff 10 6 = 4 := by
  unfold putPayoff
  norm_num

theorem putPayoff_neg : putPayoff 10 6 ≠ 0 := by
  rw [putPayoff_aff]
  norm_num

theorem callPrice_aff :
    callPrice (Measure.dirac true) (fun _ : Bool => (10 : ℝ)) 6 = 4 := by
  unfold callPrice callPayoff
  rw [integral_dirac]
  norm_num

theorem callPrice_neg :
    callPrice (Measure.dirac true) (fun _ : Bool => (10 : ℝ)) 6 ≠ 0 := by
  rw [callPrice_aff]
  norm_num

theorem putPrice_aff :
    putPrice (Measure.dirac true) (fun _ : Bool => (6 : ℝ)) 10 = 4 := by
  unfold putPrice putPayoff
  rw [integral_dirac]
  norm_num

theorem putPrice_neg :
    putPrice (Measure.dirac true) (fun _ : Bool => (6 : ℝ)) 10 ≠ 0 := by
  rw [putPrice_aff]
  norm_num

theorem ssviRad_aff : ssviRad 0 1 0 = 1 := by
  unfold ssviRad
  rw [show ((1 : ℝ) * 0 + 0) ^ 2 + (1 - 0 ^ 2) = 1 by norm_num, Real.sqrt_one]

theorem ssviRad_neg : ssviRad 0 1 0 ≠ 0 := by
  rw [ssviRad_aff]
  norm_num

theorem ssviTotalVar_aff : ssviTotalVar 0 2 1 0 = 2 := ssviTotalVar_at_zero 2 1 0

theorem ssviTotalVar_neg : ssviTotalVar 0 2 1 0 ≠ 0 := by
  rw [ssviTotalVar_aff]
  norm_num

theorem ssviTotalVarDeriv_aff : ssviTotalVarDeriv 0 2 1 0 = 0 := by
  unfold ssviTotalVarDeriv
  rw [ssviRad_aff]
  norm_num

theorem ssviTotalVarDeriv_neg : ssviTotalVarDeriv 0 2 1 (1 / 2) ≠ 0 := by
  unfold ssviTotalVarDeriv ssviRad
  rw [show ((1 : ℝ) * 0 + 1 / 2) ^ 2 + (1 - (1 / 2) ^ 2) = 1 by norm_num, Real.sqrt_one]
  norm_num

theorem ssviTotalVarSecondDeriv_aff : ssviTotalVarSecondDeriv 0 2 1 0 = 1 := by
  unfold ssviTotalVarSecondDeriv
  rw [ssviRad_aff]
  norm_num

theorem ssviTotalVarSecondDeriv_neg : ssviTotalVarSecondDeriv 0 2 1 0 ≠ 0 := by
  rw [ssviTotalVarSecondDeriv_aff]
  norm_num

theorem ssviTotalVarThetaDeriv_aff : ssviTotalVarThetaDeriv 0 1 1 0 0 = 1 := by
  unfold ssviTotalVarThetaDeriv
  rw [ssviRad_aff]
  norm_num

theorem ssviTotalVarThetaDeriv_neg : ssviTotalVarThetaDeriv 0 1 1 0 0 ≠ 0 := by
  rw [ssviTotalVarThetaDeriv_aff]
  norm_num

theorem ssviDurrlemanG_aff : 0 < ssviDurrlemanG 0 1 1 0 :=
  ssvi_thm42_durrleman_pos 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem ssviDurrlemanG_neg : ssviDurrlemanG 0 1 1 0 ≠ 0 :=
  ssviDurrlemanG_aff.ne'

/-! ### Section 1.6: `COSDifferentiation` (1 definition) -/

theorem cosSumPrice_aff :
    cosSumPrice (N := 1) (K := 1) (fun _ => 2) (fun _ => 1) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ _ => 0) (fun _ => 0) 0 = 2 := by
  unfold cosSumPrice affineCharFunc
  simp

theorem cosSumPrice_neg :
    cosSumPrice (N := 1) (K := 1) (fun _ => 2) (fun _ => 1) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ _ => 0) (fun _ => 0) 0 ≠ 0 := by
  rw [cosSumPrice_aff]
  norm_num

/-! ## Part 2: Exact Kernel-Bound Hypothesis-Satisfiability Witnesses (67/67 Compared Theorems) -/

/-! ### Group 1: `KernelLift` (15 witnesses) -/

theorem liftWeight_pos_nonvacuous :
    ∃ (_s0 h H : ℝ) (_ : 0 < h) (_ : 0 < H) (_ : H < 1 / 2) (_j : ℕ), True :=
  ⟨0, 1, 1 / 4, by norm_num, by norm_num, by norm_num, 0, trivial⟩

theorem liftRate_pos_nonvacuous :
    ∃ (_s0 h H : ℝ) (_ : 0 < h) (_ : H < 1 / 2) (_j : ℕ), True :=
  ⟨0, 1, 1 / 4, by norm_num, by norm_num, 0, trivial⟩

theorem liftRate_strictMono_nonvacuous :
    ∃ (_s0 h H : ℝ) (_ : 0 < h) (_ : H < 1 / 2), True :=
  ⟨0, 1, 1 / 4, by norm_num, by norm_num, trivial⟩

theorem kernelLift_pos_nonvacuous :
    ∃ (K : ℕ) (_ : 1 ≤ K) (_s0 h H : ℝ) (_ : 0 < h) (_ : 0 < H) (_ : H < 1 / 2) (_t : ℝ),
      True :=
  ⟨2, by omega, 0, 1, 1 / 4, by norm_num, by norm_num, by norm_num, 1, trivial⟩

theorem liftWeight_zero_hasSum_nonvacuous :
    ∃ (_s0 h H : ℝ) (_ : 0 < h) (_ : H < 1 / 2), True :=
  ⟨0, 1, 1 / 4, by norm_num, by norm_num, trivial⟩

theorem liftWeight_mul_rate_zero_hasSum_nonvacuous :
    ∃ (_s0 h H : ℝ) (_ : 0 < h) (_ : H < 1 / 2), True :=
  ⟨0, 1, 1 / 4, by norm_num, by norm_num, trivial⟩

theorem kernel_lift_completely_monotone_eq_nonvacuous :
    ∃ (_K : ℕ) (_s0 _h _H : ℝ) (_m : ℕ) (_t : ℝ), True :=
  ⟨2, 0, 1, 1 / 4, 1, 1, trivial⟩

theorem kernel_lift_completely_monotone_nonvacuous :
    ∃ (K : ℕ) (_ : 1 ≤ K) (_s0 h H : ℝ) (_ : 0 < h) (_ : 0 < H) (_ : H < 1 / 2)
      (_m : ℕ) (_t : ℝ), True :=
  ⟨2, by omega, 0, 1, 1 / 4, by norm_num, by norm_num, by norm_num, 1, 1, trivial⟩

theorem liftWeight_zero_tendsto_one_nonvacuous :
    ∃ (_s0 : ℝ) (h : ℝ) (_ : 0 < h), True :=
  ⟨0, 1, by norm_num, trivial⟩

theorem liftRate_zero_tendsto_zero_nonvacuous :
    ∃ (_s0 : ℝ) (h : ℝ) (_ : 0 < h), True :=
  ⟨0, 1, by norm_num, trivial⟩

theorem liftWeight_succ_tendsto_zero_nonvacuous :
    ∃ (_s0 _h : ℝ) (_j : ℕ), True :=
  ⟨0, 1, 0, trivial⟩

theorem kernel_lift_limit_half_nonvacuous :
    ∃ (K : ℕ) (_ : 1 ≤ K) (_s0 : ℝ) (h : ℝ) (_ : 0 < h) (_t : ℝ), True :=
  ⟨2, by omega, 0, 1, by norm_num, 1, trivial⟩

theorem kernel_lift_uniform_limit_half_nonvacuous :
    ∃ (K : ℕ) (_ : 1 ≤ K) (_s0 : ℝ) (h _T : ℝ) (_ : 0 < h), True :=
  ⟨2, by omega, 0, 1, 1, by norm_num, trivial⟩

theorem gamma_reflection_pole_cancel_nonvacuous :
    ∃ (β : ℝ) (_ : 0 < β) (_ : β < 1), True :=
  ⟨1 / 2, by norm_num, by norm_num, trivial⟩

theorem kernel_lift_l1_three_way_closed_head_nonvacuous :
    ∃ (_K : ℕ) (_s0 : ℝ) (h H ε t₀ : ℝ) (_ : 0 < h) (_ : 0 < H) (_ : H < 1 / 2)
      (_ : 0 ≤ ε) (_ : ε ≤ t₀) (_ : t₀ ≤ 1), True :=
  ⟨2, 0, 1, 1 / 4, 1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, trivial⟩

/-! ### Group 2: `RiccatiMartingale` (18 witnesses) -/

theorem cirFastD_zero_tau_nonvacuous :
    ∃ (_lamV _μJ _ρ _ν _γFast _u : ℂ), True :=
  ⟨0, 0, 0, 1, 1, 0, trivial⟩

theorem cirFastD_hasDerivAt_nonvacuous :
    ∃ (lamV μJ ρ ν γFast u τ : ℂ) (_ : ν ≠ 0)
      (_ : (γFast - Complex.I * u * ρ * ν) +
        principalSqrtPosRe ((γFast - Complex.I * u * ρ * ν) ^ 2 -
          2 * ν ^ 2 * alpha0 lamV μJ u) ≠ 0)
      (_ : 1 -
        ((γFast - Complex.I * u * ρ * ν) -
          principalSqrtPosRe ((γFast - Complex.I * u * ρ * ν) ^ 2 -
            2 * ν ^ 2 * alpha0 lamV μJ u)) /
        ((γFast - Complex.I * u * ρ * ν) +
          principalSqrtPosRe ((γFast - Complex.I * u * ρ * ν) ^ 2 -
            2 * ν ^ 2 * alpha0 lamV μJ u)) *
        Complex.exp (-(principalSqrtPosRe ((γFast - Complex.I * u * ρ * ν) ^ 2 -
          2 * ν ^ 2 * alpha0 lamV μJ u)) * τ) ≠ 0), True := by
  have h1 : principalSqrtPosRe (1 : ℂ) = 1 := by
    simpa using principalSqrtPosRe_sq_of_re_pos (w := (1 : ℂ)) (by simp)
  refine ⟨0, 0, 0, 1, 1, 0, 0, one_ne_zero, ?_, ?_, trivial⟩
  · simp only [mul_zero, zero_mul, sub_zero, alpha0_zero, one_pow, h1]
    norm_num
  · simp only [mul_zero, zero_mul, sub_zero, alpha0_zero, one_pow, h1, sub_self, zero_div]
    norm_num

theorem y_basis_ito_drift_zero_nonvacuous :
    ∃ (K : ℕ) (c lam _Y ψ dψ : Fin K → ℂ)
      (vBase _Vfast Dfast dDfast dphi lamV μJ ρ ν κ θ γFast u : ℂ)
      (_ : ∀ j : Fin K, dψ j = riccatiRHS_rough c lam lamV μJ ρ ν κ u ψ j)
      (_ : dDfast = riccatiRHS_fast lamV μJ ρ ν γFast u Dfast)
      (_ : dphi = riccatiRHS_phi c vBase lamV μJ ρ ν κ θ u ψ), True :=
  ⟨1, 0, 0, 0, 0, fun j => riccatiRHS_rough 0 0 0 0 0 0 0 0 0 j,
    0, 0, 0, riccatiRHS_fast 0 0 0 0 0 0 0, riccatiRHS_phi (0 : Fin 1 → ℂ) 0 0 0 0 0 0 0 0 0,
    0, 0, 0, 0, 0, 0, 0, 0, fun _ => rfl, rfl, rfl, trivial⟩

theorem y_basis_ito_drift_zero_DE_nonvacuous :
    ∃ (K : ℕ) (c lam _Y ψ dψ : Fin K → ℂ)
      (vBase _Vfast Dfast dDfast dphi lamV μJ lamVUp μJUp ρ ν κ θ γFast u : ℂ)
      (_ : ∀ j : Fin K, dψ j = riccatiRHS_rough_DE c lam lamV μJ lamVUp μJUp ρ ν κ u ψ j)
      (_ : dDfast = riccatiRHS_fast_DE lamV μJ lamVUp μJUp ρ ν γFast u Dfast)
      (_ : dphi = riccatiRHS_phi_DE c vBase lamV μJ lamVUp μJUp ρ ν κ θ u ψ), True :=
  ⟨1, 0, 0, 0, 0, fun j => riccatiRHS_rough_DE 0 0 0 0 0 0 0 0 0 0 0 j,
    0, 0, 0, riccatiRHS_fast_DE 0 0 0 0 0 0 0 0 0,
    riccatiRHS_phi_DE (0 : Fin 1 → ℂ) 0 0 0 0 0 0 0 0 0 0 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fun _ => rfl, rfl, rfl, trivial⟩

theorem riccati_martingale_fixed_point_nonvacuous :
    ∃ (K : ℕ) (_c _lam : Fin K → ℂ) (_vBase _lamV _ρ _ν _κ _θ _γFast μJ : ℂ)
      (_ : 1 + μJ ≠ 0), True :=
  ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, by norm_num, trivial⟩

theorem riccati_martingale_fixed_point_DE_nonvacuous :
    ∃ (K : ℕ) (_c _lam : Fin K → ℂ) (_vBase _lamV _lamVUp _ρ _ν _κ _θ _γFast μJ μJUp : ℂ)
      (_ : 1 + μJ ≠ 0) (_ : 1 - μJUp ≠ 0), True :=
  ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, by norm_num, by norm_num, trivial⟩

theorem riccati_normalization_zero_nonvacuous :
    ∃ (K : ℕ) (_c _lam : Fin K → ℂ) (_vBase _lamV _μJ _ρ _ν _κ _θ _γFast : ℂ), True :=
  ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, trivial⟩

theorem cirFastD_neg_I_nonvacuous :
    ∃ (_lamV ρ ν γFast _τ μJ : ℂ) (_ : 1 + μJ ≠ 0) (_ : 0 < (γFast - ρ * ν).re), True :=
  ⟨0, 0, 0, 1, 0, 0, by norm_num,
    by simp only [mul_zero, sub_zero, Complex.one_re]; norm_num, trivial⟩

theorem ietGamma_pos_nonvacuous :
    ∃ (K : ℕ) (_ : 1 ≤ K) (c lam : Fin K → ℝ) (dt : ℝ)
      (_ : ∀ j, 0 < c j) (_ : ∀ j, 0 ≤ lam j) (_ : 0 < dt), True :=
  ⟨1, by omega, fun _ => 1, fun _ => 0, 1,
    fun _ => by norm_num, fun _ => le_rfl, by norm_num, trivial⟩

theorem ietStep_satisfies_quadratic_nonvacuous :
    ∃ (K : ℕ) (c lam : Fin K → ℝ) (_vBase lamV μJ ρ ν κ _θ u : ℂ) (dt : ℝ) (st : IETState K)
      (_ :
        (1 - (ietGamma c lam dt : ℂ) * alpha1 ρ ν κ u) +
          principalSqrtPosRe
            ((1 - (ietGamma c lam dt : ℂ) * alpha1 ρ ν κ u) ^ 2 -
              4 * ((ietGamma c lam dt : ℂ) * alpha2 ν) *
                (((∑ j : Fin K, (c j : ℂ) * (Real.exp (-(lam j) * dt) : ℂ) * st.ψ j) +
                  (∑ j : Fin K, (c j : ℂ) * (ietW1 dt (lam j) : ℂ)) * st.A) +
                  (ietGamma c lam dt : ℂ) * alpha0 lamV μJ u)) ≠ 0), True := by
  have h1 : principalSqrtPosRe (1 : ℂ) = 1 := by
    simpa using principalSqrtPosRe_sq_of_re_pos (w := (1 : ℂ)) (by simp)
  refine ⟨1, fun _ => 1, fun _ => 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, ietZeroState 1, ?_, trivial⟩
  have hα1 : alpha1 0 0 0 0 = 0 := by simp [alpha1]
  have hα2 : alpha2 0 = 0 := by simp [alpha2]
  rw [hα1, hα2, alpha0_zero]
  simp only [mul_zero, zero_mul, sub_zero, one_pow, h1]
  norm_num

theorem iet_step_martingale_denom_ne_zero_nonvacuous :
    ∃ (K : ℕ) (c lam : Fin K → ℝ) (_lamV ρ ν κ μJ : ℂ) (dt : ℝ)
      (_ : 1 + μJ ≠ 0) (_ : 0 < (1 - (ietGamma c lam dt : ℂ) * (ρ * ν - κ)).re), True :=
  ⟨1, fun _ => 1, fun _ => 0, 0, 0, 0, 0, 0, 1, by norm_num,
    by simp only [mul_zero, sub_zero, Complex.one_re]; norm_num, trivial⟩

theorem iet_run_preserves_martingale_nonvacuous :
    ∃ (K : ℕ) (_c _lam : Fin K → ℝ) (_vBase _lamV _ρ _ν _κ _θ μJ : ℂ)
      (_ : 1 + μJ ≠ 0) (_dt : ℕ → ℝ) (_n : ℕ), True :=
  ⟨1, fun _ => 1, fun _ => 0, 0, 0, 0, 0, 0, 0, 0, by norm_num, fun _ => 1, 2, trivial⟩

theorem iet_unconditional_A_stability_nonvacuous :
    ∃ (z : ℝ) (_ : 0 < z) (ζ : ℂ) (_ : ζ.re ≤ 0), True :=
  ⟨1, by norm_num, -1, by simp only [Complex.neg_re, Complex.one_re]; norm_num, trivial⟩

theorem iet_trapezoidal_A_stability_nonvacuous :
    ∃ (ζ : ℂ) (_ : ζ.re < 0), True :=
  ⟨-1, by simp only [Complex.neg_re, Complex.one_re]; norm_num, trivial⟩

theorem heston_riccati_exact_limit_nonvacuous :
    ∃ (_vBase _μJ _ρ _ν _κ _θ _u _D : ℂ), True :=
  ⟨1, 0, 0, 1, 1, 1, 0, 0, trivial⟩

theorem heston_riccati_exact_limit_via_rate_nonvacuous :
    ∃ (_μJ _ρ _ν _κ _u _D : ℂ), True :=
  ⟨0, 0, 1, 1, 0, 0, trivial⟩

theorem bsm_exact_char_exponent_nonvacuous :
    ∃ (K : ℕ) (_c : Fin K → ℂ) (v0 _μJ _ρ κ θ _u _τ : ℂ) (_ψ : Fin K → ℂ)
      (_ : κ = 0 ∨ θ = v0), True :=
  ⟨1, 0, 1, 0, 0, 0, 1, 0, 1, 0, Or.inl rfl, trivial⟩

theorem bates_vp_riccati_exact_limit_nonvacuous :
    ∃ (_vBase _lamV _μJ _ρ _ν _κ _θ _u _D : ℂ), True :=
  ⟨1, 1, 1, 0, 1, 1, 1, 0, 0, trivial⟩

/-! ### Group 3: `MinVarianceDelta` (24 witnesses) -/

theorem mv_delta_single_scale_vt_independent_nonvacuous :
    ∃ (F V : ℝ) (_ : F ≠ 0) (_ : V ≠ 0)
      (_CF _vegaRough _vegaFast _ρ _ν lamV _EjC Ej2 : ℝ) (_ : 1 + lamV * Ej2 ≠ 0), True :=
  ⟨1, 1, by norm_num, by norm_num, 0, 0, 0, 0, 0, 0, 0, 0, by norm_num, trivial⟩

theorem mv_delta_single_scale_Y_vt_independent_nonvacuous :
    ∃ (K : ℕ) (F V₁ V₂ : ℝ) (_ : F ≠ 0) (_ : V₁ ≠ 0) (_ : V₂ ≠ 0)
      (_CF : ℝ) (_dCY : Fin K → ℝ) (_vegaFast _ρ _ν lamV _EjC Ej2 : ℝ)
      (_ : 1 + lamV * Ej2 ≠ 0), True :=
  ⟨1, 1, 1, 2, by norm_num, by norm_num, by norm_num, 0, fun _ => 0,
    0, 0, 0, 0, 0, 0, by norm_num, trivial⟩

theorem mv_delta_single_scale_deriv_V_zero_nonvacuous :
    ∃ (F V : ℝ) (_ : F ≠ 0) (_ : 0 < V)
      (_CF _vegaRough _vegaFast _ρ _ν lamV _EjC Ej2 : ℝ) (_ : 1 + lamV * Ej2 ≠ 0), True :=
  ⟨1, 1, by norm_num, by norm_num, 0, 0, 0, 0, 0, 0, 0, 0, by norm_num, trivial⟩

theorem mv_delta_single_scale_residual_form_nonvacuous :
    ∃ (F : ℝ) (_ : F ≠ 0) (_CF _vegaRough _ρ _ν lamV _EjC Ej2 : ℝ)
      (_ : 1 + lamV * Ej2 ≠ 0), True :=
  ⟨1, by norm_num, 0, 0, 0, 0, 0, 0, 0, by norm_num, trivial⟩

theorem mv_delta_single_scale_heston_limit_nonvacuous :
    ∃ (_F _CF _vegaRough _ρ _ν _EjC _Ej2 : ℝ), True :=
  ⟨1, 0, 0, 0, 0, 0, 0, trivial⟩

theorem mv_delta_constant_intensity_deriv_V_nonvacuous :
    ∃ (F V : ℝ) (_ : F ≠ 0) (_CF _vegaRough _ρ _ν lam0 _EjC Ej2 : ℝ)
      (_ : V + lam0 * Ej2 ≠ 0), True :=
  ⟨1, 1, by norm_num, 0, 0, 0, 0, 0, 0, 0, by norm_num, trivial⟩

theorem varShare_mem_Icc_nonvacuous :
    ∃ (Vrough Vfast : ℝ) (_ : 0 ≤ Vrough) (_ : 0 ≤ Vfast) (_ : 0 < Vrough + Vfast), True :=
  ⟨1, 1, by norm_num, by norm_num, by norm_num, trivial⟩

theorem mv_delta_two_scale_convex_combination_nonvacuous :
    ∃ (F Vrough Vfast : ℝ) (_ : F ≠ 0) (_ : Vrough + Vfast ≠ 0)
      (_CF _vegaRough _vegaFast _ρ _ν lamV _EjC Ej2 : ℝ) (_ : 1 + lamV * Ej2 ≠ 0), True :=
  ⟨1, 1, 1, by norm_num, by norm_num, 0, 0, 0, 0, 0, 0, 0, 0, by norm_num, trivial⟩

theorem mv_delta_two_scale_homogeneous_deg_zero_nonvacuous :
    ∃ (_F _Vrough _Vfast α : ℝ) (_ : α ≠ 0)
      (_CF _vegaRough _vegaFast _ρ _ν _lamV _EjC _Ej2 : ℝ), True :=
  ⟨1, 1, 1, 2, by norm_num, 0, 0, 0, 0, 0, 0, 0, 0, trivial⟩

theorem mv_delta_two_scale_naive_bias_nonvacuous :
    ∃ (F Vrough Vfast : ℝ) (_ : F ≠ 0) (_ : Vrough + Vfast ≠ 0)
      (_CF _vegaRough _vegaFast _ρ _ν lamV _EjC Ej2 : ℝ) (_ : 1 + lamV * Ej2 ≠ 0), True :=
  ⟨1, 1, 1, by norm_num, by norm_num, 0, 0, 0, 0, 0, 0, 0, 0, by norm_num, trivial⟩

theorem mv_delta_two_scale_deriv_Vrough_nonvacuous :
    ∃ (F Vrough Vfast : ℝ) (_ : F ≠ 0) (_ : Vrough + Vfast ≠ 0)
      (_CF _vegaRough _vegaFast _ρ _ν lamV _EjC Ej2 : ℝ) (_ : 1 + lamV * Ej2 ≠ 0), True :=
  ⟨1, 1, 1, by norm_num, by norm_num, 0, 0, 0, 0, 0, 0, 0, 0, by norm_num, trivial⟩

theorem mv_delta_two_scale_deriv_Vrough_ne_zero_nonvacuous :
    ∃ (F Vrough Vfast ρ ν vegaRough vegaFast lamV Ej2 : ℝ)
      (_ : F ≠ 0) (_ : Vrough + Vfast ≠ 0) (_ : Vfast ≠ 0)
      (_ : ρ ≠ 0) (_ : ν ≠ 0) (_ : vegaRough ≠ vegaFast) (_ : 1 + lamV * Ej2 ≠ 0), True :=
  ⟨1, 1, 1, 1, 1, 1, 0, 0, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    trivial⟩

theorem exp_jump_char_func_nonvacuous :
    ∃ (μ : ℝ) (_ : 0 < μ) (u : ℂ) (_ : u.im < 1 / μ), True :=
  ⟨1, by norm_num, 0, show (0 : ℝ) < 1 / 1 by norm_num, trivial⟩

theorem exp_jump_first_moment_nonvacuous :
    ∃ (μ : ℝ) (_ : 0 < μ), True :=
  ⟨1, by norm_num, trivial⟩

theorem exp_jump_second_moment_nonvacuous :
    ∃ (μ : ℝ) (_ : 0 < μ), True :=
  ⟨1, by norm_num, trivial⟩

theorem exp_up_jump_first_moment_nonvacuous :
    ∃ (μ : ℝ) (_ : 0 < μ) (_ : μ < 1), True :=
  ⟨1 / 2, by norm_num, by norm_num, trivial⟩

theorem exp_up_jump_second_moment_nonvacuous :
    ∃ (μ : ℝ) (_ : 0 < μ) (_ : μ < 1 / 2), True :=
  ⟨1 / 4, by norm_num, by norm_num, trivial⟩

theorem affineCharFunc_hasDerivAt_Y_nonvacuous :
    ∃ (K : ℕ) (_φ _Dfast : ℂ) (_c _ψ _Y : Fin K → ℂ) (_Vfast : ℂ) (_k : Fin K), True :=
  ⟨1, 0, 0, 0, 0, 0, 0, ⟨0, by omega⟩, trivial⟩

theorem affineCharFunc_sum_Y_deriv_nonvacuous :
    ∃ (K : ℕ) (_φ _Dfast : ℂ) (_c _ψ _Y : Fin K → ℂ) (_Vfast : ℂ), True :=
  ⟨1, 0, 0, 0, 0, 0, 0, trivial⟩

theorem affineCharFunc_hasDerivAt_Vfast_nonvacuous :
    ∃ (K : ℕ) (_φ _Dfast : ℂ) (_c _ψ _Y : Fin K → ℂ) (_Vfast : ℂ), True :=
  ⟨1, 0, 0, 0, 0, 0, 0, trivial⟩

theorem ntbHalfWidth_nonneg_nonvacuous :
    ∃ (cNtb κTc : ℝ) (_ : 0 ≤ cNtb) (_ : 0 ≤ κTc) (_F _Γ : ℝ), True :=
  ⟨1, 1, by norm_num, by norm_num, 1, 1, trivial⟩

theorem ntbHalfWidth_scale_invariant_nonvacuous :
    ∃ (_cNtb _κTc _F _Γ α : ℝ) (_ : α ≠ 0), True :=
  ⟨1, 1, 1, 1, 2, by norm_num, trivial⟩

theorem ntbClamp_mem_band_nonvacuous :
    ∃ (_hPrev _Δ δ : ℝ) (_ : 0 ≤ δ), True :=
  ⟨1, 1, 1, by norm_num, trivial⟩

theorem ntbClamp_eq_self_iff_nonvacuous :
    ∃ (_hPrev _Δ δ : ℝ) (_ : 0 ≤ δ), True :=
  ⟨1, 1, 1, by norm_num, trivial⟩

/-! ### Group 4: `StaticNoArbitrage` (7 witnesses) -/

theorem martingale_all_six_static_no_arbitrage_laws_nonvacuous :
    ∃ (Ω : Type) (m₁ m₀ : MeasurableSpace Ω) (hm : m₁ ≤ m₀) (μ : @Measure Ω m₀)
      (_ : IsProbabilityMeasure μ) (_ : SigmaFinite (μ.trim hm))
      (F₁ F₂ : Ω → ℝ) (F₀ : ℝ)
      (_ : Integrable F₂ μ) (_ : 0 ≤ᵐ[μ] F₂)
      (_ : ∫ ω, F₂ ω ∂μ = F₀) (_ : F₁ =ᵐ[μ] μ[F₂ | m₁]), True := by
  let m : MeasurableSpace Bool := inferInstance
  let μ : @Measure Bool m := Measure.dirac true
  have hprob : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have hsf : SigmaFinite (μ.trim (le_rfl : m ≤ m)) := by
    rw [trim_eq_self]
    infer_instance
  let F₂ : Bool → ℝ := fun _ => 1
  let F₁ : Bool → ℝ := μ[F₂ | m]
  exact ⟨Bool, m, m, le_rfl, μ, hprob, hsf, F₁, F₂, 1,
    integrable_const 1, Filter.Eventually.of_forall (fun _ => zero_le_one),
    integral_dirac F₂ true, Filter.EventuallyEq.rfl, trivial⟩

theorem martingale_normalized_calendar_monotonicity_nonvacuous :
    ∃ (Ω : Type) (m₁ m₀ : MeasurableSpace Ω) (hm : m₁ ≤ m₀) (μ : @Measure Ω m₀)
      (_ : IsProbabilityMeasure μ) (_ : SigmaFinite (μ.trim hm))
      (M₁ M₂ : Ω → ℝ) (_ : Integrable M₂ μ) (_ : M₁ =ᵐ[μ] μ[M₂ | m₁])
      (F₁ F₂ : ℝ) (_ : 0 < F₁) (_ : 0 < F₂) (_m : ℝ), True := by
  let m : MeasurableSpace Bool := inferInstance
  let μ : @Measure Bool m := Measure.dirac true
  have hprob : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have hsf : SigmaFinite (μ.trim (le_rfl : m ≤ m)) := by
    rw [trim_eq_self]
    infer_instance
  let M₂ : Bool → ℝ := fun _ => 1
  let M₁ : Bool → ℝ := μ[M₂ | m]
  exact ⟨Bool, m, m, le_rfl, μ, hprob, hsf, M₁, M₂,
    integrable_const 1, Filter.EventuallyEq.rfl, 1, 1, zero_lt_one, zero_lt_one, 1, trivial⟩

theorem ssviTotalVar_hasDerivAt_nonvacuous :
    ∃ (_k _θ _φ ρ : ℝ) (_ : |ρ| < 1), True :=
  ⟨0, 1, 1, 0, by norm_num, trivial⟩

theorem ssviTotalVarDeriv_hasDerivAt_nonvacuous :
    ∃ (_k _θ _φ ρ : ℝ) (_ : |ρ| < 1), True :=
  ⟨0, 1, 1, 0, by norm_num, trivial⟩

theorem ssvi_thm41_calendar_hasDerivAt_nonneg_nonvacuous :
    ∃ (_k θ : ℝ) (φ : ℝ → ℝ) (φ' ρ : ℝ)
      (_ : HasDerivAt φ φ' θ) (_ : 0 < φ θ) (_ : |ρ| < 1)
      (_ : 0 ≤ (φ θ + θ * φ') / φ θ)
      (_ : ρ ^ 2 * ((φ θ + θ * φ') / φ θ) ≤ 1 + Real.sqrt (1 - ρ ^ 2)), True :=
  ⟨0, 1, fun _ => 1, 0, 0, hasDerivAt_const 1 1, by norm_num, by norm_num, by norm_num,
    by rw [show (1 : ℝ) - 0 ^ 2 = 1 by norm_num, Real.sqrt_one]; norm_num, trivial⟩

theorem ssvi_wing_slope_bound_nonvacuous :
    ∃ (_k θ φ ρ : ℝ) (_ : 0 < θ) (_ : 0 < φ) (_ : |ρ| < 1)
      (_ : θ * φ * (1 + |ρ|) < 4), True :=
  ⟨0, 1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem ssvi_thm42_durrleman_pos_nonvacuous :
    ∃ (_k θ φ ρ : ℝ) (_ : 0 < θ) (_ : 0 < φ) (_ : |ρ| < 1)
      (_ : θ * φ * (1 + |ρ|) ≤ 4) (_ : θ * φ ^ 2 * (1 + |ρ|) ≤ 4), True :=
  ⟨0, 1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

/-! ### Group 5: `COSDifferentiation` (1 witness) -/

theorem cosSumPrice_single_solve_accumulators_nonvacuous :
    ∃ (N K : ℕ) (_v : Fin N → ℝ) (_phase _φ _Dfast : Fin N → ℂ)
      (_c : Fin K → ℂ) (_ψ : Fin N → Fin K → ℂ) (_Y : Fin K → ℝ) (_Vfast : ℝ), True :=
  ⟨2, 2, fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 1, fun _ _ => 1,
    fun _ => 0, 0, trivial⟩

/-! ### Group 6: Deterministic Admissibility & IET Step Guards (2 witnesses) -/

theorem volterraInputG0_admissible_of_factor_guards_nonvacuous :
    ∃ (K : ℕ) (vBase κ θ : ℝ) (c lam Y0 : Fin K → ℝ)
      (_ : ∀ j, 0 ≤ c j)
      (_ : 0 ≤ vBase + ∑ j : Fin K, c j * Y0 j)
      (_ : ∀ j, lam j * Y0 j ≤ κ * θ), True :=
  ⟨1, 1 / 4, 1, 1 / 4, fun _ => 1, fun _ => 1, fun _ => 1 / 8,
    fun _ => by norm_num, by norm_num, fun _ => by norm_num, trivial⟩

theorem iet_step_guard_strip_and_martingale_denom_nonvacuous :
    ∃ (K : ℕ) (c lam : Fin K → ℝ) (ρ ν κ dt : ℝ) (_lamV : ℂ) (μJ : ℂ)
      (_ : ∀ j, 0 ≤ c j) (_ : ∀ j, 0 ≤ lam j) (_ : 0 ≤ dt) (_ : 0 ≤ κ)
      (_ : (dt / 2) * (∑ j : Fin K, c j) * (ρ * ν - κ) < 1) (_ : 1 + μJ ≠ 0), True :=
  ⟨1, fun _ => 1, fun _ => 1, 4 / 5, 4, 0, 1 / 2, 0, (1 / 10 : ℂ),
    fun _ => by norm_num, fun _ => by norm_num, by norm_num, le_rfl,
    by norm_num, by norm_num, trivial⟩

end OptionPricingMSARJ.Sanity
