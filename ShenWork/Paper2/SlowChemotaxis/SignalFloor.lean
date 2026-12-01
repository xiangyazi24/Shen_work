/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper3.IntervalDomainMinimalSignalFloor
import ShenWork.Paper2.IntervalDomainMEllipticResolverAgreementIcc

/-!
# Lower bound for the signal from the mass, for general `m`
-/

open Filter MeasureTheory Set Topology
open scoped Topology Interval

namespace ShenWork.SlowChemotaxis

open ShenWork.IntervalDomain
open ShenWork.IntervalNeumannFullKernel
open ShenWork.IntervalDomainResolverStrictPos
open ShenWork.IntervalResolverPositivity
open ShenWork.IntervalResolverGradientBridge
open ShenWork.PDE
open ShenWork.Paper2
open ShenWork.Paper3
open ShenWork.IntervalPicardLimitCoeffConv
open ShenWork.IntervalDomainLogisticWeakH2Adapter

noncomputable section

/-- Exact mass and a pointwise upper bound for `u(t, ·)` give a positive lower
bound for the signal on `[0,1]`.  This is the general-`m` version of
`intervalDomain_solution_signal_lower_of_mass_upper`. -/
theorem signal_lower_of_mass_upper
    (p : CM2Params) {T t uStar M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (hM : 0 < M)
    (hmass : intervalDomainM.integral (u t) = uStar)
    (hupper : ∀ z : intervalDomainPoint, u t z ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      intervalMinimalSignalLower p uStar M ≤ intervalDomainLift (v t) x := by
  let U : ℝ → ℝ := liftRepr (u t)
  have hU_cont : Continuous U := by
    apply liftRepr_continuous
    exact ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
  have hU_eq : ∀ y ∈ Icc (0 : ℝ) 1,
      U y = intervalDomainLift (u t) y := by
    intro y hy
    exact liftRepr_eq_on_Icc hy
  have hU_nonneg : ∀ y, 0 ≤ U y := by
    intro y
    dsimp [U, liftRepr]
    rw [intervalDomainLift, dif_pos (clamp01_mem y)]
    exact (hsol.u_pos' ht.1 ht.2).le
  have hU_le : ∀ y, U y ≤ M := by
    intro y
    dsimp [U, liftRepr]
    rw [intervalDomainLift, dif_pos (clamp01_mem y)]
    exact hupper _
  have hU_mass : (∫ y, U y ∂(intervalMeasure 1)) = uStar := by
    rw [IntervalConjugateKernelIBP.intervalMeasure_one_integral_eq_intervalIntegral]
    calc
      (∫ y in (0 : ℝ)..1, U y) =
          ∫ y in (0 : ℝ)..1, intervalDomainLift (u t) y := by
            apply intervalIntegral.integral_congr
            intro y hy
            rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
            exact hU_eq y hy
      _ = intervalDomainM.integral (u t) := rfl
      _ = uStar := hmass
  have hmoment := intervalMinimalPowerMassLower_le_integral
    p hU_cont hU_nonneg hU_le hU_mass
  let source : ℝ → ℝ := fun y => p.ν * U y ^ p.γ
  have hsource_cont : Continuous source := by
    dsimp [source]
    exact continuous_const.mul
      ((Real.continuous_rpow_const p.hγ.le).comp hU_cont)
  have hsource_nonneg : ∀ y, 0 ≤ source y := by
    intro y
    exact mul_nonneg p.hν.le (Real.rpow_nonneg (hU_nonneg y) _)
  have hsource_upper : ∀ y, source y ≤ p.ν * M ^ p.γ := by
    intro y
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hU_nonneg y) (hU_le y) p.hγ.le) p.hν.le
  have hB : 0 ≤ p.ν * M ^ p.γ :=
    mul_nonneg p.hν.le (Real.rpow_nonneg hM.le _)
  have hsource_bound : ∀ y, |source y| ≤ p.ν * M ^ p.γ := by
    intro y
    rw [abs_of_nonneg (hsource_nonneg y)]
    exact hsource_upper y
  have hsource_int : Integrable source (intervalMeasure 1) :=
    intervalMeasure_integrable_of_abs_bound
      hsource_cont.aestronglyMeasurable hsource_bound
  have hsourceMass : p.ν * intervalMinimalPowerMassLower p uStar M ≤
      ∫ y, source y ∂(intervalMeasure 1) := by
    have hsourceIntegral : (∫ y, source y ∂(intervalMeasure 1)) =
        p.ν * ∫ y, U y ^ p.γ ∂(intervalMeasure 1) := by
      dsimp [source]
      rw [integral_const_mul]
    rw [hsourceIntegral]
    exact mul_le_mul_of_nonneg_left hmoment p.hν.le
  intro x hx
  have hresolver := cosineResolver_ge_massGap_Icc p hsource_cont hB
    hsource_nonneg hsource_bound hsource_int hx
  have hmassmul : intervalMinimalSignalLower p uStar M ≤
      unitIntervalResolverMassGapConstant p *
        (∫ y, source y ∂(intervalMeasure 1)) := by
    dsimp [intervalMinimalSignalLower]
    simpa [mul_assoc] using
      (mul_le_mul_of_nonneg_left hsourceMass
        (unitIntervalResolverMassGapConstant_pos p).le)
  have hsource_coeff : ∀ k,
      cosineCoeffs source k =
        (intervalNeumannResolverSourceCoeff p (u t) k).re := by
    intro k
    calc
      cosineCoeffs source k =
          cosineCoeffs
            (fun y => p.ν * intervalDomainLift (u t) y ^ p.γ) k := by
              apply cosineCoeffs_congr_on_Icc
              intro y hy
              dsimp [source]
              rw [hU_eq y hy]
      _ = (intervalNeumannResolverSourceCoeff p (u t) k).re := by
        symm
        exact resolverSourceCoeff_re_eq_cosineCoeffs p (u t) k
  have hsource_resolver :
      (∑' k, cosineCoeffs source k * unitIntervalCosineMode k x /
        (p.μ + unitIntervalCosineEigenvalue k)) =
          intervalNeumannResolverR p (u t) ⟨x, hx⟩ := by
    unfold intervalNeumannResolverR
    apply tsum_congr
    intro k
    rw [hsource_coeff k, resolverCoeff_re_eq]
    have heig : unitIntervalNeumannSpectrum.eigenvalue k =
        unitIntervalCosineEigenvalue k := by
      rw [show unitIntervalNeumannSpectrum.eigenvalue k =
        (k : ℝ) ^ 2 * Real.pi ^ 2 from rfl, unitIntervalCosineEigenvalue]
      ring
    rw [heig]
    ring
  have hv :=
    ShenWork.Paper2.IntervalDomainM.solution_v_eq_resolver_pointwise_IccM hsol ht hx
  calc
    intervalMinimalSignalLower p uStar M ≤
        unitIntervalResolverMassGapConstant p *
          (∫ y, source y ∂(intervalMeasure 1)) := hmassmul
    _ ≤ ∑' k, cosineCoeffs source k * unitIntervalCosineMode k x /
        (p.μ + unitIntervalCosineEigenvalue k) := hresolver
    _ = intervalNeumannResolverR p (u t) ⟨x, hx⟩ := hsource_resolver
    _ = intervalDomainLift (v t) x := hv

/-- The lower bound for the signal is monotone in the mass. -/
theorem intervalMinimalSignalLower_mono (p : CM2Params) {m₁ m₂ M : ℝ}
    (hm₁ : 0 ≤ m₁) (h : m₁ ≤ m₂) (hM : 0 ≤ M) :
    intervalMinimalSignalLower p m₁ M ≤ intervalMinimalSignalLower p m₂ M := by
  unfold intervalMinimalSignalLower
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (unitIntervalResolverMassGapConstant_pos p).le p.hν.le)
  unfold intervalMinimalPowerMassLower
  split_ifs
  · exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hM _)
  · exact Real.rpow_le_rpow hm₁ h p.hγ.le

end

end ShenWork.SlowChemotaxis

#print axioms ShenWork.SlowChemotaxis.signal_lower_of_mass_upper
#print axioms ShenWork.SlowChemotaxis.intervalMinimalSignalLower_mono
