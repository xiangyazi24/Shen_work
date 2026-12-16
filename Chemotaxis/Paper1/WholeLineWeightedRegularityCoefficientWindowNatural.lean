import Chemotaxis.Paper1.WholeLineWeightedRegularityForcingHolderConsequencesNatural

open Chemotaxis.Paper1

open Filter MeasureTheory Real Set Topology

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Natural coefficient data on a positive classical window

This file discharges the pointwise bounds and spatial measurability inputs of
the exact-weight forcing trajectory directly from the classical slices and
the corrected traveling-wave speed condition.
-/



/-- The canonical classical positive window and the corrected traveling wave
produce the exact-weight generator-forcing trajectory with its uniform time
modulus.  All five coefficient budgets are the explicit Section 5 common
budgets; no coefficient bound or measurability premise is carried by the
statement. -/
theorem
    exists_weightedForcingWindow_holder_data_of_population_H1_trajectories_and_classical_wave
    (p : CMParams) {M T eta c a b Hu Blog : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    {EW EWx HW HWx : ℝ}
    {W X : ℝ → WholeLineRealL2}
    (hab : a ≤ b) (hdiam : b - a ≤ 1)
    (ha : 0 < a) (hbT : b < T)
    (hM : 1 ≤ M) (heta : 0 < eta) (heta1 : eta < 1)
    (hsol : IsClassicalSolution p T u v)
    (hchi : p.χ ≠ 0)
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hMChi : MChi p ≤ M)
    (hu2 : ∀ q ∈ Set.Icc a b, ContDiff ℝ 2 (coMovingPath c u q))
    (hv2 : ∀ q ∈ Set.Icc a b, ContDiff ℝ 2 (coMovingPath c v q))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (huM : ∀ q ∈ Set.Icc a b, ∀ x,
      coMovingPath c u q x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : ∀ q ∈ Set.Icc a b,
      coMovingPath c v q = frozenElliptic p (coMovingPath c u q))
    (hHu : 0 ≤ Hu)
    (huHolder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x,
      |coMovingPath c u s x - coMovingPath c u t x| ≤
        Hu * |s - t| ^ (1 / 2 : ℝ))
    (hBlog : 0 ≤ Blog)
    (hlog : ∀ x, |deriv U x / U x| ≤ Blog)
    (hF_sq_phys : ∀ q ∈ Set.Icc a b, Integrable (fun x =>
      weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V q x ^ 2) volume)
    (hEW : 0 ≤ EW) (hEWx : 0 ≤ EWx)
    (hHW : 0 ≤ HW) (hHWx : 0 ≤ HWx)
    (hWrep : ∀ q ∈ Set.Icc a b,
      (((W q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedPopulation eta (coMovingPath c u) U q))
    (hXrep : ∀ q ∈ Set.Icc a b,
      (((X q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedPopulationX eta (coMovingPath c u) U q))
    (hWnorm : ∀ q ∈ Set.Icc a b, ‖W q‖ ≤ EW)
    (hXnorm : ∀ q ∈ Set.Icc a b, ‖X q‖ ≤ EWx)
    (hWmod : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖W s - W t‖ ≤ HW * |s - t| ^ forcingTimeExponent p)
    (hXmod : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖X s - X t‖ ≤ HWx * |s - t| ^ forcingTimeExponent p) :
    ∃ H : ℝ, 0 ≤ H ∧
      (∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        ‖weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
              p eta c u v U V hab s -
            weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
              p eta c u v U V hab t‖ ≤
          H * |s - t| ^ forcingTimeExponent p) ∧
      Continuous
        (weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
          p eta c u v U V hab) ∧
      ∀ q ∈ Set.Icc a b,
        (((weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
              p eta c u v U V hab q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
          weightedGeneratorForcing p eta
            (coMovingPath c u) (coMovingPath c v) U V q) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hMChiPos : 0 < MChi p :=
    lt_of_lt_of_le (hbound.pos 0) (hbound.le_MChi 0)
  have hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M := fun x =>
    ⟨(hTW.U_pos x).le, (hbound.le_MChi x).trans hMChi⟩
  have hUpos : ∀ x, 0 < U x := hTW.U_pos
  have hVEq : V = frozenElliptic p U :=
    IsTravelingWave.V_eq_frozenElliptic_full hTW hbound hreg
  have huC : ∀ q ∈ Set.Icc a b, IsCUnifBdd (coMovingPath c u q) := by
    intro q hq
    refine ⟨(hu2 q hq).continuous, ⟨M, fun x => ?_⟩⟩
    rw [abs_of_nonneg (huM q hq x).1]
    exact (huM q hq x).2
  have hUC : IsCUnifBdd U :=
    U_isCUnifBdd_of_continuous hbound hreg.U_cont
  have hgamma0 : 0 ≤ p.γ := zero_le_one.trans p.hγ
  have hvUpper : ∀ q ∈ Set.Icc a b, ∀ x,
      coMovingPath c v q x ≤ M ^ p.γ := by
    intro q hq x
    rw [hvEq q hq]
    exact frozenElliptic_le_of_rpow_le p (Real.rpow_nonneg hM0 _)
      (hu2 q hq).continuous (fun y => (huM q hq y).1)
      (fun y => Real.rpow_le_rpow (huM q hq y).1 (huM q hq y).2 hgamma0) x
  have hvM : ∀ q ∈ Set.Icc a b, ∀ x,
      coMovingPath c v q x ∈ Set.Icc (0 : ℝ) (M ^ p.γ) := by
    intro q hq x
    constructor
    · rw [hvEq q hq]
      exact frozenElliptic_nonneg p (fun y => (huM q hq y).1) x
    · exact hvUpper q hq x
  have hvDeriv : ∀ q ∈ Set.Icc a b, ∀ x,
      |deriv (coMovingPath c v q) x| ≤ M ^ p.γ := by
    intro q hq x
    have hx := hvUpper q hq x
    rw [hvEq q hq] at hx ⊢
    exact (frozenElliptic_deriv_abs_le p (huC q hq)
      (fun y => (huM q hq y).1) x).trans hx
  have hspeed := remark5SpeedCondition_of_correctedCStarStar_lt p hc
  have hbarrier := barrierSpeed_lt_of_correctedCStarStar_lt p hc
  have hcoeff : ∀ q ∈ Set.Icc a b, ∀ x,
      |fluxB1 p (coMovingPath c u) (coMovingPath c v) q x| ≤
          commonB1 p M ∧
        |fluxB2 p (coMovingPath c u) (coMovingPath c v) U q x| ≤
          commonB2 p M ∧
        |fluxB3 p U x| ≤ commonB3 p M ∧
        |fluxB4 p U x| ≤ commonB4 p M := by
    intro q hq x
    have hx := coefficientBounds_of_barrier_speed_common_bound p
      (sigma := waveSigma) (t := q) (x := x)
      (by norm_num [waveSigma]) hchi hspeed hbarrier hTW hreg hbound
      hMChi (huM q hq x) (hvDeriv q hq x)
    simpa only [commonB1, commonB2, commonB3,
      commonB4, concreteLu] using hx
  let K₁ : ℝ := commonB1 p M
  let K₂ : ℝ := commonB2 p M +
    (2 * p.m + p.γ) * M ^ (p.m + p.γ - 1) +
      |eta| * commonB1 p M
  let K₃ : ℝ := commonB3 p M
  let K₄ : ℝ := commonB4 p M + |eta| * commonB3 p M
  let KR : ℝ := 1 + (1 + p.α) * M ^ p.α
  obtain ⟨hCommon1, hCommon2, hCommon3, hCommon4, _hResolver⟩ :=
    commonBounds_nonneg p hM0 hMChiPos
  have hzeroBudget :
      0 ≤ (2 * p.m + p.γ) * M ^ (p.m + p.γ - 1) := by
    exact mul_nonneg (by linarith [p.hm, p.hγ]) (Real.rpow_nonneg hM0 _)
  have hK₁ : 0 ≤ K₁ := hCommon1
  have hK₂ : 0 ≤ K₂ := by
    dsimp only [K₂]
    positivity
  have hK₃ : 0 ≤ K₃ := hCommon3
  have hK₄ : 0 ≤ K₄ := by
    dsimp only [K₄]
    positivity
  have hKR : 0 ≤ KR := by
    dsimp only [KR]
    exact add_nonneg zero_le_one
      (mul_nonneg (by linarith [p.hα]) (Real.rpow_nonneg hM0 _))
  have hB₁_bound : ∀ q ∈ Set.Icc a b, ∀ x,
      |fluxB1 p (coMovingPath c u) (coMovingPath c v) q x| ≤ K₁ :=
    fun q hq x => (hcoeff q hq x).1
  have hB₂_bound : ∀ q ∈ Set.Icc a b, ∀ x,
      |weightedFluxPopulationCoefficient p eta
        (coMovingPath c u) (coMovingPath c v) U q x| ≤ K₂ := by
    intro q hq x
    have hz := correctedChemZeroCoefficient_abs_le p hM0
      (huM q hq x) (hUM x) (hvM q hq x)
    dsimp only [weightedFluxPopulationCoefficient, K₂]
    calc
      |fluxB2 p (coMovingPath c u) (coMovingPath c v) U q x +
            correctedChemZeroCoefficient p
              (coMovingPath c u) (coMovingPath c v) U q x -
          eta * fluxB1 p (coMovingPath c u) (coMovingPath c v) q x| ≤
          |fluxB2 p (coMovingPath c u) (coMovingPath c v) U q x| +
              |correctedChemZeroCoefficient p
                (coMovingPath c u) (coMovingPath c v) U q x| +
            |eta * fluxB1 p (coMovingPath c u) (coMovingPath c v) q x| := by
          exact (abs_sub _ _).trans
            (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ commonB2 p M +
              (2 * p.m + p.γ) * M ^ (p.m + p.γ - 1) +
            |eta| * commonB1 p M := by
          rw [abs_mul]
          exact add_le_add
            (add_le_add (hcoeff q hq x).2.1 hz)
            (mul_le_mul_of_nonneg_left (hcoeff q hq x).1 (abs_nonneg eta))
  have hB₃_bound : ∀ x, |fluxB3 p U x| ≤ K₃ :=
    fun x => (hcoeff a ⟨le_rfl, hab⟩ x).2.2.1
  have hB₄_bound : ∀ x,
      |weightedFluxSignalCoefficient p eta U x| ≤ K₄ := by
    intro x
    dsimp only [weightedFluxSignalCoefficient, K₄]
    calc
      |fluxB4 p U x - eta * fluxB3 p U x| ≤
          |fluxB4 p U x| + |eta * fluxB3 p U x| := abs_sub _ _
      _ ≤ commonB4 p M + |eta| * commonB3 p M := by
        rw [abs_mul]
        exact add_le_add (hcoeff a ⟨le_rfl, hab⟩ x).2.2.2
          (mul_le_mul_of_nonneg_left
            (hcoeff a ⟨le_rfl, hab⟩ x).2.2.1 (abs_nonneg eta))
  have hR_bound : ∀ q ∈ Set.Icc a b, ∀ x,
      |1 - meanA (1 + p.α) (coMovingPath c u) U q x| ≤ KR := by
    intro q hq x
    have hA := meanCoefficient_abs_le
      (show 1 ≤ 1 + p.α by linarith [p.hα]) hM0
      (huM q hq x) (hUM x)
    have hA' :
        |meanA (1 + p.α) (coMovingPath c u) U q x| ≤
          (1 + p.α) * M ^ p.α := by
      simpa only [meanA, add_sub_cancel_left] using hA
    dsimp only [KR]
    calc
      |1 - meanA (1 + p.α) (coMovingPath c u) U q x| ≤
          |(1 : ℝ)| + |meanA (1 + p.α) (coMovingPath c u) U q x| :=
        abs_sub _ _
      _ ≤ 1 + (1 + p.α) * M ^ p.α := by
        rw [abs_one]
        linarith
  have hB₁_meas : ∀ q ∈ Set.Icc a b, AEStronglyMeasurable
      (fluxB1 p (coMovingPath c u) (coMovingPath c v) q) volume := by
    intro q hq
    unfold fluxB1
    exact ((measurable_const.mul
      ((hv2 q hq).continuous_deriv (by norm_num)).measurable).mul
        ((Real.continuous_rpow_const (sub_nonneg.mpr p.hm)).comp
          (hu2 q hq).continuous).measurable).aestronglyMeasurable
  have hB₂_meas : ∀ q ∈ Set.Icc a b, AEStronglyMeasurable
      (weightedFluxPopulationCoefficient p eta
        (coMovingPath c u) (coMovingPath c v) U q) volume := by
    intro q hq
    have hAm1 := meanA_measurable_of_continuous_nonneg (p.m - 1)
      (hu2 q hq).continuous hU2.continuous
      (fun x => (huM q hq x).1) (fun x => (hUM x).1)
    have hAm := meanA_measurable_of_continuous_nonneg p.m
      (hu2 q hq).continuous hU2.continuous
      (fun x => (huM q hq x).1) (fun x => (hUM x).1)
    have hAmg := meanA_measurable_of_continuous_nonneg (p.m + p.γ)
      (hu2 q hq).continuous hU2.continuous
      (fun x => (huM q hq x).1) (fun x => (hUM x).1)
    have hB1m : Measurable
        (fluxB1 p (coMovingPath c u) (coMovingPath c v) q) := by
      unfold fluxB1
      exact (measurable_const.mul
        ((hv2 q hq).continuous_deriv (by norm_num)).measurable).mul
          ((Real.continuous_rpow_const (sub_nonneg.mpr p.hm)).comp
            (hu2 q hq).continuous).measurable
    have hB2m : Measurable
        (fluxB2 p (coMovingPath c u) (coMovingPath c v) U q) := by
      unfold fluxB2
      exact (((measurable_const.mul
        (hU2.continuous_deriv (by norm_num)).measurable).mul
          ((hv2 q hq).continuous_deriv (by norm_num)).measurable).mul hAm1)
    unfold weightedFluxPopulationCoefficient
    unfold correctedChemZeroCoefficient
    exact ((hB2m.add
      (((hv2 q hq).continuous.measurable.mul hAm).sub hAmg)).sub
        (measurable_const.mul hB1m)).aestronglyMeasurable
  have hB₃_meas : AEStronglyMeasurable (fluxB3 p U) volume := by
    unfold fluxB3
    exact ((measurable_const.mul
      ((Real.continuous_rpow_const (sub_nonneg.mpr p.hm)).comp
        hU2.continuous).measurable).mul
          (hU2.continuous_deriv (by norm_num)).measurable).aestronglyMeasurable
  have hB₄_meas : AEStronglyMeasurable
      (weightedFluxSignalCoefficient p eta U) volume := by
    have hB3m : Measurable (fluxB3 p U) := by
      unfold fluxB3
      exact (measurable_const.mul
        (((Real.continuous_rpow_const (sub_nonneg.mpr p.hm)).comp
          hU2.continuous).measurable)).mul
            (hU2.continuous_deriv (by norm_num)).measurable
    have hB4m : Measurable (fluxB4 p U) := by
      unfold fluxB4
      exact ((Real.continuous_rpow_const (zero_le_one.trans p.hm)).comp
        hU2.continuous).measurable
    unfold weightedFluxSignalCoefficient
    exact (hB4m.sub (measurable_const.mul hB3m)).aestronglyMeasurable
  have hR_meas : ∀ q ∈ Set.Icc a b, AEStronglyMeasurable
      (fun x => 1 - meanA (1 + p.α) (coMovingPath c u) U q x) volume := by
    intro q hq
    exact (measurable_const.sub
      (meanA_measurable_of_continuous_nonneg (1 + p.α)
        (hu2 q hq).continuous hU2.continuous
        (fun x => (huM q hq x).1) (fun x => (hUM x).1))).aestronglyMeasurable
  exact
    exists_weightedForcingWindow_holder_data_of_population_H1_trajectories_and_coefficient_data
      p hab hdiam ha hbT hM heta heta1 hsol hTW hu2 hv2 hU2 hV2
      huC hUC huM hUM hUpos hvEq hVEq hHu huHolder hBlog hlog
      hK₁ hK₂ hK₃ hK₄ hKR
      hB₁_bound hB₂_bound hB₃_bound hB₄_bound hR_bound
      hB₁_meas hB₂_meas hB₃_meas hB₄_meas hR_meas
      hF_sq_phys hEW hEWx hHW hHWx hWrep hXrep hWnorm hXnorm hWmod hXmod


end Chemotaxis.Paper1
