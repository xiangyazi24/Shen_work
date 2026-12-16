import Chemotaxis.PDE.Interval.IntervalDomainContinuousExtension
import Chemotaxis.PDE.Interval.IntervalCosineInversion
import Chemotaxis.PDE.Interval.IntervalCoupledRegularityBootstrap
import Chemotaxis.PDE.Interval.IntervalSourceCoefficientTimeC1
import Chemotaxis.PDE.Interval.IntervalSemigroupNeumann
import Chemotaxis.Paper2.IntervalConjugateDuhamelMap
import Chemotaxis.PDE.Interval.IntervalDuhamelSourceTimeC1On
import Chemotaxis.Paper2.IntervalConjugatePicard
import Chemotaxis.Paper2.IntervalResolverDirectTimeRegularity
import Chemotaxis.PDE.Interval.IntervalCosineSliceRegularity
import Chemotaxis.PDE.Interval.IntervalMildCriterionFromSpectral
import Chemotaxis.Paper2.IntervalMildToClassical
import Chemotaxis.Paper2.IntervalDomainResolverStrictPos
import Chemotaxis.Paper2.IntervalResolverWeakBounds
import Chemotaxis.PDE.Interval.IntervalResolverGradientTransfer
import Chemotaxis.PDE.Interval.IntervalDuhamelRegularity
import Chemotaxis.PDE.IntervalTimeSoftClamp
import Chemotaxis.Paper2.IntervalDomainRestartLocalImplication
import Chemotaxis.Paper2.IntervalLemma31Closure
import Chemotaxis.PDE.Interval.IntervalLogisticLipschitz
import Chemotaxis.PDE.Interval.IntervalNeumannEllipticResolverR
import Chemotaxis.Paper2.IntervalUniformConjugateCore
import Chemotaxis.Paper2.IntervalConjugatePicardBounds
import Mathlib.Topology.MetricSpace.Contracting
import Chemotaxis.Paper2.IntervalConjugateHmapsToPos
import Chemotaxis.Paper2.IntervalConjugateKernelJointMeas
import Chemotaxis.Paper2.IntervalConjugateFluxDiffBall
import Chemotaxis.Paper2.IntervalConjugateLogisticDiffBall
import Chemotaxis.Paper2.IntervalConjugateBallSupBound
import Chemotaxis.Paper2.IntervalConjugateConePreserved
import Chemotaxis.Paper2.IntervalMildPicardThreshold
import Chemotaxis.Paper2.IntervalBFormNegPartStrictPosBarrier
import Chemotaxis.Paper2.IntervalBFormNegativePartEnergy
import Chemotaxis.Paper2.IntervalBFormRegularNegativePartEnergy
import Chemotaxis.Paper2.IntervalBFormLinearDriftComparisonForRegularSolutions
import Chemotaxis.Paper2.IntervalBFormTruncationAgreement

open Chemotaxis.Paper2

open Filter Topology Set MeasureTheory

open Chemotaxis.IntervalDomain
  (intervalDomain intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel
  (intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugatePicard
  (ConjugateMildSolutionData UniformConjugateMildExistenceCore
   conjugatePicardIter conjugatePicardLimit)
open Chemotaxis.IntervalConjugateDuhamelMap
  (IntervalConjugateMildSolution intervalConjugateDuhamelMap)
open Chemotaxis.IntervalMildPicard
  (HasContinuousSlices HasJointMeasurability)

noncomputable section

namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart

/-- Analytic certificate for the faithful truncated Duhamel map on the scalar
budget carried by `C`.

This is deliberately separate from `UniformConjugateMildExistenceCore`: the
uniform core fixes only scalar budgets and base-datum estimates, while the
fields below assert the actual maps-to, regularity, and contraction facts for
the truncated map. -/
structure UniformTruncatedConjugateMapCertificate
    (p : CM2Params) {u₀ : intervalDomainPoint → ℝ}
    (C : UniformConjugateMildExistenceCore p u₀) where
  hmapsTo : ∀ (w : ℝ → intervalDomainPoint → ℝ),
    (∀ t, 0 < t → t ≤ C.T → ∀ x, |w t x| ≤ C.R) →
    HasContinuousSlices C.T w →
    ∀ t, 0 < t → t ≤ C.T → ∀ x : intervalDomainPoint,
      |truncatedConjugateDuhamelMap p u₀ w t x| ≤ C.R
  hcont_preserved : ∀ (w : ℝ → intervalDomainPoint → ℝ),
    (∀ t, 0 < t → t ≤ C.T → ∀ x, |w t x| ≤ C.R) →
    HasContinuousSlices C.T w →
    HasJointMeasurability w →
    HasContinuousSlices C.T
      (fun t x => truncatedConjugateDuhamelMap p u₀ w t x)
  hcontr : ∀ (u w : ℝ → intervalDomainPoint → ℝ) (d : ℝ),
    (∀ t, 0 < t → t ≤ C.T → ∀ x, |u t x| ≤ C.R) →
    (∀ t, 0 < t → t ≤ C.T → ∀ x, |w t x| ≤ C.R) →
    HasContinuousSlices C.T u →
    HasContinuousSlices C.T w →
    HasJointMeasurability u →
    HasJointMeasurability w →
    (∀ t, 0 < t → t ≤ C.T → ∀ x, |u t x - w t x| ≤ d) →
    ∀ t, 0 < t → t ≤ C.T → ∀ x : intervalDomainPoint,
      |truncatedConjugateDuhamelMap p u₀ u t x
        - truncatedConjugateDuhamelMap p u₀ w t x| ≤ C.K * d
  hmeas_preserved : ∀ w, HasJointMeasurability w →
    HasJointMeasurability
      (fun t x => truncatedConjugateDuhamelMap p u₀ w t x)

/-- Uniform truncated B-form Picard core, anchored to the floor-free uniform
full core but using the faithful truncated map.  The analytic map/contraction
fields are explicit; the fixed point is produced by
`truncatedConjugateMildSolutionData_of_data`. -/
structure UniformTruncatedConjugateMildExistenceCore
    (p : CM2Params) {u₀ : intervalDomainPoint → ℝ}
    (C : UniformConjugateMildExistenceCore p u₀) where
  hbase_cont : HasContinuousSlices C.T (truncatedConjugatePicardIter p u₀ 0)
  hmapsTo : ∀ (w : ℝ → intervalDomainPoint → ℝ),
    (∀ t, 0 < t → t ≤ C.T → ∀ x, |w t x| ≤ C.R) →
    HasContinuousSlices C.T w →
    ∀ t, 0 < t → t ≤ C.T → ∀ x : intervalDomainPoint,
      |truncatedConjugateDuhamelMap p u₀ w t x| ≤ C.R
  hcont_preserved : ∀ (w : ℝ → intervalDomainPoint → ℝ),
    (∀ t, 0 < t → t ≤ C.T → ∀ x, |w t x| ≤ C.R) →
    HasContinuousSlices C.T w →
    HasJointMeasurability w →
    HasContinuousSlices C.T
      (fun t x => truncatedConjugateDuhamelMap p u₀ w t x)
  hcontr : ∀ (u w : ℝ → intervalDomainPoint → ℝ) (d : ℝ),
    (∀ t, 0 < t → t ≤ C.T → ∀ x, |u t x| ≤ C.R) →
    (∀ t, 0 < t → t ≤ C.T → ∀ x, |w t x| ≤ C.R) →
    HasContinuousSlices C.T u →
    HasContinuousSlices C.T w →
    HasJointMeasurability u →
    HasJointMeasurability w →
    (∀ t, 0 < t → t ≤ C.T → ∀ x, |u t x - w t x| ≤ d) →
    ∀ t, 0 < t → t ≤ C.T → ∀ x : intervalDomainPoint,
      |truncatedConjugateDuhamelMap p u₀ u t x
        - truncatedConjugateDuhamelMap p u₀ w t x| ≤ C.K * d
  hbase_diff : ∀ t, 0 < t → t ≤ C.T → ∀ x : intervalDomainPoint,
    |truncatedConjugatePicardIter p u₀ 1 t x
      - truncatedConjugatePicardIter p u₀ 0 t x| ≤ C.C₀
  hbase_meas : HasJointMeasurability (truncatedConjugatePicardIter p u₀ 0)
  hmeas_preserved : ∀ w, HasJointMeasurability w →
    HasJointMeasurability
      (fun t x => truncatedConjugateDuhamelMap p u₀ w t x)

def UniformTruncatedConjugateMildExistenceCore.toData
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    {C : UniformConjugateMildExistenceCore p u₀}
    (HT : UniformTruncatedConjugateMildExistenceCore p C) :
    TruncatedConjugateMildExistenceData p u₀ where
  T := C.T
  M := C.R
  K := C.K
  C₀ := C.C₀
  hT := C.hT
  hM := C.hR
  hK := C.hK
  hK_nn := C.hK_nn
  hC₀ := C.hC₀
  hbase_ball := by
    intro t ht htT x
    simpa [truncatedConjugatePicardIter,
      Chemotaxis.IntervalConjugatePicard.conjugatePicardIter]
      using C.hbase_picard_ball t ht htT x
  hbase_lift_bound := by
    intro y
    have hM0_le_R : C.M0 ≤ C.R := by
      rw [C.hR_eq]
      linarith [C.hM0.le]
    unfold intervalDomainLift
    split_ifs with hy
    · exact (C.hbase_ball ⟨y, hy⟩).trans hM0_le_R
    · simpa using C.hR.le
  hbase_lift_meas := by
    have hmeas : Measurable (intervalDomainLift u₀) :=
      Chemotaxis.IntervalMildPicardThreshold.intervalDomainLift_measurable_of_continuous_prime
        C.hbase_cont
    exact hmeas.aestronglyMeasurable
  hbase_cont := HT.hbase_cont
  hmapsTo := HT.hmapsTo
  hcont_preserved := HT.hcont_preserved
  hcontr := HT.hcontr
  hbase_diff := HT.hbase_diff
  hbase_meas := HT.hbase_meas
  hmeas_preserved := HT.hmeas_preserved

def UniformTruncatedConjugateMildExistenceCore.solutionData
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    {C : UniformConjugateMildExistenceCore p u₀}
    (HT : UniformTruncatedConjugateMildExistenceCore p C) :
    TruncatedConjugateMildSolutionData p u₀ :=
  truncatedConjugateMildSolutionData_of_data HT.toData

/-- Positive part applied pointwise to an interval slice. -/
def positivePartSlice (w : intervalDomainPoint → ℝ) :
    intervalDomainPoint → ℝ :=
  fun x => positivePart (w x)

theorem abs_positivePart_le_abs (r : ℝ) :
    |positivePart r| ≤ |r| := by
  by_cases hr : 0 ≤ r
  · simp [positivePart, hr]
  · have hr' : r ≤ 0 := le_of_not_ge hr
    simp [positivePart, hr']

theorem positivePartSlice_nonneg (w : intervalDomainPoint → ℝ) :
    ∀ x, 0 ≤ positivePartSlice w x := by
  intro x
  exact positivePart_nonneg (w x)

theorem intervalDomainLift_positivePartSlice
    (w : intervalDomainPoint → ℝ) (y : ℝ) :
    intervalDomainLift (positivePartSlice w) y =
      positivePart (intervalDomainLift w y) := by
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · simp [intervalDomainLift, positivePartSlice, hy]
  · simp [intervalDomainLift, positivePart, hy]

theorem positivePart_lipschitz_abs (r s : ℝ) :
    |positivePart r - positivePart s| ≤ |r - s| := by
  simpa [positivePart] using
    (abs_max_sub_max_le_abs r s (0 : ℝ))

/-- Positive part applied time-slice-wise to a trajectory. -/
def positivePartTrajectory
    (w : ℝ → intervalDomainPoint → ℝ) :
    ℝ → intervalDomainPoint → ℝ :=
  fun t => positivePartSlice (w t)

theorem positivePartTrajectory_ball
    {T R : ℝ} {w : ℝ → intervalDomainPoint → ℝ}
    (hwb : ∀ t, 0 < t → t ≤ T → ∀ x, |w t x| ≤ R) :
    ∀ t, 0 < t → t ≤ T → ∀ x,
      |positivePartTrajectory w t x| ≤ R := by
  intro t ht htT x
  exact (abs_positivePart_le_abs (w t x)).trans (hwb t ht htT x)

theorem positivePartTrajectory_nonneg {T : ℝ}
    (w : ℝ → intervalDomainPoint → ℝ) :
    ∀ t, 0 < t → t ≤ T → ∀ x,
      0 ≤ positivePartTrajectory w t x := by
  intro t _ _ x
  exact positivePart_nonneg (w t x)

theorem positivePartTrajectory_continuous
    {T : ℝ} {w : ℝ → intervalDomainPoint → ℝ}
    (hwc : HasContinuousSlices T w) :
    HasContinuousSlices T (positivePartTrajectory w) := by
  intro t ht htT
  exact (hwc t ht htT).max continuous_const

theorem positivePartTrajectory_measurable
    {w : ℝ → intervalDomainPoint → ℝ}
    (hwm : HasJointMeasurability w) :
    HasJointMeasurability (positivePartTrajectory w) := by
  change Measurable (fun q : ℝ × ℝ =>
    intervalDomainLift (positivePartTrajectory w q.1) q.2)
  have hEq :
      (fun q : ℝ × ℝ =>
        intervalDomainLift (positivePartTrajectory w q.1) q.2)
        =
      fun q : ℝ × ℝ => positivePart (intervalDomainLift (w q.1) q.2) := by
    funext q
    exact intervalDomainLift_positivePartSlice (w q.1) q.2
  rw [hEq]
  simpa [positivePart] using hwm.max measurable_const

theorem positivePartTrajectory_diff
    {T d : ℝ} {u w : ℝ → intervalDomainPoint → ℝ}
    (hd : ∀ t, 0 < t → t ≤ T → ∀ x, |u t x - w t x| ≤ d) :
    ∀ t, 0 < t → t ≤ T → ∀ x,
      |positivePartTrajectory u t x
        - positivePartTrajectory w t x| ≤ d := by
  intro t ht htT x
  exact (positivePart_lipschitz_abs (u t x) (w t x)).trans
    (hd t ht htT x)

/-- The chemotaxis part of the faithful truncation is the ordinary flux of the
positive-part slice.  The analogous statement for the logistic part is false:
`truncatedLogisticLocal p r` retains the leading factor `r`, not `r⁺`. -/
theorem truncatedChemFluxLifted_eq_chemFluxLifted_positivePartSlice
    (p : CM2Params) (w : intervalDomainPoint → ℝ) :
    truncatedChemFluxLifted p w =
      Chemotaxis.IntervalGradientDuhamelMap.chemFluxLifted p
        (positivePartSlice w) := by
  funext y
  unfold truncatedChemFluxLifted
    Chemotaxis.IntervalGradientDuhamelMap.chemFluxLifted
  rw [intervalDomainLift_positivePartSlice]
  rfl

theorem truncatedConjugatePicardIter_zero_continuous
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (C : UniformConjugateMildExistenceCore p u₀) :
    HasContinuousSlices C.T (truncatedConjugatePicardIter p u₀ 0) := by
  have hLift_bound : ∀ y, |intervalDomainLift u₀ y| ≤ C.M0 := by
    intro y
    unfold intervalDomainLift
    split_ifs with hy
    · exact C.hbase_ball ⟨y, hy⟩
    · simpa using C.hM0.le
  intro t ht _htT
  simp only [truncatedConjugatePicardIter]
  exact
    (Chemotaxis.IntervalDuhamelIntegrability.intervalFullSemigroupOperator_continuous_of_bounded
      ht C.hM0.le hLift_bound C.hmeas_preserved.aestronglyMeasurable).comp
        continuous_subtype_val

theorem truncatedConjugatePicardIter_zero_measurable
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (C : UniformConjugateMildExistenceCore p u₀) :
    HasJointMeasurability (truncatedConjugatePicardIter p u₀ 0) := by
  have hSg_meas : Measurable (fun q : ℝ × ℝ =>
      intervalFullSemigroupOperator q.1 (intervalDomainLift u₀) q.2) :=
    Chemotaxis.IntervalMildPicardThreshold.intervalFullSemigroupOperator_joint_measurable_prime
      C.hmeas_preserved
  have hfield :
      (fun q : ℝ × ℝ =>
        intervalDomainLift (truncatedConjugatePicardIter p u₀ 0 q.1) q.2)
        =
      fun q : ℝ × ℝ =>
        if q.2 ∈ Set.Icc (0 : ℝ) 1 then
          intervalFullSemigroupOperator q.1 (intervalDomainLift u₀) q.2
        else 0 := by
    funext q
    by_cases hy : q.2 ∈ Set.Icc (0 : ℝ) 1
    · simp [truncatedConjugatePicardIter, intervalDomainLift, hy]
    · simp [intervalDomainLift, hy]
  change Measurable (fun q : ℝ × ℝ =>
    intervalDomainLift (truncatedConjugatePicardIter p u₀ 0 q.1) q.2)
  rw [hfield]
  exact Measurable.ite (measurableSet_Icc.preimage measurable_snd)
    hSg_meas measurable_const

/-- Combine the uniform scalar budget with an independent analytic certificate
for the faithful truncated map. -/
theorem uniformTruncatedConjugateMildExistenceCore_of_uniformCore
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (C : UniformConjugateMildExistenceCore p u₀)
    (A : UniformTruncatedConjugateMapCertificate p C) :
    UniformTruncatedConjugateMildExistenceCore p C where
  hbase_cont := truncatedConjugatePicardIter_zero_continuous C
  hmapsTo := A.hmapsTo
  hcont_preserved := A.hcont_preserved
  hcontr := A.hcontr
  hbase_diff := by
    intro t ht htT x
    have hiter0_ball :
        ∀ τ, 0 < τ → τ ≤ C.T → ∀ z,
          |truncatedConjugatePicardIter p u₀ 0 τ z| ≤ C.R := by
      intro τ hτ hτT z
      simpa [truncatedConjugatePicardIter, conjugatePicardIter]
        using C.hbase_picard_ball τ hτ hτT z
    have hiter1_le :
        |truncatedConjugatePicardIter p u₀ 1 t x| ≤ C.R := by
      simpa only [truncatedConjugatePicardIter] using
        A.hmapsTo (truncatedConjugatePicardIter p u₀ 0)
          hiter0_ball (truncatedConjugatePicardIter_zero_continuous C)
          t ht htT x
    have hiter0_le :
        |truncatedConjugatePicardIter p u₀ 0 t x| ≤ C.R :=
      hiter0_ball t ht htT x
    calc
      |truncatedConjugatePicardIter p u₀ 1 t x
          - truncatedConjugatePicardIter p u₀ 0 t x|
          ≤ |truncatedConjugatePicardIter p u₀ 1 t x|
            + |truncatedConjugatePicardIter p u₀ 0 t x| := abs_sub _ _
      _ ≤ C.R + C.R := add_le_add hiter1_le hiter0_le
      _ = 2 * C.R := by ring
      _ = C.C₀ := C.hC₀_eq.symm
  hbase_meas := truncatedConjugatePicardIter_zero_measurable C
  hmeas_preserved := A.hmeas_preserved






/-- Uniform family of analytic certificates for the faithful truncated map. -/
abbrev UniformTruncatedConjugateMapCertificateData
    (p : CM2Params) : Prop :=
  ∀ {M : ℝ}, 0 < M → ∀ {u₀ : intervalDomainPoint → ℝ},
    PositiveInitialDatum intervalDomain u₀ → (∀ x, |u₀ x| ≤ M) →
    ∀ C : UniformConjugateMildExistenceCore p u₀,
      UniformTruncatedConjugateMapCertificate p C

end Chemotaxis.Paper2.BFormPositiveDatumNegPart
