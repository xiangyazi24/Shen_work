import Chemotaxis.Paper2.IntervalBFormTruncatedPicard
import Chemotaxis.Paper2.IntervalConjugatePicard

open Chemotaxis.Paper2

open Filter Topology Set
open Chemotaxis.IntervalDomain
  (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel
  (intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap
  (IntervalConjugateMildSolution intervalConjugateDuhamelMap
   intervalConjugateKernelOperator)
open Chemotaxis.IntervalConjugatePicard (conjugatePicardLimit)
open Chemotaxis.IntervalGradientDuhamelMap
  (chemFluxLifted logisticLifted)
open Chemotaxis.IntervalDomainExistence
  (intervalLogisticSource)
open Chemotaxis.IntervalMildPicard

noncomputable section

namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart

/-- A nonnegative interval slice has a nonnegative zero extension. -/
lemma intervalDomainLift_nonneg_of_slice_nonneg
    {w : intervalDomainPoint → ℝ} (hw : ∀ x : intervalDomainPoint, 0 ≤ w x) :
    ∀ y : ℝ, 0 ≤ intervalDomainLift w y := by
  intro y
  unfold intervalDomainLift
  split_ifs with hy
  · exact hw ⟨y, hy⟩
  · exact le_rfl

/-- On nonnegative slices, the faithful truncated flux is the original flux. -/
theorem truncatedChemFluxLifted_eq_chemFluxLifted_of_nonneg
    (p : CM2Params) {w : intervalDomainPoint → ℝ}
    (hw : ∀ x : intervalDomainPoint, 0 ≤ w x) :
    truncatedChemFluxLifted p w = chemFluxLifted p w := by
  have hpositivePart : (fun x : intervalDomainPoint => positivePart (w x)) = w := by
    funext x
    exact positivePart_eq_self_of_nonneg (hw x)
  funext y
  have hy_nonneg : 0 ≤ intervalDomainLift w y :=
    intervalDomainLift_nonneg_of_slice_nonneg hw y
  -- `simp only` avoids unfolding `positivePart` inside the resolver argument
  -- `fun x => positivePart (w x)`, so `hpositivePart` can still rewrite it to `w`
  -- (full `simp` rewrites it to `max (w ·) 0` first and the match is lost).
  simp only [truncatedChemFluxLifted, chemFluxLifted, hpositivePart,
    positivePart_eq_self_of_nonneg hy_nonneg]

/-- On nonnegative slices, the truncated logistic source is the original source. -/
theorem truncatedLogisticLifted_eq_logisticLifted_of_nonneg
    (p : CM2Params) {w : intervalDomainPoint → ℝ}
    (hw : ∀ x : intervalDomainPoint, 0 ≤ w x) :
    truncatedLogisticLifted p w = logisticLifted p w := by
  funext y
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · have hwy : 0 ≤ w ⟨y, hy⟩ := hw ⟨y, hy⟩
    simp [truncatedLogisticLifted, truncatedLogisticLocal, logisticLifted,
      intervalLogisticSource, intervalDomainLift, hy,
      positivePart_eq_self_of_nonneg hwy]
  · simp [truncatedLogisticLifted, truncatedLogisticLocal, logisticLifted,
      intervalDomainLift, hy]

/-- If a trajectory is pointwise nonnegative, the faithful truncated B-form map
agrees with the full B-form map at that trajectory. -/
theorem truncatedConjugateDuhamelMap_eq_intervalConjugateDuhamelMap_of_nonneg
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ)
    {u : ℝ → intervalDomainPoint → ℝ}
    (hu : ∀ t : ℝ, ∀ x : intervalDomainPoint, 0 ≤ u t x) :
    ∀ t x,
      truncatedConjugateDuhamelMap p u₀ u t x
        = intervalConjugateDuhamelMap p u₀ u t x := by
  intro t x
  have hflux :
      (fun s : ℝ =>
        intervalConjugateKernelOperator (t - s)
          (truncatedChemFluxLifted p (u s)) x.1)
        =
      fun s : ℝ =>
        intervalConjugateKernelOperator (t - s)
          (chemFluxLifted p (u s)) x.1 := by
    funext s
    rw [truncatedChemFluxLifted_eq_chemFluxLifted_of_nonneg
      (p := p) (w := u s) (hu s)]
  have hlog :
      (fun s : ℝ =>
        intervalFullSemigroupOperator (t - s)
          (truncatedLogisticLifted p (u s)) x.1)
        =
      fun s : ℝ =>
        intervalFullSemigroupOperator (t - s)
          (logisticLifted p (u s)) x.1 := by
    funext s
    rw [truncatedLogisticLifted_eq_logisticLifted_of_nonneg
      (p := p) (w := u s) (hu s)]
  unfold truncatedConjugateDuhamelMap intervalConjugateDuhamelMap
  rw [hflux, hlog]


/-- The truncated Picard limit is globally nonnegative when it is nonnegative
on its active time window, since it is zero outside that window. -/
lemma truncatedConjugatePicardLimit_nonneg_global
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    {DT : TruncatedConjugateMildExistenceData p u₀}
    (htrunc :
      ∀ t, 0 < t → t ≤ DT.T → ∀ x : intervalDomainPoint,
        0 ≤ truncatedConjugatePicardLimit p u₀ DT.T t x) :
    ∀ t : ℝ, ∀ x : intervalDomainPoint,
      0 ≤ truncatedConjugatePicardLimit p u₀ DT.T t x := by
  intro t x
  by_cases ht : 0 < t ∧ t ≤ DT.T
  · exact htrunc t ht.1 ht.2 x
  · simp [truncatedConjugatePicardLimit, ht]


end Chemotaxis.Paper2.BFormPositiveDatumNegPart
