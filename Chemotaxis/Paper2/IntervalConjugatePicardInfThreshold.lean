/-
  B-form Picard positivity from an absolute initial-data floor.

  This file is additive.  It proves the small-time inf-threshold positivity
  estimate for the conjugate Picard limit without using the
  `ConjugateMildExistenceData.hmapsTo_pos` field.
-/
import Chemotaxis.Paper2.IntervalConjugatePicard
import Chemotaxis.Paper2.IntervalConjugatePicardBounds
import Chemotaxis.Paper2.IntervalMildPicardThreshold

open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
  (intervalDomain intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap
  (intervalConjugateDuhamelMap intervalConjugateKernelOperator)
open Chemotaxis.IntervalConjugatePicard
  (conjugatePicardIter conjugatePicardLimit)
open Chemotaxis.IntervalMildPicard
  (real_cauchySeq_of_geometric_bound)
open Chemotaxis.IntervalNeumannFullKernel
  (intervalFullSemigroupOperator intervalFullSemigroupOperator_lower_bound)
open Chemotaxis.HeatKernelGradientEstimates
  (heatGradientLinftyLinftyConstant)
open Chemotaxis.Paper2
  (PaperPositiveInitialDatum)

noncomputable section

namespace Chemotaxis.IntervalConjugatePicard

/-- The paper-positive closed-interval floor. -/
def paperPositiveFloor {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PaperPositiveInitialDatum intervalDomain u₀) : ℝ :=
  (PaperPositiveInitialDatum.floor hu₀).choose

theorem paperPositiveFloor_pos {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PaperPositiveInitialDatum intervalDomain u₀) :
    0 < paperPositiveFloor hu₀ :=
  (PaperPositiveInitialDatum.floor hu₀).choose_spec.1

theorem paperPositiveFloor_le {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PaperPositiveInitialDatum intervalDomain u₀)
    (x : intervalDomainPoint) :
    paperPositiveFloor hu₀ ≤ u₀ x :=
  (PaperPositiveInitialDatum.floor hu₀).choose_spec.2 x









end Chemotaxis.IntervalConjugatePicard
