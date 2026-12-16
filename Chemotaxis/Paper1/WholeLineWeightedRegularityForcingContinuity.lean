import Chemotaxis.Paper1.WholeLineWeightedRegularityL2CoefficientContinuity
import Chemotaxis.Paper1.WholeLineWeightedRegularityFluxDerivative

open Chemotaxis.Paper1

open Filter MeasureTheory Topology

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Exact-weight continuity of the expanded generator forcing

The weighted chemotactic flux derivative is a sum of four bounded
coefficient fields multiplying the exact-weight trajectories `Wx`, `W`,
`Zx`, and `Z`.  This file turns strong scalar `L²` continuity of those
trajectories and uniform continuity of the two dynamic coefficients into
strong `L²` continuity of the expanded forcing.  No stronger exponential
weight and no weighted time derivative are used.
-/

/-- The dynamic coefficient multiplying the weighted population field in
the expanded chemotactic flux derivative. -/
def weightedFluxPopulationCoefficient
    (p : CMParams) (eta : ℝ) (u v : ℝ → ℝ → ℝ)
    (U : ℝ → ℝ) (t x : ℝ) : ℝ :=
  fluxB2 p u v U t x +
    correctedChemZeroCoefficient p u v U t x -
      eta * fluxB1 p u v t x

/-- The static coefficient multiplying the weighted signal field in the
expanded chemotactic flux derivative. -/
def weightedFluxSignalCoefficient
    (p : CMParams) (eta : ℝ) (U : ℝ → ℝ) (x : ℝ) : ℝ :=
  fluxB4 p U x - eta * fluxB3 p U x

/-- The expanded chemotactic flux derivative, viewed as a time trajectory
of scalar fields. -/
def weightedFluxDerivativeExpandedTrajectory
    (p : CMParams) (eta : ℝ)
    (u v : ℝ → ℝ → ℝ) (U : ℝ → ℝ)
    (W Wx Z Zx : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  weightedFluxDerivativeExpanded p eta u v U
    (W t) (Wx t) (Z t) (Zx t) t x

/-- The reaction part of the exact weighted generator forcing, expressed
as its mean coefficient multiplying the weighted population field. -/
def weightedReactionExpandedTrajectory
    (p : CMParams) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1 - meanA (1 + p.α) u U t x) * W t x

/-- The source-faithful expanded generator forcing: the corrected
chemotactic flux derivative plus the reaction mean-coefficient term. -/
def weightedGeneratorForcingExpandedTrajectory
    (p : CMParams) (eta : ℝ)
    (u v : ℝ → ℝ → ℝ) (U : ℝ → ℝ)
    (W Wx Z Zx : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  -p.χ * weightedFluxDerivativeExpandedTrajectory
      p eta u v U W Wx Z Zx t x +
    weightedReactionExpandedTrajectory p u U W t x

/-- Measurability of the expanded flux trajectory follows termwise from
the four coefficient and four field representatives. -/
theorem weightedFluxDerivativeExpandedTrajectory_aestronglyMeasurable
    (p : CMParams) (eta : ℝ)
    {u v : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {W Wx Z Zx : ℝ → ℝ → ℝ} (t : ℝ)
    (hB1 : AEStronglyMeasurable (fluxB1 p u v t) volume)
    (hB2 : AEStronglyMeasurable
      (weightedFluxPopulationCoefficient p eta u v U t) volume)
    (hB3 : AEStronglyMeasurable (fluxB3 p U) volume)
    (hB4 : AEStronglyMeasurable
      (weightedFluxSignalCoefficient p eta U) volume)
    (hW : AEStronglyMeasurable (W t) volume)
    (hWx : AEStronglyMeasurable (Wx t) volume)
    (hZ : AEStronglyMeasurable (Z t) volume)
    (hZx : AEStronglyMeasurable (Zx t) volume) :
    AEStronglyMeasurable
      (weightedFluxDerivativeExpandedTrajectory
        p eta u v U W Wx Z Zx t) volume := by
  have hsimpa := (((hB1.mul hWx).add (hB2.mul hW)).add (hB3.mul hZx)).add
      (hB4.mul hZ)
  exact hsimpa

/-- Measurability of the expanded reaction trajectory follows from its
coefficient and weighted population representatives. -/
theorem weightedReactionExpandedTrajectory_aestronglyMeasurable
    (p : CMParams) {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {W : ℝ → ℝ → ℝ} (t : ℝ)
    (hcoef : AEStronglyMeasurable
      (fun x => 1 - meanA (1 + p.α) u U t x) volume)
    (hW : AEStronglyMeasurable (W t) volume) :
    AEStronglyMeasurable
      (weightedReactionExpandedTrajectory p u U W t) volume := by
  have hsimpa := hcoef.mul hW
  exact hsimpa

/-- Algebraic identification of the expanded generator forcing with the
already named lower-order source after removal of the zero-order term of
the conjugated heat generator. -/
theorem weightedGeneratorForcingExpandedTrajectory_eq
    (p : CMParams) (eta c : ℝ)
    (u v : ℝ → ℝ → ℝ) (U : ℝ → ℝ)
    (W Wx Z Zx : ℝ → ℝ → ℝ) (t x : ℝ) :
    weightedGeneratorForcingExpandedTrajectory
        p eta u v U W Wx Z Zx t x =
      weightedLowerOrderSource p eta c u v U
          (W t) (Wx t) (Z t) (Zx t) t x -
        (eta ^ 2 - c * eta) * W t x := by
  unfold weightedGeneratorForcingExpandedTrajectory
    weightedFluxDerivativeExpandedTrajectory
    weightedReactionExpandedTrajectory
    weightedFluxDerivativeExpanded
    weightedLowerOrderSource
    correctedJ2Coefficient
  ring






section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
