import Chemotaxis.Paper1.WholeLineWeightedRegularityForcingContinuity
import Chemotaxis.Paper1.WholeLineWeightedRegularityForcingTrajectory

open Chemotaxis.Paper1

open Filter MeasureTheory Topology

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Canonical exact-weight `L²` trajectory of the generator forcing

The expanded forcing already comes with scalar exact-weight strong `L²`
continuity.  This file packages its square-integrable representatives into
the canonical `WholeLineRealL2` section and records the representative,
norm, and continuity interfaces.  It also identifies the expanded
representative with the physical generator forcing on every classical
positive-time slice.
-/






/-- On a classical positive-time slice, the expanded exact-weight forcing
with the actual weighted population and signal fields agrees pointwise with
the physical generator forcing. -/
theorem weightedGeneratorForcingExpandedTrajectory_eq_generatorForcing
    (p : CMParams) {T eta c t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu : 0 ≤ coMovingPath c u t x)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    weightedGeneratorForcingExpandedTrajectory p eta
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation eta (coMovingPath c u) U)
        (weightedPopulationX eta (coMovingPath c u) U)
        (weightedSignal eta (coMovingPath c v) V)
        (weightedSignalX eta (coMovingPath c v) V) t x =
      weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V t x := by
  calc
    weightedGeneratorForcingExpandedTrajectory p eta
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation eta (coMovingPath c u) U)
        (weightedPopulationX eta (coMovingPath c u) U)
        (weightedSignal eta (coMovingPath c v) V)
        (weightedSignalX eta (coMovingPath c v) V) t x =
      weightedLowerOrderSource p eta c
          (coMovingPath c u) (coMovingPath c v) U
          (weightedPopulation eta (coMovingPath c u) U t)
          (weightedPopulationX eta (coMovingPath c u) U t)
          (weightedSignal eta (coMovingPath c v) V t)
          (weightedSignalX eta (coMovingPath c v) V t) t x -
        (eta ^ 2 - c * eta) *
          weightedPopulation eta (coMovingPath c u) U t x :=
      weightedGeneratorForcingExpandedTrajectory_eq
        p eta c (coMovingPath c u) (coMovingPath c v) U
          (weightedPopulation eta (coMovingPath c u) U)
          (weightedPopulationX eta (coMovingPath c u) U)
          (weightedSignal eta (coMovingPath c v) V)
          (weightedSignalX eta (coMovingPath c v) V) t x
    _ = weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V t x :=
      weightedLowerOrderSource_sub_growth_eq_generatorForcing
        p hsol ht0 htT hTW hu (hTW.U_pos x).le
          hu1 hv2 hU1 hV2

/-- Function-valued form of the classical pointwise identification. -/
theorem weightedGeneratorForcingExpandedTrajectory_fun_eq_generatorForcing
    (p : CMParams) {T eta c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu : ∀ x, 0 ≤ coMovingPath c u t x)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    weightedGeneratorForcingExpandedTrajectory p eta
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation eta (coMovingPath c u) U)
        (weightedPopulationX eta (coMovingPath c u) U)
        (weightedSignal eta (coMovingPath c v) V)
        (weightedSignalX eta (coMovingPath c v) V) t =
      weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V t := by
  funext x
  exact weightedGeneratorForcingExpandedTrajectory_eq_generatorForcing
    p hsol ht0 htT hTW (hu x) hu1 hv2 hU1 hV2


section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
