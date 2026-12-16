import Chemotaxis.Paper1.WholeLineWeightedRegularityGeneratorForcingNatural
import Chemotaxis.Paper1.WholeLineWeightedRegularityPositiveWindowForcing

open Chemotaxis.Paper1

open Filter MeasureTheory Set Topology

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Natural exact-weight continuity of the physical generator forcing

This file packages the physical generator forcing itself as a clamped
`WholeLineRealL2` trajectory on a compact positive-time window.  The
continuity input is scalar strong `L²` convergence at the same exponential
weight; no stronger exponential weight and no pointwise spatial dominator
are used.
-/

/-- Clamp a time-dependent family to a fixed closed interval. -/
def positiveWindowClamp {E : Type*} {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → E) (s : ℝ) : E :=
  f (Set.projIcc a b hab s)

/-- The physical generator forcing, clamped in time to a closed positive
window and realized canonically in `L²(ℝ)`. -/
def weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
    (p : CMParams) (eta c : ℝ)
    (u v : ℝ → ℝ → ℝ) (U V : ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b) : ℝ → WholeLineRealL2 :=
  wholeLineRealL2PositiveWindowTrajectory hab
    (weightedGeneratorForcing p eta
      (coMovingPath c u) (coMovingPath c v) U V)

/-- The natural clamped trajectory represents the physical forcing almost
everywhere at every time in the physical window. -/
theorem weightedGeneratorForcingNaturalPositiveWindowL2Trajectory_coe_ae
    (p : CMParams) (eta c : ℝ)
    (u v : ℝ → ℝ → ℝ) (U V : ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b)
    (hF_meas : ∀ q ∈ Set.Icc a b,
      AEStronglyMeasurable
        (weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V q) volume)
    (hF_sq : ∀ q ∈ Set.Icc a b,
      Integrable (fun x : ℝ =>
        weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V q x ^ 2) volume)
    {q : ℝ} (hq : q ∈ Set.Icc a b) :
    (((weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
          p eta c u v U V hab q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V q) := by
  exact wholeLineRealL2PositiveWindowTrajectory_coe_ae_of_mem
    hab hF_meas hF_sq hq



/-! ## Resolver continuity at the exact weight -/



/-! ## Exact-weight forcing continuity from `H⁰/H¹` trajectories -/



/-! ## Physical positive-window closure -/



section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
