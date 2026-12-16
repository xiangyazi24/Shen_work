import Chemotaxis.Paper1.WholeLineWeightedRegularityForcingL2Trajectory
import Chemotaxis.Paper1.WholeLineWeightedRegularityTimeClosure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Filter MeasureTheory Set Topology

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Exact-weight forcing trajectories on positive time windows

The physical solution is only available on its positive classical interval.
For a compact positive-time window, the construction below clamps time to the
window before taking the canonical `L²(ℝ)` realization.  Consequently no
measurability, square-integrability, or continuity premise is imposed at
negative times or past the classical horizon.
-/

/-- The canonical whole-line `L²` realization of a scalar trajectory after
clamping time to a closed window. -/
def wholeLineRealL2PositiveWindowTrajectory
    {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ → ℝ) (s : ℝ) : WholeLineRealL2 :=
  wholeLineRealL2Total (g (Set.projIcc a b hab s))

/-- The clamped canonical trajectory represents the scalar field at the
clamped time.  The hypotheses are required only on the closed window. -/
theorem wholeLineRealL2PositiveWindowTrajectory_coe_ae
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ → ℝ}
    (hg_meas : ∀ q ∈ Set.Icc a b,
      AEStronglyMeasurable (g q) volume)
    (hg_sq : ∀ q ∈ Set.Icc a b,
      Integrable (fun x : ℝ => g q x ^ 2) volume)
    (s : ℝ) :
    (((wholeLineRealL2PositiveWindowTrajectory hab g s : WholeLineRealL2) :
        ℝ → ℝ) =ᵐ[volume]
      g (Set.projIcc a b hab s)) := by
  exact wholeLineRealL2Total_coe_ae _
    (hg_meas _ (Set.projIcc a b hab s).2)
    (hg_sq _ (Set.projIcc a b hab s).2)

/-- On the physical window the time clamp is the identity. -/
theorem wholeLineRealL2PositiveWindowTrajectory_coe_ae_of_mem
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ → ℝ}
    (hg_meas : ∀ q ∈ Set.Icc a b,
      AEStronglyMeasurable (g q) volume)
    (hg_sq : ∀ q ∈ Set.Icc a b,
      Integrable (fun x : ℝ => g q x ^ 2) volume)
    {s : ℝ} (hs : s ∈ Set.Icc a b) :
    (((wholeLineRealL2PositiveWindowTrajectory hab g s : WholeLineRealL2) :
        ℝ → ℝ) =ᵐ[volume] g s) := by
  simpa only [Set.projIcc_of_mem hab hs] using
    wholeLineRealL2PositiveWindowTrajectory_coe_ae
      hab hg_meas hg_sq s








section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
