import Chemotaxis.Paper1.WholeLineWeightedRegularityMild

open Chemotaxis.Paper1

open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal

noncomputable section

namespace Chemotaxis.Paper1

/-- Picard iterates of the canonical globally truncated BUC mild map,
started from an arbitrary reference trajectory (in the application, the
translated traveling-wave trajectory). -/
def wholeLineCauchyBUCMildPicardFrom
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (W : WholeLineBUCTrajectory T) (n : ℕ) :
    WholeLineBUCTrajectory T :=
  (wholeLineCauchyBUCMildMap p hM hT u₀)^[n] W


theorem wholeLineCauchyBUCMildPicardFrom_succ
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (W : WholeLineBUCTrajectory T) (n : ℕ) :
    wholeLineCauchyBUCMildPicardFrom p hM hT u₀ W (n + 1) =
      wholeLineCauchyBUCMildMap p hM hT u₀
        (wholeLineCauchyBUCMildPicardFrom p hM hT u₀ W n) := by
  simp [wholeLineCauchyBUCMildPicardFrom, Function.iterate_succ_apply']





end Chemotaxis.Paper1
