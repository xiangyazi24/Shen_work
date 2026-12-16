import Chemotaxis.Paper1.WholeLineWeightedRegularityCoMovingComparisonNatural
import Chemotaxis.Paper1.WholeLineWeightedRegularityLeftTailBarrierNatural

open Chemotaxis.Paper1

open Filter Topology Set

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Concrete inputs for the dynamic lower-plateau comparison

The canonical restart supplies all classical parabolic regularity internally.
The final theorem pairs its exact evolution equation with the committed
stationary lower-plateau subsolution away from the `C¹` splice.
-/


/-- Every spatial slice of a positive-time canonical restart is `C²`. -/
theorem wholeLineCauchyGlobal_coMovingRestart_contDiff_two
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (c t₀ : ℝ) {t : ℝ} (ht : 0 < t₀ + t) :
    ContDiff ℝ 2 (fun x =>
      wholeLineCauchyGlobalU p u₀ (t₀ + t)
        (x + c * (t₀ + t))) := by
  exact wholeLineCauchyGlobalU_coMoving_contDiff_two_positive
            p hregime u₀ hu₀ (c := c) ht



end Chemotaxis.Paper1

