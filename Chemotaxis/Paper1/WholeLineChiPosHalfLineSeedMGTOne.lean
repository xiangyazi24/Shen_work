import Chemotaxis.Paper1.WholeLineChiPosHalfLineSuccessor
import Chemotaxis.Paper1.WholeLineWeightedRegularityPlateauSeedNatural

open Chemotaxis.Paper1

open Filter Real Set Topology

noncomputable section

namespace Chemotaxis.Paper1

/-!
# A direct half-line seed when `1 < m`

For a genuinely degenerate mobility, a sufficiently small constant is a
strict floor subsolution even after the missing-kernel tail is included.  We
start that floor at a small positive time, keep it through a fixed compact
boundary point using positivity and weighted compact convergence, and combine
it with the eventual `MChi` upper bound.  This avoids the lower-plateau
construction, and in particular does not use `χ < 1 / 2`.
-/


/-- At every nonnegative physical time, the canonical co-moving slice retains
the one-sided positive floor of the datum. -/
theorem wholeLineCauchyGlobal_coMoving_strictlyPositiveAtLeft
    (p : CMParams) (hceiling : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1) (c : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    StrictlyPositiveAtLeft
      (coMovingPath c (wholeLineCauchyGlobalU p u₀) t) := by
  let n := wholeLineCauchyGlobalIndex p u₀ t
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let z : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨q, wholeLineCauchyGlobalLocalTime_nonneg p u₀ ht,
      (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht).le⟩
  have hsegment : StrictlyPositiveAtLeft
      (wholeLineCauchyGlobalSegment p u₀ n z).1 :=
    (wholeLineCauchyGlobalDatum_segment_pos_and_left_of_posAtBot
      p hceiling u₀ hu₀ hleft n).2.2 z
  have heq : ∀ x,
      wholeLineCauchyGlobalU p u₀ t x =
        (wholeLineCauchyGlobalSegment p u₀ n z).1 x := by
    intro x
    have h := congrArg (fun w : WholeLineBUC => w.1 x)
      (wholeLineCauchyGlobalBUC_eq_segment p u₀ ht)
    simpa [wholeLineCauchyGlobalU, n, q, z] using h
  rcases hsegment with ⟨d, hd, hdevent⟩
  refine ⟨d, hd, ?_⟩
  have hshift :=
    (tendsto_atBot_add_const_right atBot (c * t) tendsto_id).eventually
      hdevent
  filter_upwards [hshift] with x hx
  simpa [coMovingPath, heq (x + c * t)] using hx


section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
