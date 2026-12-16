import Chemotaxis.Paper1.WholeLineMaximalBUCConstruction
import Chemotaxis.Paper1.WholeLineChiLargeMaximalLocalMoment
import Chemotaxis.Paper1.WholeLineChiLargeLocalMomentContinuation

/-!
# Unconditional closure of Paper 1 Proposition 1.1

The whole-line maximal BUC construction supplies continuation for every
parameter tuple.  In the residual large-critical window, the nonnegative
local-moment energy estimate supplies Stage 1.  These are exactly the two
components of `WholeLineLargeChiCriticalContinuationBootstrap`.
-/

noncomputable section

namespace Chemotaxis.Paper1

/-- The residual continuation/bootstrap hypothesis is fully discharged. -/
theorem wholeLineLargeChiCriticalContinuationBootstrap :
    WholeLineLargeChiCriticalContinuationBootstrap := by
  intro p _hwindow hχ hcritical
  exact ⟨wholeLineMaximalBUCImport_constructed p,
    wholeLineLargeChiCriticalLocalMomentConstruction_nonnegative
      p (zero_le_one.trans hχ) hcritical⟩

/-- Paper 1 Proposition 1.1, with no residual hypotheses and for the entire
committed parameter range. -/
theorem paper1_Proposition_1_1_quotient_threshold : Proposition_1_1 :=
  paper1_Proposition_1_1_of_largeChi_continuationBootstrap
    wholeLineLargeChiCriticalContinuationBootstrap

section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
