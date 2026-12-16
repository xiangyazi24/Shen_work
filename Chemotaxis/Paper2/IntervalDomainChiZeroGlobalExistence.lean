/-
  Chemotaxis/Paper2/IntervalDomainChiZeroGlobalExistence.lean

  Route-facing chi-zero headline alias for the current preferred tower/cone
  proof.

  No `sorry`/`admit`/custom `axiom`.
-/
import Chemotaxis.Paper2.IntervalPicardTowerBounds

open Chemotaxis.IntervalDomain (intervalDomain)
open Chemotaxis.Paper2

noncomputable section

namespace Chemotaxis.Paper2.ConeQuantTransfer


end Chemotaxis.Paper2.ConeQuantTransfer

namespace Chemotaxis.Paper2

/-- Public statement-layer name for the current chi-zero interval-domain
headline.

Scope: `intervalDomain`, chi-zero, strict logistic regime `0 < a`, `0 < b`,
and `1 <= alpha`, `1 <= gamma`. This is not the general chi-nonpositive
Paper2 theorem.
Implied by
`Chemotaxis.Paper2.IntervalChiNegTruncatedExistence.paper2_chiNonpos_of_positive_logistic` .
-/
theorem paper2_theorem_1_1_intervalDomain_chiZero_strictLogistic
    (p : CM2Params) (hchi0 : p.χ₀ = 0) (ha : 0 < p.a) (hb : 0 < p.b)
    (halpha : 1 ≤ p.α) (hgamma : 1 ≤ p.γ) :
    Theorem_1_1 intervalDomain p :=
  Chemotaxis.IntervalPicardTowerBounds.from_cone_construction
    p hchi0 ha hb halpha hgamma


end Chemotaxis.Paper2
