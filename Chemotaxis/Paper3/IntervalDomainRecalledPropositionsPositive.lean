import Chemotaxis.Paper2.IntervalDomainTheorem12PositiveCriticalAllExponents
import Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBoundsAndExistence
import Chemotaxis.Paper3.PersistenceAndStabilityCriteria

/-!
# Concrete recalled Paper 2 boundedness results in Paper 3

Paper 3 recalls the global boundedness results of Paper 2 as Propositions 1.3
and 1.4.  This file connects the actual one-dimensional continuation
constructions to those recalled conclusions.  No theorem-shaped existence or
boundedness package is assumed.
-/

namespace Chemotaxis.Paper3

open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedBoundedness
open Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedContinuation
open Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds

noncomputable section



/-- The positive-sensitivity part of recalled Proposition 1.4 is fully
holds on the physical interval.  The two allowed reaction regimes
both imply the guard used by the all-exponent positive-critical continuation
theorem. -/
theorem intervalDomain_Proposition_1_4_positiveCritical
    (p : CM2Params) (hchi : 0 < p.χ₀) :
    Proposition_1_4 intervalDomain p := by
  intro hm hbeta hab hthreshold u₀ hu₀
  have hguard : p.a = 0 ∨ 0 < p.b := by
    rcases hab with hab0 | habp
    · exact Or.inl hab0.1
    · exact Or.inr habp.2
  exact positiveCriticalGlobalSolution_allExponents
    p hguard hbeta hm hchi hthreshold u₀ hu₀


end

end Chemotaxis.Paper3
