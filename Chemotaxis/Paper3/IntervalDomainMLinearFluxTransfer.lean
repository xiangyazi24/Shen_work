import Chemotaxis.Paper2.IntervalDomainMCriticalLpSeed
import Chemotaxis.Paper3.IntervalDomainLinearizationAtUnitExponent
import Chemotaxis.Paper3.IntervalDomainPersistenceGeneralMPart3

open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2

namespace Chemotaxis.Paper3

noncomputable section

/-- A faithful `intervalDomainM` solution in the `m = 1` branch can be read as
a solution of the legacy linear-flux domain.  All non-PDE fields of the two
domain records are definitionally identical. -/
theorem positiveGlobalBoundedSolution_intervalDomain_of_M_m_one
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : p.m = 1)
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    PositiveGlobalBoundedSolution intervalDomain p u v := by
  rcases hsol with ⟨hglobal, hbdd, hposInside⟩
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    have hM := hglobal T hT
    exact Chemotaxis.Paper2.IntervalDomainM.classicalSolution_intervalDomain_of_m_eq_one
      hm hM
  · exact hbdd
  · intro t x ht hx
    exact hposInside t x ht hx

end

end Chemotaxis.Paper3
