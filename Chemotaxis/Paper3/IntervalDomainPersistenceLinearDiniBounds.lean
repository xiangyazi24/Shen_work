import Chemotaxis.Paper3.IntervalDomainPersistenceLinearDini
import Chemotaxis.Paper3.IntervalDomainPersistenceActualLinearCompactFamily
import Chemotaxis.Paper3.IntervalDomainPersistenceActualLinearRightDeriv
import Chemotaxis.Paper3.IntervalDomainPersistenceActualLinearTimeContinuity
import Chemotaxis.Paper3.IntervalDomainPersistenceActualLinearNearArgmin
import Chemotaxis.Paper3.IntervalDomainPersistenceSlopeBound
import Chemotaxis.Paper3.IntervalDomainPersistenceSlopeCobound

open Chemotaxis.Paper2

open Filter Topology
open Chemotaxis.IntervalDomain

namespace Chemotaxis.Paper3

noncomputable section

theorem intervalDomain_actualLinearSpatialMinimumDini_of_positiveGlobalBoundedSolution
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hχ0 : 0 ≤ p.χ₀) (hβ : 1 ≤ p.β)
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v) :
    ActualLinearSpatialMinimumDini p u :=
  ActualLinearSpatialMinimumDini.of_Danskin
    (intervalDomain_actualLinear_compactMinFamily (p := p) (v := v) hsol)
    (intervalDomain_actualLinear_uniformRightDerivLower hsol)
    (intervalDomain_actualLinear_uniformTimeContinuity hsol)
    (intervalDomain_actualLinear_nearArgmin_ft_lower hχ0 hβ hsol)
    (intervalDomainSpatialMin_slope_isCoboundedUnder_of_positiveGlobalBoundedSolution
      hsol)
    (intervalDomainSpatialMin_slope_isBoundedUnder_of_positiveGlobalBoundedSolution
      hsol)

end

end Chemotaxis.Paper3
