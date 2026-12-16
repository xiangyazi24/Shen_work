import Chemotaxis.Paper3.IntervalDomainPersistenceLinearPart2
import Chemotaxis.Paper3.IntervalDomainPersistenceSlopeBound
import Chemotaxis.Paper3.IntervalDomainPersistenceVCobounds

open Chemotaxis.Paper2

open Filter Topology
open Chemotaxis.IntervalDomain

namespace Chemotaxis.Paper3

noncomputable section

/-- Part2 liminf persistence after discharging the generic slope-boundedness
and `v`-coboundedness side inputs from a positive global bounded solution.

The only remaining analytic input is the actual-linear spatial-minimum Dini
inequality itself. -/
theorem intervalDomain_part2_liminfUV_of_actualLinearDini_hypotheses
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {T0 : ℝ}
    (ha : 0 < p.a) (hb : 0 < p.b) (hχ0 : 0 < p.χ₀)
    (hm : p.m = 1) (hβ : 1 ≤ p.β)
    (hχ : p.χ₀ < p.a / (p.μ * Theta_beta (p.β - 1)))
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hD : ActualLinearSpatialMinimumDini p u)
    (hT0 : 0 < T0) :
    theorem21Part2LowerU p ≤ liminfInfValue intervalDomain u ∧
      p.ν / p.μ * theorem21Part2LowerU p ^ p.γ ≤
        liminfInfValue intervalDomain v :=
  intervalDomain_part2_liminfUV_of_actualLinearDini
    ha hb hχ0 hm hβ hχ hsol hD
    (intervalDomainSpatialMin_slope_isBoundedUnder_of_positiveGlobalBoundedSolution
      hsol)
    hT0
    (intervalDomain_infValue_v_isCoboundedUnder_of_positiveGlobalBoundedSolution
      hsol)


end

end Chemotaxis.Paper3
