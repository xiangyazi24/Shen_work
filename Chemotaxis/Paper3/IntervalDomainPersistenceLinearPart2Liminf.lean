import Chemotaxis.Paper3.IntervalDomainPersistenceLinearDiniBounds
import Chemotaxis.Paper3.IntervalDomainPersistenceLinearPart2Hypotheses

open Chemotaxis.Paper2

open Filter Topology
open Chemotaxis.IntervalDomain

namespace Chemotaxis.Paper3

noncomputable section

theorem intervalDomain_part2_liminfUV
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {T0 : ℝ}
    (ha : 0 < p.a) (hb : 0 < p.b) (hχ0 : 0 < p.χ₀)
    (hm : p.m = 1) (hβ : 1 ≤ p.β)
    (hχ : p.χ₀ < p.a / (p.μ * Theta_beta (p.β - 1)))
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hT0 : 0 < T0) :
    theorem21Part2LowerU p ≤ liminfInfValue intervalDomain u ∧
      p.ν / p.μ * theorem21Part2LowerU p ^ p.γ ≤
        liminfInfValue intervalDomain v := by
  have hD : ActualLinearSpatialMinimumDini p u :=
    intervalDomain_actualLinearSpatialMinimumDini_of_positiveGlobalBoundedSolution
      (le_of_lt hχ0) hβ hsol
  exact intervalDomain_part2_liminfUV_of_actualLinearDini_hypotheses
    ha hb hχ0 hm hβ hχ hsol hD hT0


end

end Chemotaxis.Paper3
