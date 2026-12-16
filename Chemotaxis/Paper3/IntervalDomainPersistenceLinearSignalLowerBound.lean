import Chemotaxis.Paper3.IntervalDomainPersistenceLinearDini
import Chemotaxis.Paper3.IntervalDomainPersistenceLiminfUV
import Chemotaxis.Paper3.IntervalDomainTheorem21Part1

open Chemotaxis.Paper2

open Filter Topology
open Chemotaxis.IntervalDomain

namespace Chemotaxis.Paper3

noncomputable section

theorem intervalDomain_liminf_v_ge_of_eventually_u_lower
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {δ : ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hδ : 0 < δ)
    (hcv : IsCoboundedUnder GE.ge atTop
      (fun t => intervalDomain.infValue (v t)))
    (hu : ∀ᶠ t in atTop, ∀ x : intervalDomain.Point, δ ≤ u t x) :
    p.ν / p.μ * δ ^ p.γ ≤
      Filter.liminf (fun t => intervalDomain.infValue (v t)) atTop := by
  have hv :
      ∀ᶠ t in atTop,
        ∀ x : intervalDomain.Point, p.ν / p.μ * δ ^ p.γ ≤ v t x :=
    intervalDomain_eventually_v_lower_of_eventually_u_lower hsol hδ hu
  have hVpos : 0 < p.ν / p.μ * δ ^ p.γ :=
    mul_pos (div_pos p.hν p.hμ) (Real.rpow_pos_of_pos hδ _)
  exact liminf_ge_of_eventuallyLowerBound hcv
    (intervalDomain_eventuallyLowerBound_of_eventually_pointwise_lower hVpos hv)




end

end Chemotaxis.Paper3
