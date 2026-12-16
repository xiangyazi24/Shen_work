import Chemotaxis.Paper3.IntervalDomainPersistenceLogistic
import Chemotaxis.Paper2.IntervalDomainChemDivCritical

open Chemotaxis.Paper2

open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.MinPersistenceAtoms

namespace Chemotaxis.Paper3

noncomputable section

/-- Lower-right Dini lower estimate, written in the same right-neighbourhood
form as the existing Hamilton minimum machinery.

`RightLowerDiniGE z f I` means that the lower right Dini derivative of `z` is
at least `f (z t)` at every `t ∈ I`. -/
def RightLowerDiniGE (z f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ r : ℝ, -f (z t) < r →
    ∃ᶠ s in nhdsWithin t (Set.Ioi t),
      (s - t)⁻¹ * (z t - z s) < r

/-- Spatial minimum trajectory of the interval-domain `u` component. -/
def intervalDomainSpatialMin
    (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  sInf (Set.range (u t))





/-- Current proved critical-point formula for the formal interval-domain
chemotaxis divergence.  The factor is linear in `u(x*)`; it is not the
`u(x*) ^ p.m` factor needed for the requested superlinear `z ^ p.m`
spatial-minimum Dini inequality. -/
theorem intervalDomain_chemDiv_critical_linear_factor
    {p : CM2Params} {u v : intervalDomain.Point → ℝ}
    {x : intervalDomain.Point} {vx vxx : ℝ}
    (hux : HasDerivAt (intervalDomainLift u) 0 x.1)
    (hv : HasDerivAt (intervalDomainLift v) vx x.1)
    (hvxx : HasDerivAt (deriv (intervalDomainLift v)) vxx x.1)
    (hvnn : ∀ y, 0 ≤ intervalDomainLift v y) :
    intervalDomainChemotaxisDiv p u v x =
      intervalDomainLift u x.1 *
        (-p.β * (1 + intervalDomainLift v x.1) ^ (-p.β - 1) * vx ^ 2
          + (1 + intervalDomainLift v x.1) ^ (-p.β) * vxx) :=
  chemDiv_at_critical hux hv hvxx hvnn

end

end Chemotaxis.Paper3
