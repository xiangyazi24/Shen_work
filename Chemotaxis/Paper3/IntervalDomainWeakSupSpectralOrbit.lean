/- The fully closed weak-sup, eventual nonlinear stability layer. -/
import Chemotaxis.Paper3.IntervalDomainWeakSupBasinEntry
import Chemotaxis.Paper3.IntervalDomainSmallDataGlobalExistence

namespace Chemotaxis.Paper3

open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2

noncomputable section

/-- Stage B on the unit interval: weak sup-small perturbations of a positive
logistic equilibrium converge exponentially in the physical `C¹` gauge after
a uniform positive delay.

The multiplier used by the proof is the full diagonal linearized semigroup.
In particular its zeroth coefficient decays with the logistic rate, and no
mass constraint or zero-mode projection occurs. -/
theorem intervalDomain_weakSupEventualSpectralSemigroupOrbitBound
    (p : CM2Params) (hm : p.m = 1) :
    IntervalDomainWeakSupEventualSpectralSemigroupOrbitBound p :=
  intervalDomain_weakSupEventualSpectralSemigroupOrbitBound_of_basinEntry
    p hm (intervalDomainSupToStrongBasinEntry p)




end

end Chemotaxis.Paper3
