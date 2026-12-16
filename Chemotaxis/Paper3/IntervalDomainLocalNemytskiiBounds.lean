/-
  Local scalar Nemytskii bounds around a positive equilibrium.

  Arbitrary real powers are smooth on a compact interval separated from zero.
  These estimates supply the `u^m-uStar^m`, bounded `u^m`, and
  `(1+v)^(-beta)` factors used by the eliminated flux remainder.
-/
import Chemotaxis.Paper3.IntervalDomainEliminatedNonlinearity

namespace Chemotaxis.Paper3

open Set Real

noncomputable section



/-- Signal-dependent sensitivity factor. -/
def paper3SensitivityFactor (beta z : ℝ) : ℝ :=
  (1 + z) ^ (-beta)



end

end Chemotaxis.Paper3
