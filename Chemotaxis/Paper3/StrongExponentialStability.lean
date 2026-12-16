/-
  Strong fractional-power, all-time nonlinear stability interface.

  This is deliberately separate from the weak/sup-norm eventual theorem.  It
  also records an actual initial state at `t = 0`, since the legacy
  `InitialTrace` predicate constrains only the right limit and permits arbitrary
  values of both solution components at zero.
-/
import Chemotaxis.Paper3.IntervalDomainSectorial
import Chemotaxis.PDE.Interval.FractionalPowerSpace
import Chemotaxis.Paper3.IntervalDomainConstantResolver

namespace Chemotaxis.Paper3

open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2

noncomputable section

/-- Cosine coefficient of the physical perturbation `w-uStar`. -/
def intervalDomainPerturbationCosineCoeff
    (uStar : ℝ) (w : intervalDomainPoint → ℝ) (n : ℕ) : ℂ :=
  (cosineCoeffs (fun x => intervalDomainLift w x - uStar) n : ℂ)

/-- Membership of the perturbation in the spectral Hilbert realization of
`X_2^sigma = D((I-Delta_N)^sigma)`. -/
def IntervalDomainX2SigmaPerturbation
    (sigma uStar : ℝ) (w : intervalDomainPoint → ℝ) : Prop :=
  Summable fun n : ℕ =>
    fractionalPowerEnergyTerm 1 sigma
      (intervalDomainPerturbationCosineCoeff uStar w) n

/-- Strong spectral norm of the perturbation.  Consumers pair this real value
with `IntervalDomainX2SigmaPerturbation`; the membership hypothesis prevents
the usual `tsum`-of-a-nonsummable-series convention from being misread as a
finite norm. -/
def intervalDomainX2SigmaDistance
    (sigma uStar : ℝ) (w : intervalDomainPoint → ℝ) : ℝ :=
  Real.sqrt (∑' n : ℕ,
    fractionalPowerEnergyTerm 1 sigma
      (intervalDomainPerturbationCosineCoeff uStar w) n)




/-- Stage B is the already repaired weak-data interface: the input gauge is
the concrete sup distance and the `C¹` estimate begins only after a uniform
positive smoothing time. -/
abbrev IntervalDomainWeakSupEventualSpectralSemigroupOrbitBound
    (p : CM2Params) : Prop :=
  IntervalDomainSpectralSemigroupOrbitBoundEventualEquilibriumWithoutMass p
    intervalDomainSectorialStabilityNorms


end

end Chemotaxis.Paper3
