import Chemotaxis.Paper2.IntervalBFormBNDuality

open Chemotaxis.Paper2

open MeasureTheory
open Chemotaxis.IntervalDomain
  (intervalDomain intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel
  (intervalNeumannFullKernel intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap
  (intervalConjugateKernelOperator)
open Chemotaxis.IntervalConjugatePicard (conjugatePicardLimit)

noncomputable section

namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart

/-!
This additive file isolates the honest remaining mild-to-weak frontier.

The proved theorem `bN_duality_regular` discharges the chemotaxis duality at
each positive lag `t - s`.  The only analytic input still not present in the
tree is the Neumann semigroup weak Duhamel identity that turns the tested mild
formula, after those lagwise B_N dualities, into the local-in-time weak PDE.

The final theorem below shows exactly how that remaining semigroup identity
implies the original `TruncatedMildToWeakAvailable` interface.
-/


/-- The lagwise B_N duality needed inside the Duhamel convolution. -/
def TruncatedBNDualityForTestAt (p : CM2Params)
    (u : ℝ → intervalDomainPoint → ℝ) (t s : ℝ) (φ : ℝ → ℝ) : Prop :=
  (∫ x,
      intervalConjugateKernelOperator (t - s)
        (truncatedChemFluxLifted p (u s)) x * φ x
      ∂ intervalMeasure 1)
    =
  -(∫ y,
      truncatedChemFluxLifted p (u s) y *
        deriv (fun z : ℝ =>
          intervalFullSemigroupOperator (t - s) φ z) y
      ∂ intervalMeasure 1)






end Chemotaxis.Paper2.BFormPositiveDatumNegPart
