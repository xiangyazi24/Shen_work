import Chemotaxis.Paper2.IntervalBFormCoefficientWeakTest
import Chemotaxis.Paper2.IntervalBFormNegativePartEnergyInitialTrace
import Chemotaxis.PDE.Interval.IntervalSourceCoefficientTimeC1
import Chemotaxis.PDE.Interval.IntervalDomainContinuousExtension
import Chemotaxis.PDE.Interval.IntervalCosineInversion
import Chemotaxis.PDE.Interval.IntervalCoupledRegularityBootstrap
import Chemotaxis.PDE.Interval.IntervalSemigroupNeumann
import Chemotaxis.Paper2.IntervalConjugateDuhamelMap
import Chemotaxis.PDE.Interval.IntervalDuhamelSourceTimeC1On
import Chemotaxis.Paper2.IntervalDomainL2UniquenessCertificate
import Chemotaxis.Paper2.IntervalChiNegTruncatedRestartStrictPosConstruction
import Chemotaxis.PDE.Interval.IntervalFullKernelMass
import Chemotaxis.PDE.Interval.IntervalSemigroupConeAtoms
import Mathlib.Analysis.Convex.Integral

open Filter Topology Set MeasureTheory
open scoped Topology

open Chemotaxis.IntervalDomain
  (intervalDomain intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel
  (intervalFullSemigroupOperator intervalNeumannFullKernel)
open Chemotaxis.IntervalSourceCoefficientTimeC1 (localRestartCoeff)

noncomputable section

namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart

/-!
Jensen bypass for the A4 `S_N(0)=0` stall.

The old squared-barrier comparison needs `squareHeatBarrier M f 0 = f^2`,
but the full-kernel semigroup in this repository is definitionally zero at
time `0`.  The bypass below never evaluates the semigroup at zero: it assumes a
positive restart time `s` and a positive increment `σ`, uses a discounted mild
lower bound at `s + σ`, and inserts Jensen only at `σ > 0`.
-/

/-- The positive-time Jensen inequality for the Neumann semigroup, in exactly
the shape used by the bypass.  The proof may be supplied either by the full
heat-kernel mass theorem or by the elliptic Green-kernel probability route; A4
only consumes this positive-time interface. -/
def FullKernelJensenInequality (f : ℝ → ℝ) : Prop :=
  ∀ ⦃σ x : ℝ⦄, 0 < σ →
    (intervalFullSemigroupOperator σ f x) ^ 2 ≤
      intervalFullSemigroupOperator σ (fun y => (f y) ^ 2) x





/-- A `SquareHeatSeed` gives strict positivity of `Sσ f` for every positive
increment. -/
theorem heat_seed_strict_pos_of_squareHeatSeed
    {σ x : ℝ} {u₀ f : ℝ → ℝ}
    (hσ : 0 < σ) (hseed : SquareHeatSeed u₀ f) :
    0 < intervalFullSemigroupOperator σ f x :=
  intervalFullSemigroupOperator_pos_of_nonneg_nonzero hσ
    hseed.continuousOn hseed.nonneg hseed.pos_somewhere x


/-! ### A1/A2/A3/A5 bridge fields -/








end Chemotaxis.Paper2.BFormPositiveDatumNegPart
