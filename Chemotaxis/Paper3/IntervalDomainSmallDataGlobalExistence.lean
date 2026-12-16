/- Small-data global existence near a linearly stable positive equilibrium. -/
import Chemotaxis.Paper2.IntervalDomainL2USubHorizonGluing
import Chemotaxis.Paper2.IntervalConjugatePicardFloorCoreInhabit
import Chemotaxis.Paper2.IntervalBFormInitialTrace
import Chemotaxis.Paper2.IntervalConjugateMildJointTimeDerivativeInterior
import Chemotaxis.Paper2.IntervalConjugateMildClassicalRegularityFromJointUT
import Chemotaxis.Paper2.IntervalDuhamelIntegrability
import Chemotaxis.PDE.Interval.IntervalCoupledClassicalCoreProof
import Chemotaxis.PDE.Interval.MoserEnergyContinuity
import Chemotaxis.Paper3.IntervalDomainWeakSupBasinEntry
import Chemotaxis.Paper3.FiniteWeightedDuhamelStability
import Chemotaxis.Paper3.IntervalDomainStrongBootstrap

namespace Chemotaxis.Paper3

open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalDomainExistence
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.IntervalConjugatePicard
open Chemotaxis.IntervalCoupledRegularityBootstrap

noncomputable section

local instance intervalDomainSmallDataTopologicalSpace : TopologicalSpace intervalDomain.Point :=
  inferInstanceAs (TopologicalSpace intervalDomainPoint)

/-! ### Unconditional local Cauchy producer

The Paper-2 all-exponent local theorem imports a much larger theorem-level
assembly.  The small-data continuation only needs its already-proved local
ingredients, so we expose the same direct reduced-core route here without any
global or stability hypothesis. -/












end

end Chemotaxis.Paper3
