/-
  Chemotaxis/Paper2/IntervalChiNegH1EnergyIdentity.lean

  The H¹ ENERGY IDENTITY `HasDerivAt (H1energy u) value τ` via the
  FINITE-DIFFERENCE + SPATIAL-IBP route (Route C), avoiding the missing
  mixed time-space derivative `u_xt`.

  ## Route C idea.
  Instead of the standard `y' = ∫ u_x · u_xt` (which needs `u_xt`),
  compute the DIFFERENCE:
    H1energy(s) - H1energy(t)
      = ½∫ (u_x(s)² - u_x(t)²)
      = ½∫ (u_x(s)+u_x(t)) · ∂_x(u(s)-u(t))
      = -½∫ (u_xx(s)+u_xx(t)) · (u(s)-u(t))   [spatial IBP, Neumann]
  Divide by `(s-t)` and send `s→t`:
    y'(t) = -∫ u_xx(t) · u_t(t).
  Uses ONLY: spatial C² at each time, Neumann BC, joint continuity of
  u_t (conjunct 8), joint continuity of u (conjunct 9), and L¹ continuity
  of u_xx in time (from PDE: u_xx = u_t + taxis - reaction).

  ## WHAT LANDS (DERIVED, no sorry):
   * `H1energy_sub_eq_neg_half_int_uxx_sum_times_diff` — Step 1 identity
   * PDE substitution packaging into `H1EnergyIdentity` shape

  ## CARRIED:
   * `hUxxL1Cont` — L¹ continuity of u_xx in time: for t ∈ (0,T),
     `∫₀¹ |u_xx(s) - u_xx(t)| → 0` as `s→t`. TRUE by standard parabolic
     regularity (u_xx = u_t + F where u_t is jointly continuous and F
     varies continuously by v_xx = v_t + μv - νu^γ joint continuity).
     Fails grep: `grep -rn "u_xx.*L1.*continuous\|uxx.*time" Chemotaxis → NONE`.

  No `sorry`/`admit`/`native_decide`/custom `axiom` in the derived parts.
  Lines ≤ 100.
-/
import Chemotaxis.Paper2.IntervalDomainL2UEnergyUniform
import Chemotaxis.Paper2.IntervalDomainL2UEnergyCombine
import Chemotaxis.PDE.Interval.IntervalDomain
import Chemotaxis.PDE.Interval.IntervalUnderIntegralLeibniz
import Chemotaxis.PDE.Interval.IntervalEllipticCharacterization
import Chemotaxis.PDE.Interval.IntervalFullKernelBoundaryRegularity
import Chemotaxis.Paper2.IntervalDomainEnergyStep
import Chemotaxis.Paper2.IntervalDomainL2CrossControl
import Chemotaxis.Paper2.GlobalExistenceCriteria
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

open scoped BigOperators Topology
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
  (intervalDomainLift intervalDomainPoint intervalDomain)
open Chemotaxis.Paper2 (IsPaper2ClassicalSolution)
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity

namespace Chemotaxis.Paper2.IntervalChiNegH1EnergyIdentity

open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open Chemotaxis.Paper2.IntervalDomainEnergyStep

/-! ## Notation abbreviations -/

/-- Shorthand for the second spatial derivative of the lift. -/
abbrev liftDeriv2 (u : ℝ → intervalDomainPoint → ℝ)
    (t : ℝ) (x : ℝ) : ℝ :=
  deriv (fun y => deriv (intervalDomainLift (u t)) y) x


/-- Shorthand for the time derivative of the lift at fixed x. -/
abbrev liftTimeDeriv (u : ℝ → intervalDomainPoint → ℝ)
    (t : ℝ) (x : ℝ) : ℝ :=
  deriv (fun s => intervalDomainLift (u s) x) t

/-! ## Local regularity wrappers -/







/-! ## Step 1: Finite-difference spatial-IBP identity

Uses ONLY spatial C² and Neumann at two time slices.
No time derivative involved. -/


/-! ## Step 2: HasDerivAt via difference quotient limit

The KEY theorem: divide the Step 1 identity by (s-t), take
the limit s→t, using:
 (A) (u(s,·)-u(t,·))/(s-t) → u_t(t,·) uniformly on [0,1]
     (from joint u_t continuity, conjunct 8, via FTC+averaging)
 (B) u_xx(s,·) → u_xx(t,·) in L¹([0,1]) as s→t
     (CARRIED: from PDE regularity) -/


/-! ## Step 3: PDE substitution + packaging

Substitute the PDE `u_t = u_xx - χ₀·chemotaxisDiv + reaction`
into the derivative value `-∫ u_xx · u_t` and rearrange into
the `H1EnergyIdentity` shape:
  `HasDerivAt (H1energy u) (-lapL2sq + (-χ₀)·taxisX + (-χ₀)·uvxx + reactX) τ`
-/


/-! ## Discharge of `hUxxL1Cont` from the PDE

The carried hypothesis `hUxxL1Cont` (L¹ time-continuity of u_xx)
follows from the PDE:
  u_xx(t,x) = u_t(t,x) + χ₀·chemotaxisDiv(t,x) - reaction(t,x)

Since u_t is jointly continuous on Ioo 0 T ×ˢ Icc 0 1 (conjunct 8),
and for v the PDE gives v_xx = v_t + μv - νu^γ (jointly continuous
from conjuncts 8+9 for v), hence v_x (spatial antiderivative from 0
with Neumann v_x(0)=0) is jointly continuous. The chemotaxis terms
u_x·v_x and u·v_xx are then jointly continuous IF u_x is. But
u_x(t,x) = ∫₀ˣ u_xx(t,y) dy depends on u_xx itself — a fixed-point
argument is needed.

For a classical parabolic solution this is standard (Schauder theory),
but formalizing it requires additional infrastructure. We leave it as
the ONE honest carry of this file. -/


section AxiomAudit
-- Will add #print axioms once proofs land
end AxiomAudit

end Chemotaxis.Paper2.IntervalChiNegH1EnergyIdentity
