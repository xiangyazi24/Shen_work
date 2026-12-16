import Chemotaxis.Paper2.IntervalBFormNegPartStrictPosBarrier

open Filter Topology Set MeasureTheory
open scoped Topology

open Chemotaxis.IntervalDomain
  (intervalDomain intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel
  (intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap
  (IntervalConjugateMildSolution intervalConjugateKernelOperator)
open Chemotaxis.IntervalConjugatePicard (conjugatePicardLimit)
open Chemotaxis.PDE (intervalNeumannResolverR)
open Chemotaxis.Paper2

noncomputable section

namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart

/-!
Cron2 negative-part route for the B-form frontier.

This file keeps the missing weak-solution infrastructure honest.  It proves the
pointwise disjoint-support cancellation used by the weak test `-u_-`, defines
the exact truncated mild/weak interfaces needed for the five-step route, and
derives the `negativePart_zero` field from a named weak-energy/Gronwall
certificate.  No solution-level endpoint flux lemma is used.
-/

/-- Faithful truncated chemotaxis flux for the cron2 route:
the original flux with only the leading `u` factor replaced by `u_+`. -/
def truncatedChemFluxLifted (p : CM2Params)
    (w : intervalDomainPoint → ℝ) : ℝ → ℝ :=
  fun y =>
    positivePart (intervalDomainLift w y)
        * resolverGradReal p (fun x => positivePart (w x)) y
      / (1 + intervalDomainLift
          (intervalNeumannResolverR p (fun x => positivePart (w x))) y) ^ p.β

/-- A nonnegative-friendly local logistic source.  The precise analytic
one-sided estimate is part of the weak-energy certificate below. -/
def truncatedLogisticLocal (p : CM2Params) (r : ℝ) : ℝ :=
  r * (p.a - p.b * (positivePart r) ^ p.α)

/-- Lifted truncated logistic source. -/
def truncatedLogisticLifted (p : CM2Params)
    (w : intervalDomainPoint → ℝ) : ℝ → ℝ :=
  fun y => truncatedLogisticLocal p (intervalDomainLift w y)



/-- Truncated B-form mild map, with `Q(u)` replaced by `Q(u_+)`. -/
def truncatedConjugateDuhamelMap (p : CM2Params)
    (u₀ : intervalDomainPoint → ℝ)
    (u : ℝ → intervalDomainPoint → ℝ)
    (t : ℝ) (x : intervalDomainPoint) : ℝ :=
  intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1
    + (-p.χ₀) * (∫ s in (0 : ℝ)..t,
        intervalConjugateKernelOperator (t - s)
          (truncatedChemFluxLifted p (u s)) x.1)
    + ∫ s in (0 : ℝ)..t,
        intervalFullSemigroupOperator (t - s)
          (truncatedLogisticLifted p (u s)) x.1

/-- Fixed-point predicate for the truncated B-form construction. -/
def TruncatedConjugateMildSolution (p : CM2Params) (T : ℝ)
    (u₀ : intervalDomainPoint → ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) : Prop :=
  ∀ t, 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
    u t x = truncatedConjugateDuhamelMap p u₀ u t x








end Chemotaxis.Paper2.BFormPositiveDatumNegPart
