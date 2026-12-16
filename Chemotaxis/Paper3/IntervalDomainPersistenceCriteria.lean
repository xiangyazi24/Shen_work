/-
  Paper3 interval-domain statement-target assembly.

  This file only packages proved bridges from the interval-domain StabilityChain
  and Sectorial files.  It adds no new analytic frontier: the remaining
  hypotheses are the canonical core existence package and the concrete
  initial-continuity frontier already exposed downstream.
-/
import Chemotaxis.Paper2.IntervalLemma31Closure
import Chemotaxis.Paper2.IntervalDomainTheorem11Umbrella
import Chemotaxis.Paper2.IntervalDomainTheorem11ZeroChiPositiveLogistic
import Chemotaxis.Paper2.IntervalDomainMass
import Chemotaxis.Paper2.IntervalDomainEnergyStep
import Chemotaxis.Paper2.IntervalDomainLemma21
import Chemotaxis.Paper2.IntervalDomainMoserClosure
import Chemotaxis.Paper2.IntervalDomainCorollary21
import Chemotaxis.Paper2.IntervalDomainBootstrap
import Chemotaxis.Paper2.IntervalDomainTheorem11
import Chemotaxis.Paper2.IntervalDomainTheorem13
import Chemotaxis.PDE.Interval.IntervalAgmonInterpolation
import Chemotaxis.PDE.Interval.IntervalDomainAPrioriGlobal
import Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Chemotaxis.Paper2.IntervalDomainCrossDiffusionBootstrap
import Chemotaxis.PDE.Interval.MoserEnergyContinuity
import Chemotaxis.Paper2.GlobalExistenceCriteria
import Chemotaxis.Paper3.PersistenceFromBoundedness
import Chemotaxis.Paper3.IntervalDomainStabilityChain
import Chemotaxis.Paper3.IntervalDomainSectorial
import Chemotaxis.Paper3.IntervalDomainTheorem21Part1
import Chemotaxis.PDE.Interval.IntervalDomainExistence
import Chemotaxis.Paper3.IntervalDomainWeakSupSpectralOrbit
import Chemotaxis.Paper3.IntervalDomainEventualConvergenceUpgrade

open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2

namespace Chemotaxis.Paper3

noncomputable section

/-! ## Proposition 1.x targets -/























/-! ## Theorem 2.x and compactness targets -/


































/-- Concrete interval-domain compactness/regularization targets closed by the
raw compactness, initial-continuity, minimal upper-bound, and Neumann-resolvent
frontiers. -/
def IntervalDomainPaper3CompactnessRegularizationTargets
    (p : CM2Params) (K : CompactnessData intervalDomain)
    (N : StabilityNorms intervalDomain)
    (C : Paper3Constants intervalDomain p) : Prop :=
  Lemma_3_1 intervalDomain p ∧
    Lemma_3_2 intervalDomain p K ∧
    Lemma_3_3 intervalDomain p N ∧
    Lemma_3_4 intervalDomain p K ∧
    Lemma_3_5 intervalDomain p C ∧
    Lemma_7_1 intervalDomain K

/-- Bundled raw frontiers for the interval-domain Paper3 compactness and
regularization targets.  The upper-envelope field is tied to the concrete
interval sup norm; the other fields remain the exposed analytic frontiers. -/
structure IntervalDomainPaper3CompactnessRegularizationData
    (p : CM2Params) (K : CompactnessData intervalDomain)
    (N : StabilityNorms intervalDomain)
    (C : Paper3Constants intervalDomain p) : Prop where
  upperEq :
    ∀ f : intervalDomain.Point → ℝ,
      K.upperEnvelope f = intervalDomain.supNorm f
  compact :
    TimeTranslateCompactnessRaw intervalDomain p K.locallyConverges
  initialContinuity :
    ∀ uStar > 0, InitialContinuityConclusion intervalDomain p N uStar
  minimalUpper :
    p.a = 0 → p.b = 0 → p.m = 1 → 1 ≤ p.β →
      0 < p.χ₀ → p.χ₀ < min (chiBeta p / 2) (Real.sqrt (chiBeta p)) →
        ∀ u v : ℝ → intervalDomain.Point → ℝ,
          PositiveGlobalBoundedSolution intervalDomain p u v →
            EventuallyUpperBoundMinimalConclusion intervalDomain p C u
  resolvent :
    NeumannResolventGradientBoundExistsRaw intervalDomain
      K.neumannResolventGradientBound

/-- Bundled compactness/regularization statement-target assembly on the
interval domain. -/
theorem intervalDomain_paper3_compactnessRegularizationTargets_of_criteria
    (p : CM2Params) (K : CompactnessData intervalDomain)
    (N : StabilityNorms intervalDomain)
    (C : Paper3Constants intervalDomain p)
    (hData :
      IntervalDomainPaper3CompactnessRegularizationData p K N C) :
    IntervalDomainPaper3CompactnessRegularizationTargets p K N C :=
  intervalDomain_compactness_regularization_support_of_criteria
    p K N C hData.upperEq hData.compact hData.initialContinuity
    hData.minimalUpper hData.resolvent












/-- Bundled raw frontiers for the concrete interval constants and concrete
interval stability norms. -/
structure IntervalDomainPaper3ConcreteCompactnessRegularizationData
    (p : CM2Params) (M0 uBar vLower : ℝ)
    (K : CompactnessData intervalDomain) : Prop where
  upperEq :
    ∀ f : intervalDomain.Point → ℝ,
      K.upperEnvelope f = intervalDomain.supNorm f
  compact :
    TimeTranslateCompactnessRaw intervalDomain p K.locallyConverges
  initialContinuity : IntervalDomainInitialContinuityRaw p
  minimalUpper :
    p.a = 0 → p.b = 0 → p.m = 1 → 1 ≤ p.β →
      0 < p.χ₀ → p.χ₀ < min (chiBeta p / 2) (Real.sqrt (chiBeta p)) →
        ∀ u v : ℝ → intervalDomain.Point → ℝ,
          PositiveGlobalBoundedSolution intervalDomain p u v →
            EventuallyUpperBoundMinimalConclusion intervalDomain p
              (intervalDomainPaper3Constants p M0 uBar vLower) u
  resolvent :
    NeumannResolventGradientBoundExistsRaw intervalDomain
      K.neumannResolventGradientBound





/-- Concrete-constants compactness/regularization statement-target assembly on
the interval domain. -/
theorem
    intervalDomain_paper3_concreteCompactnessRegularizationTargets_of_criteria
    (p : CM2Params) (M0 uBar vLower : ℝ)
    (K : CompactnessData intervalDomain)
    (hData :
      IntervalDomainPaper3ConcreteCompactnessRegularizationData
        p M0 uBar vLower K) :
    IntervalDomainPaper3CompactnessRegularizationTargets p K
      intervalDomainStabilityNorms
      (intervalDomainPaper3Constants p M0 uBar vLower) := by
  refine
    intervalDomain_paper3_compactnessRegularizationTargets_of_criteria
      p K intervalDomainStabilityNorms
      (intervalDomainPaper3Constants p M0 uBar vLower)
      ?_
  refine
    { upperEq := hData.upperEq
      compact := hData.compact
      initialContinuity := ?_
      minimalUpper := hData.minimalUpper
      resolvent := hData.resolvent }
  intro uStar huStar
  simpa [IntervalDomainInitialContinuityRaw, InitialContinuityRaw,
    InitialContinuityConclusion] using hData.initialContinuity uStar huStar




/-- Single-target wrapper for concrete Paper3 Lemma 3.2 from the concrete
compactness bundle. -/
theorem intervalDomain_paper3_Lemma_3_2_of_concreteCompactnessData
    (p : CM2Params) (M0 uBar vLower : ℝ)
    (K : CompactnessData intervalDomain)
    (hData :
      IntervalDomainPaper3ConcreteCompactnessRegularizationData
        p M0 uBar vLower K) :
    Lemma_3_2 intervalDomain p K :=
  (intervalDomain_paper3_concreteCompactnessRegularizationTargets_of_criteria
    p M0 uBar vLower K hData).2.1






/-- Single-target wrapper for concrete Paper3 Lemma 3.5 from the concrete
compactness bundle. -/
theorem intervalDomain_paper3_Lemma_3_5_of_concreteCompactnessData
    (p : CM2Params) (M0 uBar vLower : ℝ)
    (K : CompactnessData intervalDomain)
    (hData :
      IntervalDomainPaper3ConcreteCompactnessRegularizationData
        p M0 uBar vLower K) :
    Lemma_3_5 intervalDomain p
      (intervalDomainPaper3Constants p M0 uBar vLower) :=
  (intervalDomain_paper3_concreteCompactnessRegularizationTargets_of_criteria
    p M0 uBar vLower K hData).2.2.2.2.1


/-- Single-target wrapper for concrete Paper3 Lemma 7.1 from the concrete
compactness bundle. -/
theorem intervalDomain_paper3_Lemma_7_1_of_concreteCompactnessData
    (p : CM2Params) (M0 uBar vLower : ℝ)
    (K : CompactnessData intervalDomain)
    (hData :
      IntervalDomainPaper3ConcreteCompactnessRegularizationData
        p M0 uBar vLower K) :
    Lemma_7_1 intervalDomain K :=
  (intervalDomain_paper3_concreteCompactnessRegularizationTargets_of_criteria
    p M0 uBar vLower K hData).2.2.2.2.2





















/-! ## Mainline umbrella targets -/














/-! ## Full interval-domain statement targets -/














section AxiomAudit


end AxiomAudit

end

end Chemotaxis.Paper3
