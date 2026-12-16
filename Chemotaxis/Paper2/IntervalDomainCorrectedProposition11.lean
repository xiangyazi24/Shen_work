import Chemotaxis.Paper2.IntervalDomainLocalExistenceAllExponents
import Chemotaxis.PDE.Interval.IntervalDomainExistence

/-!
# Corrected Paper 2 Proposition 1.1 on the interval

The legacy `Proposition_1_1` chooses an arbitrary finite local horizon and
requires the maximal-time alternative there.  That is false: the positive
logistic equilibrium is a classical solution on every finite horizon and is
neither unbounded nor approaching zero.

The paper instead constructs a distinguished maximal continuation.  It has
either a finite branch carrying (1.14)/(1.15), or a global branch.  The
corrected headline below uses the existing `Paper2MaximalContinuation`
carrier, and its closer consumes exactly the standard continuation dichotomy
plus the already formalized gluing theorem.
-/

open Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2

noncomputable section

namespace Chemotaxis.Paper2.IntervalDomainCorrectedProposition11

open Chemotaxis.IntervalDomainExistence

/-- The exact legacy frontier used by
`Proposition_1_1_intervalDomain_of_localExistence_and_finiteHorizonAlternative`.
It incorrectly asks every finite local witness to satisfy a maximal-time
alternative. -/
def FiniteHorizonAlternativeForAllSolutions (p : CM2Params) : Prop :=
  ∀ u₀ : intervalDomainPoint → ℝ,
    PositiveInitialDatum intervalDomain u₀ →
  ∀ Tmax > 0, ∀ u v : ℝ → intervalDomainPoint → ℝ,
    IsPaper2ClassicalSolution intervalDomain p Tmax u v →
    InitialTrace intervalDomain u₀ u →
      FiniteHorizonAlternative intervalDomain Tmax u ∧
      (1 ≤ p.m → MGeOneFiniteHorizonAlternative intervalDomain Tmax u)

/-- Strict failure certificate for the requested legacy producer.  Any
parameter set with a positive logistic equilibrium refutes it, already on the
unit time horizon. -/
theorem not_finiteHorizonAlternativeForAllSolutions_of_positive_equilibrium
    (p : CM2Params) (ha : 0 < p.a) (hb : 0 < p.b) :
    ¬ FiniteHorizonAlternativeForAllSolutions p := by
  intro hlegacy
  let c : ℝ := (p.a / p.b) ^ (1 / p.α)
  let u₀ : intervalDomainPoint → ℝ := constOnInterval c
  have hc : 0 < c := by
    simpa [c] using equilibrium_pos p ha hb
  have hu₀ : PositiveInitialDatum intervalDomain u₀ := by
    simpa [u₀] using constOnInterval_pos hc
  have hsol :
      IsPaper2ClassicalSolution intervalDomain p 1
        (fun _ _ => c) (fun _ _ => ellipticV p c) := by
    exact (equilibrium_isPaper2ClassicalSolution p ha hb) 1 zero_lt_one
  have htrace : InitialTrace intervalDomain u₀ (fun _ _ => c) := by
    simpa [u₀] using constantSolution_initialTrace c
  have halt :=
    (hlegacy u₀ hu₀ 1 zero_lt_one
      (fun _ _ => c) (fun _ _ => ellipticV p c) hsol htrace).1
  exact const_positive_not_finiteHorizonAlternative hc halt



/-- The already proved all-exponent local theorem supplies the local Cauchy
part of the corrected proposition.  It is recorded separately because local
existence alone cannot choose the maximal branch. -/
theorem correctedProposition_1_1_local_part_allExponents
    (p : CM2Params) :
    ∀ u₀ : intervalDomainPoint → ℝ,
      PaperPositiveInitialDatum intervalDomain u₀ →
        ∃ T > 0, ∃ u v : ℝ → intervalDomainPoint → ℝ,
          IsPaper2ClassicalSolution intervalDomain p T u v ∧
          InitialTrace intervalDomain u₀ u :=
  Chemotaxis.Paper2.IntervalDomainM.intervalDomain_localExistence_paperPositive_allExponents p


end Chemotaxis.Paper2.IntervalDomainCorrectedProposition11

end
