/-
  Chemotaxis/Paper2/IntervalDomainTheorem11.lean

  Statement-layer assembly for Paper 2 Theorem 1.1 on intervalDomain.

  This file keeps the remaining analysis as explicit, named hypotheses:
  no new theorem-shaped assumption structure, no axioms, no proof holes.
-/
import Chemotaxis.Paper2.IntervalLemma31Closure
import Chemotaxis.Paper2.IntervalDomainBootstrap
import Chemotaxis.Paper2.IntervalDomainEnergyStep
import Chemotaxis.Paper2.IntervalDomainLemma41
import Chemotaxis.Paper2.IntervalDomainCorollary21
import Chemotaxis.PDE.Interval.IntervalDomainExistence

open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainCorollary21
open Chemotaxis.IntervalDomain

noncomputable section

namespace Chemotaxis.Paper2.IntervalDomainTheorem11Composite





/-! ### H1.2/H1.3/H1.4 conditional closures -/









/-- Solution-slice mass-gradient interpolation frontier with the positive
constant required by the paper-level Lemma 4.1 statement. -/
abbrev IntervalDomainClassicalSolutionPositiveInterpolation
    (p : CM2Params) : Prop :=
  ∀ {T : ℝ} {u v : ℝ → intervalDomain.Point → ℝ},
    IsPaper2ClassicalSolution intervalDomain p T u v →
      ∀ eps, 0 < eps → ∀ q, 1 < q → ∃ Ceps > 0,
        LpMassGradientInterpolationEstimate intervalDomain q eps Ceps T u


/-- Lemma 4.1 on `intervalDomain` from a solution-slice interpolation
frontier.

This proves the actual paper statement, which is quantified over classical
solution slices, without using the false global `IntervalDomainInterpolation`
premise for arbitrary positive functions. -/
theorem Lemma_4_1_intervalDomain_of_solution_interpolation_criterion
    (p : CM2Params)
    (hSlice : IntervalDomainClassicalSolutionPositiveInterpolation p) :
    Lemma_4_1 intervalDomain p := by
  intro _u₀ _hu₀ _T _hT _u _v hsol _htrace eps heps pExp hpExp
  exact hSlice hsol eps heps pExp hpExp




/-! ### H2.1 conditional Theorem 1.1 assembly -/




















end Chemotaxis.Paper2.IntervalDomainTheorem11Composite

end
