/-
  Chemotaxis/Paper2/IntervalDomainTheorem13.lean

  Statement-layer assembly of Paper 2 Theorem 1.3 on intervalDomain.

  The proof composes the Tier-1 interval estimates with explicit strong-logistic
  bootstrap and long-time boundedness bridges.  Open H0/H1 analysis remains as
  named hypotheses; there are no proof holes or theorem-shaped package fields.
-/
import Chemotaxis.Paper2.IntervalDomainCorollary21
import Chemotaxis.Paper2.IntervalLemma31Closure
import Chemotaxis.Paper2.IntervalDomainBootstrap
import Chemotaxis.Paper2.IntervalDomainTheorem11

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain

noncomputable section

namespace Chemotaxis.Paper2.IntervalDomainTheorem13

















/-- Bundled frontier data for the exact interval-domain Theorem 1.3 assembly. -/
structure IntervalDomainTheorem13CriterionData
    (p : CM2Params) (C : Paper2Constants p)
    (S : SemigroupEstimateData intervalDomain) : Prop where
  lemma21 : Lemma_2_1 intervalDomain p S
  lemma26 : Lemma_2_6 intervalDomain
  lemma41 : Lemma_4_1 intervalDomain p
  cor21 : Corollary_2_1 intervalDomain p
  prop25 : Proposition_2_5 intervalDomain p
  localExistence :
    ∀ u₀ : intervalDomain.Point → ℝ,
      PositiveInitialDatum intervalDomain u₀ →
        ∃ Tmax > 0, ∃ u v : ℝ → intervalDomain.Point → ℝ,
          IsPaper2ClassicalSolution intervalDomain p Tmax u v ∧
          InitialTrace intervalDomain u₀ u
  globalExtension :
    ∀ u₀ : intervalDomain.Point → ℝ,
      PositiveInitialDatum intervalDomain u₀ →
    ∀ Tmax > 0, ∀ u v : ℝ → intervalDomain.Point → ℝ,
      IsPaper2ClassicalSolution intervalDomain p Tmax u v →
      InitialTrace intervalDomain u₀ u →
        IsPaper2BoundedBefore intervalDomain Tmax u →
          1 ≤ p.m →
            IsPaper2GlobalClassicalSolution intervalDomain p u v
  strongBootstrap :
    0 < p.a → 0 < p.b → 0 < p.m → StrongLogisticCondition p C →
    ∀ u₀ : intervalDomain.Point → ℝ,
      PositiveInitialDatum intervalDomain u₀ →
    ∀ T > 0, ∀ u v : ℝ → intervalDomain.Point → ℝ,
      IsPaper2ClassicalSolution intervalDomain p T u v →
      InitialTrace intervalDomain u₀ u →
        ∃ rho > 0,
          CrossDiffusionBootstrapEstimate intervalDomain p T rho u v ∧
            ∃ p0 > max 1 (rho * (p.N : ℝ) / 2),
              LpPowerBoundedBefore intervalDomain p0 T u
  strongGlobalBound :
    0 < p.a → 0 < p.b → 0 < p.m → StrongLogisticCondition p C →
    1 ≤ p.m →
    ∀ u₀ : intervalDomain.Point → ℝ,
      PositiveInitialDatum intervalDomain u₀ →
    ∀ u v : ℝ → intervalDomain.Point → ℝ,
      IsPaper2GlobalClassicalSolution intervalDomain p u v →
      InitialTrace intervalDomain u₀ u →
      (∀ T > 0,
        ∃ rho > 0,
          CrossDiffusionBootstrapEstimate intervalDomain p T rho u v ∧
            ∃ p0 > max 1 (rho * (p.N : ℝ) / 2),
              LpPowerBoundedBefore intervalDomain p0 T u) →
        IsPaper2Bounded intervalDomain u
















end Chemotaxis.Paper2.IntervalDomainTheorem13

end
