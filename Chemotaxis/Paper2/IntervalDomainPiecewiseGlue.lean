/-
  PiecewiseClassicalWorks: splice is classical.
  No `sorry`/`admit`/custom `axiom`.
-/
import Chemotaxis.Paper2.IntervalDomainRestartExtension

open Chemotaxis.Paper2

open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Set Filter Topology

noncomputable section

namespace Chemotaxis.Paper2.PiecewiseGlue

def PiecewiseClassicalWorks (p : CM2Params) : Prop :=
  ∀ {T₁ T₂ τ : ℝ}, 0 < T₁ → 0 < T₂ → 0 < τ → τ < T₁ →
  ∀ {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ},
    IsPaper2ClassicalSolution intervalDomain p T₁ u₁ v₁ →
    IsPaper2ClassicalSolution intervalDomain p T₂ u₂ v₂ →
    (∀ s, τ < s → s < T₁ → ∀ x, u₁ s x = u₂ (s - τ) x) →
    (∀ s, τ < s → s < T₁ → ∀ x, v₁ s x = v₂ (s - τ) x) →
    ∀ T', 0 < T' → T' ≤ τ + T₂ →
      IsPaper2ClassicalSolution intervalDomain p T'
        (fun t x => if t < T₁ then u₁ t x else u₂ (t - τ) x)
        (fun t x => if t < T₁ then v₁ t x else v₂ (t - τ) x)

end Chemotaxis.Paper2.PiecewiseGlue
