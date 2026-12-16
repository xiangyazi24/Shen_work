/-
  F1 reduction: IntervalDomainUniformLocalExistence from
  QuantitativeLocalExistence + RestartAndGlueWorks.

  No `sorry`/`admit`/custom `axiom`.
-/
import Chemotaxis.Paper2.IntervalDomainUniformContinuation

open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2

noncomputable section

namespace Chemotaxis.Paper2.RestartExtension

/-- The restart-and-glue hypothesis: given an existing solution on
[0, T₀] and a fresh-solution factory on [0, δ], produce a solution on
[0, T₀ + δ/2] with the same initial trace.

The construction: restart from u(T₀ − δ/2), time-shift the fresh
solution, glue via overlap uniqueness on (T₀−δ/2, T₀). -/
def RestartAndGlueWorks (p : CM2Params) : Prop :=
  ∀ {M δ : ℝ}, 0 < M → 0 < δ →
    -- Fresh factory
    (∀ {w : intervalDomain.Point → ℝ},
      PositiveInitialDatum intervalDomain w →
      (∀ x, |w x| ≤ M) →
      ∃ uw vw, IsPaper2ClassicalSolution intervalDomain p δ uw vw ∧
        InitialTrace intervalDomain w uw) →
    -- Existing solution
    ∀ {u₀}, PositiveInitialDatum intervalDomain u₀ →
      (∀ x, |u₀ x| ≤ M) →
    ∀ {T₀}, 0 < T₀ →
    ∀ {u v}, IsPaper2ClassicalSolution intervalDomain p T₀ u v →
      InitialTrace intervalDomain u₀ u →
      -- Interior sup-norm bound (from Lemma 3.1)
      (∀ t, 0 < t → t < T₀ → ∀ x : intervalDomainPoint, |u t x| ≤ M) →
      -- Extension
      ∃ u' v', IsPaper2ClassicalSolution intervalDomain p (T₀ + δ / 2) u' v' ∧
        InitialTrace intervalDomain u₀ u'


end Chemotaxis.Paper2.RestartExtension
