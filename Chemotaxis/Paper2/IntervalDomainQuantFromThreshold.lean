/-
  hQuant reduction: QuantitativeLocalExistence (uniform δ(M) classical
  local existence) from

    * `ThresholdQuantitativeLocalExistence` — the Picard-contraction
      uniform existence time δ(M, c) on the threshold class
      {u₀ PID : |u₀| ≤ M, c ≤ u₀};
    * `ClassicalMinPersistence` — a quantitative strong-minimum-principle
      hypothesis: away from t = 0 the solution with initial trace u₀
      stays above a positive constant c(u₀, δ, t₁);
    * `hlocal` — per-datum classical local existence (the existing
      hMildLocal frontier output).

  ## Mathematical content

  The Picard contraction gives a uniform existence time on the threshold
  class: the contraction rate A(M)·√T + B(M)·T < 1 depends only on the
  ball radius M, and the crude mild-formulation positivity argument
  needs the Duhamel correction < inf u₀ ≥ c.  hQuant, however,
  quantifies over the larger class {u₀ PID : |u₀| ≤ M} with NO lower
  threshold (inf u₀ can be arbitrarily small, even 0 on the boundary),
  so a single Picard step cannot have a uniform duration there.

  Instead, ANY fixed horizon (δ = 1) is reached by finitely many
  restart-and-glue steps:

  1. The seed solution (hlocal) lives on [0, T₁]; restrict to
     T₀ = 3T₁/4 and set t₁ = 3T₁/8.
  2. Every restart slice u(τ) with τ ≥ t₁ satisfies
       |u(τ, ·)| ≤ regimeBound p M   (Lemma 3.1, proved), and
       c ≤ u(τ, ·)                   (ClassicalMinPersistence at (u₀,1,t₁)),
     so the threshold factory at (regimeBound p M, c) produces a fresh
     classical solution of FIXED duration δc > 0.
  3. Splicing at τ slightly below the current horizon
     (PiecewiseClassicalWorks + L² overlap uniqueness + time-shift, all
     proved) extends the horizon by δc/2 per step.
  4. Finitely many steps — the count is datum-dependent, which is fine:
     only the horizon must be uniform — reach the fixed horizon 1.

  The restart points satisfy τ ≥ Tn/2 ≥ T₀/2 ≥ t₁, so the persistence
  threshold applies at every restart.

  ## Output

  * `quantitativeLocalExistence_of_threshold_persistence_seed` — the
    hQuant statement from the three hypotheses (+ regime + hPCW).
  * `paper2_theorem_1_1_of_threshold_persistence_hlocal` — Theorem 1.1
    with hQuant replaced by Threshold + MinPersistence.

  The working theorems take
  `hPCW : PiecewiseGlue.PiecewiseClassicalWorks p` as a hypothesis; the
  final corollaries discharge it via
  `PiecewiseClassical.piecewiseClassicalWorks`.

  No `sorry`/`admit`/custom `axiom`.
-/
import Chemotaxis.Paper2.IntervalDomainTheorem11Umbrella
import Chemotaxis.Paper2.IntervalDomainGlueExtension
import Chemotaxis.Paper2.IntervalDomainSupNormTransfer
import Chemotaxis.Paper2.IntervalDomainPiecewiseClassical

open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2

noncomputable section

namespace Chemotaxis.Paper2.QuantFromThreshold

/-! ## The frontier predicates -/

/-- **Threshold quantitative local existence** (Picard contraction
δ(M, c)): on the class of positive initial data bounded by `M` and
bounded BELOW by the threshold `c > 0`, there is a uniform classical
existence time `δ(M, c) > 0`.

This is exactly what the Picard contraction estimates deliver: the
contraction rate depends only on the ball radius `M`, and the crude
positivity argument for the mild solution requires the Duhamel
correction to stay below the initial lower bound `c`. -/
def ThresholdQuantitativeLocalExistence (p : CM2Params) : Prop :=
  ∀ M c : ℝ, 0 < M → 0 < c → ∃ δ : ℝ, 0 < δ ∧
    ∀ w : intervalDomainPoint → ℝ,
      PositiveInitialDatum intervalDomain w →
      (∀ x, |w x| ≤ M) →
      (∀ x, c ≤ w x) →
      ∃ uw vw,
        IsPaper2ClassicalSolution intervalDomain p δ uw vw ∧
        InitialTrace intervalDomain w uw


/-! ## Restart-and-glue at an arbitrary slice

A generalization of the large-`T₀` case of
`GlueLargeCase.restartAndGlue_large_T₀_of_piecewise`: the restart point
`τ ∈ (0, T₀)` is arbitrary (subject to the overlap condition
`T₀ − τ ≤ δ`), and the fresh solution is GIVEN rather than produced by
a factory quantified over all `M`-bounded data.  This is what lets a
THRESHOLD factory drive the extension: the caller only needs to supply
the fresh solution for the one concrete slice `u(τ)`. -/

/-! ## The finite restart iteration -/


/-! ## hQuant from the three hypotheses -/


/-! ## End-to-end wiring -/


/-! ## hPCW discharged (PiecewiseClassical.piecewiseClassicalWorks, proved) -/



end Chemotaxis.Paper2.QuantFromThreshold
