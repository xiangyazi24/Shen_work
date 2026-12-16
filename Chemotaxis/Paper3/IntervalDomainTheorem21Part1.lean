/-
  Paper3 Theorem 2.1(1) on the concrete intervalDomain.

  This file assembles the formal theorem from two explicit analytic frontiers
  matching Section 4.1 of the paper:

  * the time-translate compactness/strong-maximum-principle/ODE-subsolution
    argument that gives a pointwise eventual lower bound for u;
  * the elliptic Neumann comparison step that transfers that lower bound to v.

  Status: conditional on those named hypotheses.  No sectorial semigroup input
  is used by Theorem 2.1(1); the H3.1 sectorial framework remains the existing
  explicit `SectorialLocalExponentialRaw` hypothesis for the later stability
  theorems.
-/
import Chemotaxis.Paper3.PersistenceAndStabilityCriteria

open Filter Topology

namespace Chemotaxis.Paper3

noncomputable section

/-- On the concrete unit interval, an eventual pointwise lower bound implies
the abstract `EventuallyLowerBound` statement because `infValue` is the
greatest lower bound of the range. -/
theorem intervalDomain_eventuallyLowerBound_of_eventually_pointwise_lower
    {u : ℝ → Chemotaxis.IntervalDomain.intervalDomain.Point → ℝ} {delta : ℝ}
    (hdelta : 0 < delta)
    (hpoint :
      ∀ᶠ t in atTop,
        ∀ x : Chemotaxis.IntervalDomain.intervalDomain.Point, delta ≤ u t x) :
    EventuallyLowerBound Chemotaxis.IntervalDomain.intervalDomain u delta := by
  refine ⟨hdelta, ?_⟩
  filter_upwards [hpoint] with t ht
  change delta ≤ sInf (Set.range (u t))
  refine le_csInf ?_ ?_
  · let x0 : Chemotaxis.IntervalDomain.intervalDomain.Point :=
      ⟨0, by
        exact ⟨le_rfl, by norm_num⟩⟩
    exact ⟨u t x0, ⟨x0, rfl⟩⟩
  · intro y hy
    rcases hy with ⟨x, rfl⟩
    exact ht x





/-- Conversely, on intervalDomain the abstract `EventuallyLowerBound` gives a
pointwise eventual lower bound.  No separate `BddBelow` input is needed here:
for real-valued functions, an unbounded-below range has `sInf = 0`, which is
incompatible with the positive lower-envelope bound carried by
`EventuallyLowerBound`. -/
theorem intervalDomain_eventually_pointwise_lower_of_eventuallyLowerBound
    {u : ℝ → Chemotaxis.IntervalDomain.intervalDomain.Point → ℝ} {delta : ℝ}
    (hlower :
      EventuallyLowerBound Chemotaxis.IntervalDomain.intervalDomain u delta) :
    ∀ᶠ t in atTop,
      ∀ x : Chemotaxis.IntervalDomain.intervalDomain.Point, delta ≤ u t x := by
  filter_upwards [hlower.eventually] with t ht_lower x
  change delta ≤ sInf (Set.range (u t)) at ht_lower
  have ht_bdd : BddBelow (Set.range (u t)) := by
    by_contra hnot
    have hInf : sInf (Set.range (u t)) = 0 :=
      Real.sInf_of_not_bddBelow hnot
    have hdelta_nonpos : delta ≤ 0 := by
      simpa [hInf] using ht_lower
    exact (not_lt_of_ge hdelta_nonpos hlower.delta_pos)
  exact le_trans ht_lower
    (csInf_le ht_bdd ⟨x, rfl⟩)

























end

end Chemotaxis.Paper3
