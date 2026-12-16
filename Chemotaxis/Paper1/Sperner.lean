/-
# Sperner's Lemma (combinatorial foundation of Brouwer's fixed point theorem)

Mathlib v4.29.1 has only the *antichain* Sperner theorem (`IsAntichain.sperner`,
`Mathlib/Combinatorics/SetFamily/LYM.lean`); it does **not** have the topological /
combinatorial Sperner lemma that underlies Brouwer.  This file builds it from scratch.

## Contents

* `Chemotaxis.Paper1.sperner_one_dim` — the 1-D Sperner lemma (= discrete IVT):
  for a 2-labeling `ℓ : Fin (n+1) → Fin 2` of a path with `ℓ 0 = 0`, `ℓ last = 1`,
  the number of "rainbow" edges `{i, i+1}` with `ℓ i ≠ ℓ (i+1)` is **odd**
  (so in particular `≥ 1`).  Proved by a parity-telescoping argument in `ZMod 2`.

* `Chemotaxis.Paper1.sperner_one_dim_exists` — the existential corollary (a rainbow
  edge exists), the form directly consumed by the 1-D Brouwer / IVT argument.

The 2-D / n-D combinatorial Sperner lemma is the genuine Brouwer foundation; see the
report accompanying this file for the precise next brick (an abstract simplicial
complex with a coloring + the boundary "door"-counting parity argument).
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace Chemotaxis.Paper1

open Finset

/-! ## 1-D Sperner lemma -/








/-! ## 2-D combinatorial Sperner lemma

We give the *combinatorial* 2-D Sperner lemma — the form Brouwer's fixed point theorem
actually consumes.  A triangulation of a triangle is modelled abstractly as a finite set
of "triangles" `T` together with a finite set of "edges" `E`, an incidence relation
`bounds : Δ → ε → Prop` (which edges bound a triangle), a 3-colouring captured by the
*door* predicate `isDoor : ε → Prop` (an edge whose two endpoints carry colours `0` and
`1`), and a *rainbow* predicate `isRainbow : Δ → Prop` (a triangle carrying all three
colours).  The geometry enters through three hypotheses, each of which is a *local*,
checkable fact about a triangulation:

* `hheart` — for each triangle, its number of door-edges is odd **iff** it is rainbow.
  (This is the genuine combinatorial heart; see `doorCount_odd_iff_rainbow`, proved by
  exhausting the `3^3` colourings of a triple.)
* `hinterior` / `hboundary` — each door bounds an even number of triangles unless it is a
  *boundary* door, and there are an odd number of boundary doors (the latter is exactly
  the 1-D Sperner lemma applied to the bottom edge — `sperner_one_dim`).

The conclusion is that the number of **rainbow triangles is odd**, hence `≥ 1`. -/





/-- **Abstract 2-D combinatorial Sperner lemma.**  Given a triangulation (`T` triangles,
`E` edges) with a door predicate and a rainbow predicate satisfying the local heart
identity, the even-interior / odd-boundary door incidence, and an odd boundary-door count,
the number of rainbow triangles is **odd** (in particular there is a rainbow triangle). -/
theorem sperner_two_dim_combinatorial
    {Δ ε : Type*}
    (T : Finset Δ) (E : Finset ε)
    (bounds : Δ → ε → Prop) [DecidableRel bounds]
    (isDoor : ε → Prop) [DecidablePred isDoor]
    (isBoundary : ε → Prop) [DecidablePred isBoundary]
    (isRainbow : Δ → Prop) [DecidablePred isRainbow]
    -- heart: a triangle's door-edge count is odd iff it is rainbow
    (hheart : ∀ t ∈ T, Odd (E.filter (fun e => bounds t e ∧ isDoor e)).card ↔ isRainbow t)
    -- each non-boundary door bounds an even number of triangles
    (hinterior : ∀ e ∈ E, isDoor e → ¬ isBoundary e →
        Even (T.filter (fun t => bounds t e)).card)
    -- each boundary door bounds an odd number of triangles
    (hboundaryOdd : ∀ e ∈ E, isDoor e → isBoundary e →
        Odd (T.filter (fun t => bounds t e)).card)
    -- the number of boundary doors is odd (= 1-D Sperner on the bottom edge)
    (hboundaryCount : Odd (E.filter (fun e => isDoor e ∧ isBoundary e)).card) :
    Odd (T.filter isRainbow).card := by
  classical
  -- Restrict the incidence relation to door-edges.
  set r : Δ → ε → Prop := fun t e => bounds t e ∧ isDoor e with hr
  -- Double-count incidences `(t, e)` with `t ∈ T`, `e ∈ E`, `e` a door bounding `t`.
  have hswap :
      ∑ t ∈ T, (E.filter (r t)).card = ∑ e ∈ E, (T.filter (fun t => r t e)).card := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (r := r) (s := T) (t := E)
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using this
  -- Work modulo 2 (in `ZMod 2`): a `card` is odd iff its cast is `1`.
  -- LHS parity: number of triangles with an odd door-count = number of rainbow triangles.
  have hLHS : (∑ t ∈ T, (E.filter (r t)).card : ZMod 2)
      = ((T.filter isRainbow).card : ZMod 2) := by
    rw [natCast_card_filter isRainbow T]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    -- (E.filter (r t)).card mod 2 = indicator of rainbow t
    have hiff : Odd (E.filter (r t)).card ↔ isRainbow t := hheart t ht
    by_cases hR : isRainbow t
    · simp only [hR, if_true]
      have : Odd (E.filter (r t)).card := hiff.mpr hR
      exact ZMod.natCast_eq_one_iff_odd.mpr this
    · simp only [hR, if_false]
      have hEven : ¬ Odd (E.filter (r t)).card := fun h => hR (hiff.mp h)
      rw [Nat.not_odd_iff_even] at hEven
      exact ZMod.natCast_eq_zero_iff_even.mpr hEven
  -- RHS parity: each door bounds (interior: even, boundary: odd) triangles; non-doors give 0.
  have hRHS : (∑ e ∈ E, (T.filter (fun t => r t e)).card : ZMod 2)
      = ((E.filter (fun e => isDoor e ∧ isBoundary e)).card : ZMod 2) := by
    rw [natCast_card_filter (fun e => isDoor e ∧ isBoundary e) E]
    refine Finset.sum_congr rfl (fun e he => ?_)
    by_cases hd : isDoor e
    · by_cases hb : isBoundary e
      · -- boundary door: odd count, indicator 1
        simp only [hd, hb, and_true, if_true]
        have : Odd (T.filter (fun t => r t e)).card := by
          have : (T.filter (fun t => r t e)) = (T.filter (fun t => bounds t e)) := by
            apply Finset.filter_congr; intro t _; simp [hr, hd]
          rw [this]; exact hboundaryOdd e he hd hb
        exact ZMod.natCast_eq_one_iff_odd.mpr this
      · -- interior door: even count, indicator 0
        simp only [hd, hb, and_false, if_false]
        have hEven : Even (T.filter (fun t => r t e)).card := by
          have : (T.filter (fun t => r t e)) = (T.filter (fun t => bounds t e)) := by
            apply Finset.filter_congr; intro t _; simp [hr, hd]
          rw [this]; exact hinterior e he hd hb
        exact ZMod.natCast_eq_zero_iff_even.mpr hEven
    · -- non-door: r t e false, count 0, indicator 0
      simp only [hd, false_and, if_false]
      have hzero : (T.filter (fun t => r t e)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro t _; simp [hr, hd]
      rw [hzero, Finset.card_empty, Nat.cast_zero]
  -- Cast the double-count identity into `ZMod 2`.
  have hswapZ : (∑ t ∈ T, (E.filter (r t)).card : ZMod 2)
      = (∑ e ∈ E, (T.filter (fun t => r t e)).card : ZMod 2) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, hswap]
  -- Combine: rainbow count ≡ boundary-door count ≡ 1 (mod 2).
  have key : ((T.filter isRainbow).card : ZMod 2)
      = ((E.filter (fun e => isDoor e ∧ isBoundary e)).card : ZMod 2) := by
    rw [← hLHS, hswapZ, hRHS]
  have hbd : ((E.filter (fun e => isDoor e ∧ isBoundary e)).card : ZMod 2) = 1 :=
    ZMod.natCast_eq_one_iff_odd.mpr hboundaryCount
  rw [hbd] at key
  exact ZMod.natCast_eq_one_iff_odd.mp key

end Chemotaxis.Paper1
