/-
# n-D Brouwer: the Kuhn facet-sharing incidence (K2) on top of the abstract n-D Sperner

This file builds the concrete Kuhn (order) subdivision incidence on top of the committed
`Chemotaxis.Paper1.BrouwerNDim` pieces — the abstract engine `sperner_two_dim_combinatorial`,
the symbolic-`n` heart `heart_count_n`/`hheart_indexed`, and the Kuhn chain
`stepVec`/`chainVZ`/`sum_chainVZ` — mirroring the 2-D template `BrouwerTwoDim`.

## The combinatorial model

A **cell** of the Kuhn subdivision at base `p : Fin (n+1) → ℤ` with step-order
`σ : Equiv.Perm (Fin n)` is the ordered lattice chain `chainVZ p σ : Fin (n+1) → (Fin (n+1) → ℤ)`.
Its `n + 1` vertices are `chainVZ p σ 0, …, chainVZ p σ (last n)`.

A **facet** is obtained by *dropping one vertex index* `t : Fin (n+1)` of a cell; canonically it
is the **set** of the remaining `n` chain vertices, `facetSet (p, σ) t : Finset (Fin (n+1) → ℤ)`.
Using the unordered set as the normal form makes facet equality `DecidableEq`-checkable and
identifies the two cells that share an interior facet.

## The internal-facet partner (the genuine n-D incidence heart)

Dropping an **internal** vertex `t = s.succ` (`0 < t < last`) leaves a chain that is *also* the
drop of the same internal index from the cell with the two surrounding steps swapped,
`σ' = σ * Equiv.swap s.castSucc s.succ` (an adjacent transposition of `Fin n`).  This is the
`partnerPerm` map below; it is the n-D analogue of the 2-D `Up`/`Down` neighbour pairing and
shows every internal facet is shared by *exactly two* distinct cells over the same base.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Combination
import Chemotaxis.Paper1.BrouwerNDim

namespace Chemotaxis.Paper1

open Set Finset Filter Topology

/-! ## Chain vertices and the partner permutation -/





/-! ## The internal-facet partner

Drop an internal vertex `t` (with `1 ≤ t.val ≤ n`).  The two Kuhn steps surrounding it sit at
the `Fin n` positions `a := t-1` and `b := t`.  Swapping `σ` at `a, b` leaves every chain
vertex *except* `chainVZ … t` unchanged, hence leaves the dropped-`t` facet set unchanged. -/



/-- The partner permutation differs from `σ`: an adjacent transposition `swap a b` with
`a ≠ b` is nontrivial, so `σ * swap a b ≠ σ`. -/
theorem partnerPerm_ne {n : ℕ} (σ : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) :
    σ * Equiv.swap a b ≠ σ := by
  intro h
  have hone : Equiv.swap a b = (1 : Equiv.Perm (Fin n)) := by
    have h2 : σ * Equiv.swap a b = σ * 1 := by rw [mul_one]; exact h
    exact mul_left_cancel h2
  have : Equiv.swap a b a = a := by rw [hone]; rfl
  rw [Equiv.swap_apply_left] at this
  exact hab this.symm


/-! ## Evenness from a fixed-point-free involution (the `hinterior` engine)

The partner pairing on the cells bounding an interior facet is a *fixed-point-free involution*.
Such a Finset has even cardinality.  This is the abstract bridge that turns the partner lemma
into the engine's `hinterior` (interior door ⟹ even bounding-cell count). -/

/-- **A Finset closed under a fixed-point-free involution has even cardinality.**  Sums the
constant `1 : ZMod 2` over `s`, pairing each `a` with `g a`: `1 + 1 = 0`, so the total — which
is `(s.card : ZMod 2)` — vanishes, i.e. `s.card` is even. -/
theorem _root_.Decidable.even_card_of_involution {α : Type*} [DecidableEq α]
    (s : Finset α) (g : ∀ a ∈ s, α)
    (hne : ∀ a ha, g a ha ≠ a) (g_mem : ∀ a ha, g a ha ∈ s)
    (hinv : ∀ a ha, g (g a ha) (g_mem a ha) = a) : Even s.card := by
  have hsum : ∑ _x ∈ s, (1 : ZMod 2) = 0 :=
    Finset.sum_involution g (fun a ha => by decide) (fun a ha _ => hne a ha) g_mem hinv
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact ZMod.natCast_eq_zero_iff_even.mp hsum

/-! ## Concrete Kuhn cells and the per-facet partner involution

A **cell** at base `p` is the pair `(p, σ)`.  We fix a base `p` (the internal partner never
changes the base) and work with cells of fixed base, encoded by their permutation
`σ : Equiv.Perm (Fin n)` — a `Fintype` with `DecidableEq`, so `Finset (Equiv.Perm (Fin n))`
is the natural carrier for "the cells of base `p` bounding a given facet".

For a fixed internal drop index `t`, the partner map `σ ↦ σ * swap a b` (with `a,b` the two
positions around `t`) is a fixed-point-free involution: this is precisely the data
`Decidable.even_card_of_involution` consumes, giving `hinterior` for internal facets. -/









end Chemotaxis.Paper1
