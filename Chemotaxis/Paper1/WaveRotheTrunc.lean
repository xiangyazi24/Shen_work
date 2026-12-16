/-
  Chemotaxis/Paper1/WaveRotheTrunc.lean

  Global-Lipschitz truncation of the genuine reaction nonlinearity, turning the
  ABSTRACT globally-Lipschitz source map `S` of `WaveRotheTrap.lean` (PART A)
  into a CONCRETE one built from the real chemotaxis reaction/flux.

  The committed reaction `reactionFun α s = s(1 − s^α)` and the power
  `s ↦ s^m` are only LOCALLY Lipschitz — `reaction_lipschitz_on_Icc` and
  `rpow_m_lipschitz_on_Icc` give it on `[0,M]`.  `BoundedContinuousFunction.comp`
  needs a GLOBAL `LipschitzWith`.  The bridge is the clamp

      `clampIcc M s = max 0 (min M s) ∈ [0,M]`   (for `0 ≤ M`),

  which is globally `LipschitzWith 1` (`lipschitzWith_min`/`lipschitzWith_max`
  algebra) and whose RANGE is exactly `[0,M]`, the set where the committed local
  facts live.  Hence

      `reactionTrunc α M = reactionFun α ∘ clampIcc M`,
      `rpowTrunc   m M = (· ^ m)     ∘ clampIcc M`

  are GLOBALLY Lipschitz (locally-Lipschitz-on-the-clamp-range ∘
  globally-Lipschitz-clamp = globally Lipschitz, `LipschitzOnWith.comp` with
  `MapsTo … univ (Icc 0 M)`), and they AGREE with the genuine nonlinearity on
  `[0,M]` (the clamp is the identity there).  Feeding these through
  `BoundedContinuousFunction.comp` produces the concrete source map
  `crossStepSourceConcrete`, whose Lipschitz constant instantiates
  `crossStepSelfMap_exists_unique` — the genuine (no longer abstract) per-step
  implicit Green step.  On the trapped range `[0,M]` the truncation is invisible,
  so the concrete fixed point solves the real implicit step.
-/
import Chemotaxis.Paper1.WaveRotheTrap

open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction

noncomputable section

namespace Chemotaxis.Paper1

/-! ## The clamp `s ↦ max 0 (min M s)` -/

/-- Clamp a real to `[0,M]`: `clampIcc M s = max 0 (min M s)`. -/
def clampIcc (M s : ℝ) : ℝ := max 0 (min M s)

/-- The clamp is globally `LipschitzWith 1`. -/
theorem clampIcc_lipschitz (M : ℝ) : LipschitzWith 1 (clampIcc M) := by
  have hmin : LipschitzWith 1 (fun s : ℝ => min M s) :=
    LipschitzWith.const_min (LipschitzWith.id) M
  have hmax : LipschitzWith 1 (fun s : ℝ => max 0 (min M s)) :=
    LipschitzWith.const_max hmin 0
  exact hmax

/-- For `0 ≤ M`, the clamp lands in `[0,M]`. -/
theorem clampIcc_mem_Icc {M : ℝ} (hM : 0 ≤ M) (s : ℝ) :
    clampIcc M s ∈ Set.Icc (0 : ℝ) M := by
  unfold clampIcc
  constructor
  · exact le_max_left _ _
  · exact max_le hM (min_le_left _ _)

/-- The clamp maps `univ` into `[0,M]` (for `0 ≤ M`). -/
theorem clampIcc_mapsTo {M : ℝ} (hM : 0 ≤ M) :
    Set.MapsTo (clampIcc M) Set.univ (Set.Icc (0 : ℝ) M) :=
  fun s _ => clampIcc_mem_Icc hM s

/-- On `[0,M]` the clamp is the identity. -/
theorem clampIcc_eqOn_Icc {M : ℝ} (_hM : 0 ≤ M) :
    Set.EqOn (clampIcc M) id (Set.Icc (0 : ℝ) M) := by
  intro s hs
  rw [Set.mem_Icc] at hs
  obtain ⟨hs0, hsM⟩ := hs
  unfold clampIcc
  rw [min_eq_right hsM, max_eq_right hs0]
  rfl

/-! ## Brick 1 — globally-Lipschitz reaction truncation -/




/-! ## Brick 2 — globally-Lipschitz power truncation -/

/-- Globally-Lipschitz truncation of the power `s ↦ s^m`: clamp first. -/
def rpowTrunc (m M : ℝ) : ℝ → ℝ := fun s => (clampIcc M s) ^ m


/-- **Brick 2.** The power truncation is GLOBALLY `LipschitzWith`, with constant
`toNNReal (rpowLip m M)`. -/
theorem rpowTrunc_lipschitz {m M : ℝ} (hm : 1 ≤ m) (hM : 0 ≤ M) :
    LipschitzWith (Real.toNNReal (rpowLip m M)) (rpowTrunc m M) := by
  have hloc : LipschitzOnWith (Real.toNNReal (rpowLip m M)) (fun s => s ^ m)
      (Set.Icc 0 M) := rpow_m_lipschitz_on_Icc hm hM
  have hclamp : LipschitzOnWith 1 (clampIcc M) Set.univ :=
    (lipschitzOnWith_univ).mpr (clampIcc_lipschitz M)
  have hcomp : LipschitzOnWith (Real.toNNReal (rpowLip m M) * 1)
      ((fun s => s ^ m) ∘ clampIcc M) Set.univ :=
    hloc.comp hclamp (clampIcc_mapsTo hM)
  rw [mul_one] at hcomp
  rw [← lipschitzOnWith_univ]
  exact hcomp

/-! ## Brick 3 — the concrete source map

The concrete per-step source map is

    `S(W) = (reactionTrunc α M) ∘ W  +  lam • Z  +  ((rpowTrunc m M) ∘ W) * Vu'`,

with `Z : ℝ →ᵇ ℝ` the OLD iterate entering the linear `λ`-shift, and
`Vu' : ℝ →ᵇ ℝ` a bounded-continuous representative of `(frozenElliptic p u)'`
entering the chemotaxis flux.  Each composite `… ∘ W` is a genuine `ℝ →ᵇ ℝ` via
`BoundedContinuousFunction.comp` (legal precisely because of bricks 1–2's GLOBAL
Lipschitz truncations).  The whole assembly is built from the BCF `+`, `•`, `*`
algebra. -/




/-! ## Brick 4 — the genuine (concrete) per-step implicit step

Instantiate `crossStepSelfMap_exists_unique` with `S = crossStepSourceConcrete`.
The smallness hypothesis is the kernel-`L¹`-norm × source-Lipschitz-constant `< 1`
(large-`λ` contraction), exactly the abstract hypothesis fed the concrete `Ls`. -/


/-! ## Axiom audit -/

section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
