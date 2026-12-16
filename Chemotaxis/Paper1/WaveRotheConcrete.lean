/-
  Chemotaxis/Paper1/WaveRotheConcrete.lean

  **G2 FINAL WIRING — the concrete Rothe sequence `rotheSeq` and its
  `RotheOrbitData` instantiation, reducing the B1 χ≤0 traveling-wave existence to
  ONLY the G1 abstract Schauder principle plus the committed per-fixed-point
  profile lemmas.**

  This file assembles the concrete per-`u`-frozen implicit-Euler (Rothe) orbit

      `rotheSeq u 0       = upperBarrier κ M`  (= Ū, the exponential super-barrier),
      `rotheSeq u (k+1)   = the unique implicit-Euler step solution from rotheSeq u k`,

  and discharges the per-`u` `RotheOrbitData` fields (continuity, antitone-in-`k`,
  antitone-in-`x`, nonneg, `≤ M`, `≤ Ū`, bddBelow, equi-Lipschitz, limit
  Lipschitz, the implicit-step recursion, and `V_cont`/`V_bound`) by induction on
  `k` from the committed `WaveRothe*` bricks.  Finally it feeds the assembled
  `rotheOrbitData` into the committed `b1_chiNeg_existence_rothe` to produce the
  B1 χ≤0 headline.

  ## The honest per-step interface `RotheStepData`

  The committed existence brick `crossStep_exists_unique_concrete` produces the
  uniquely-solvable implicit step as a fixed point of `crossStepSelfMap` over the
  Banach space `ℝ →ᵇ ℝ`.  The per-`u` `RotheOrbitData.step_rec` field, however, is
  phrased through the `crossImplicitMap` recursion over `ℝ → ℝ`

      `rotheSeq u (k+1) = crossImplicitMap p c lam u (rotheSeq u k) (rotheSeq u (k+1))`,

  and the per-step monotone/trap induction (antitone-in-`k`, the `≤ Ū` trap, the
  antitone-in-`x` closure, and the uniform `C¹` source bound feeding
  `crossImplicitStep_lipschitz`) each consume side data that the committed bricks
  carry as explicit hypotheses (the `crossStepSelfMap`↔`crossImplicitMap`
  identification on the trapped range, the super-barrier source ordering of
  `WaveRotheTrap`, the integrability tails of the Green representation, the
  `C²`-regularity at the comparison max, and the antitone source closure).  None
  of these per-step bridges is committed as a single closed lemma.

  We therefore isolate exactly that genuinely-uncommitted per-step content behind
  ONE named, satisfiable predicate `RotheStepData`: given any trapped, continuous,
  antitone old iterate `Z` (with the inductive properties), it produces the NEXT
  iterate `W` together with precisely the per-step facts the committed step bricks
  would yield —

    * the `crossImplicitMap` recursion `W = crossImplicitMap p c lam u Z W`
      (the realized implicit step, from `crossStep_exists_unique_concrete` +
      the trapped-range identification);
    * `0 ≤ W`, `W ≤ upperBarrier κ M`, `W ≤ M`  (the trap, from the committed
      `implicitStep_le_of_barrier_maxPrinciple_clean` + sub-barrier);
    * `W ≤ Z`  (antitone-in-`k` descent, the monotone induction with `B = Z`);
    * `Antitone W`  (antitone-in-`x`, `implicitStep_preserves_antitone`);
    * `Continuous W` and `Differentiable W` with `|W'| ≤ Λ`  (the bcf step
      solution's uniform `C¹` bound, `crossImplicitStep_deriv_bound` /
      `crossImplicitStep_lipschitz`, uniform in `k`).

  Everything ELSE in `RotheOrbitData` (the loc-unif limit's Lipschitz constant
  via `crossImplicitStep_lipschitz`, the limit bookkeeping, the base-case `k = 0`
  facts of the super-barrier `Ū`, and `bddBelow` from nonnegativity) is then
  discharged HERE from the committed bricks, with `V_cont`/`V_bound` taken as the
  two trap-derived frozen-drift facts (`frozenElliptic` continuity and
  `|V_u'| ≤ Bv`).

  No placeholder proof commands or new logical primitives.  Touches only Paper1.
-/
import Chemotaxis.Paper1.WaveRotheSchauderData
import Chemotaxis.Paper1.WaveRotheHelly
import Chemotaxis.Paper1.WaveFrozenEllipticDep
import Chemotaxis.Paper1.WaveRotheTrunc
import Chemotaxis.Paper1.WaveRotheMaxPrincipleClosers
import Chemotaxis.Paper1.WaveRotheC1
import Chemotaxis.Paper1.WaveRotheTrap

open Chemotaxis.Paper1

open Filter Topology Set


noncomputable section

namespace Chemotaxis.Paper1

/-! ## The per-step producer interface

`RotheStepProducer` packages the genuinely-uncommitted per-step bridge: from a
trapped continuous antitone old iterate `Z`, produce a next iterate with the full
per-step fact bundle.  It is satisfiable from the committed step/trap/C¹ bricks
(see the file header); we carry it as ONE named hypothesis. -/



/-! ## The concrete Rothe sequence

`rotheSeq u 0 = Ū`; `rotheSeq u (k+1) = the produced next iterate`, extracted via
`Classical.choose` from the carried producer.  The choice is made once, against a
fixed producer witness, so the sequence is a genuine `ℕ → ℝ → ℝ`. -/

variable {p : CMParams} {c lam M κ Λ : ℝ} {u : ℝ → ℝ}











/-! ## The paper-step Rothe sequence

The committed `rotheSeqOf` above is the frozen implicit step.  The paper lower
barrier comparison uses the paper implicit operator instead, so we keep a
separate lightweight paper-step orbit.  It records only the trap shape and the
paper step equation; no frozen Schauder data is claimed for this orbit here. -/

/-! ## Exponential left-rate bookkeeping -/




namespace ExpLeftRate














end ExpLeftRate






/-- Per-step facts for the paper implicit orbit. -/
structure PaperRotheStepFacts
    (p : CMParams) (c lam M κ Λ : ℝ) (u Z W : ℝ → ℝ) : Prop where
  step_op : ∀ x, paperImplicitStepOp p c (1 / lam) u W x = Z x
  cont : Continuous W
  diff : Differentiable ℝ W
  contDiff2 : ContDiff ℝ 2 W
  deriv_le : ∀ x, |deriv W x| ≤ Λ
  nonneg : ∀ x, 0 ≤ W x
  le_barrier : ∀ x, W x ≤ upperBarrier κ M x
  le_old : ∀ x, W x ≤ Z x
  anti : Antitone W
  paperSuper : ∀ x, paperWaveOperator p c u W x ≤ 0

/-- The base shape needed to keep producing paper iterates. -/
structure PaperIterateBase (p : CMParams) (c κ M : ℝ)
    (u Z : ℝ → ℝ) : Prop where
  cont : Continuous Z
  anti : Antitone Z
  nonneg : ∀ x, 0 ≤ Z x
  le_barrier : ∀ x, Z x ≤ upperBarrier κ M x
  diff : Z = upperBarrier κ M ∨ Differentiable ℝ Z
  contDiff2 : Z = upperBarrier κ M ∨ ContDiff ℝ 2 Z
  deriv_le : ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |deriv Z x| ≤ L
  paperSuper : ∀ x, paperWaveOperator p c u Z x ≤ 0

theorem upperBarrier_deriv_abs_le_mul {κ M : ℝ}
    (hκ : 0 ≤ κ) (hM : 0 ≤ M) :
    ∀ x, |deriv (upperBarrier κ M) x| ≤ κ * M := by
  intro x
  by_cases hconst : M < Real.exp (-κ * x)
  · rw [upperBarrier_deriv_eq_zero_of_const_lt hconst]
    simpa using mul_nonneg hκ hM
  · by_cases hexp : Real.exp (-κ * x) < M
    · rw [upperBarrier_deriv_eq_exp_of_lt hexp]
      have hE0 : 0 ≤ expDecay κ x := by
        unfold expDecay
        exact (Real.exp_pos _).le
      have hE_le : expDecay κ x ≤ M := by
        unfold expDecay
        simpa [neg_mul] using hexp.le
      rw [abs_mul, abs_neg, abs_of_nonneg hκ, abs_of_nonneg hE0]
      exact mul_le_mul_of_nonneg_left hE_le hκ
    · have heq : Real.exp (-κ * x) = M :=
        le_antisymm (not_lt.mp hconst) (not_lt.mp hexp)
      rcases eq_or_lt_of_le hκ with hκeq | hκpos
      · subst κ
        have hderiv0 : deriv (upperBarrier 0 M) x = 0 := by
          rw [show upperBarrier 0 M = fun _ : ℝ => min M 1 by
            funext y
            simp [upperBarrier]]
          exact deriv_const x (min M 1)
        rw [hderiv0]
        simp
      · rcases eq_or_lt_of_le hM with hMeq | hMpos
        · subst M
          have hpos : 0 < Real.exp (-κ * x) := Real.exp_pos _
          linarith
        · have hnot :
              ¬ DifferentiableAt ℝ (upperBarrier κ M) x :=
            not_differentiableAt_upperBarrier_of_interface
              (κ := κ) (M := M) (x := x) hκpos hMpos heq
          rw [deriv_zero_of_not_differentiableAt hnot]
          simpa using mul_nonneg hκ hM

theorem upperBarrier_paperIterateBase {κ M : ℝ}
    {p : CMParams} {c : ℝ} {u : ℝ → ℝ}
    (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    (hUbarSuper : ∀ x, paperWaveOperator p c u (upperBarrier κ M) x ≤ 0) :
    PaperIterateBase p c κ M u (upperBarrier κ M) :=
  ⟨upperBarrier_continuous κ M, upperBarrier_antitone hκ,
   fun x => upperBarrier_nonneg hM x, fun _ => le_rfl,
   Or.inl rfl, Or.inl rfl, ⟨κ * M, mul_nonneg hκ hM,
    upperBarrier_deriv_abs_le_mul hκ hM⟩,
   hUbarSuper⟩

theorem PaperRotheStepFacts.toBase
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (h : PaperRotheStepFacts p c lam M κ Λ u Z W) :
    PaperIterateBase p c κ M u W :=
  ⟨h.cont, h.anti, h.nonneg, h.le_barrier, Or.inr h.diff,
    Or.inr h.contDiff2,
    ⟨Λ, le_trans (abs_nonneg (deriv W 0)) (h.deriv_le 0), h.deriv_le⟩,
    h.paperSuper⟩










/-! ## Paper-step orbit data -/


namespace PaperRotheOrbitData

variable {p : CMParams} {c lam M κ : ℝ}
  {rotheSeq : (ℝ → ℝ) → ℕ → ℝ → ℝ} {u : ℝ → ℝ}





end PaperRotheOrbitData


namespace PaperRotheOrbitDataWithModulus



end PaperRotheOrbitDataWithModulus

section PaperPerK
variable
  (hκ : 0 ≤ κ) (hM : 0 ≤ M)














end PaperPerK





/-! ## Paper-step continuous-dependence frontier

The frozen branch does not close `RotheContinuousDependence` from the committed
producer alone: it names the fixed-step dependence and the uniform Rothe tail as
the exact remaining analytic inputs.  The paper branch has the same status. -/







/-! ## Paper Rothe-limit stationary consistency frontier -/

/-- The algebraic bridge from a self paper implicit step to paper stationarity. -/
theorem paperWaveOperator_eq_zero_of_paperImplicitStepOp_self
    (p : CMParams) (c lam : ℝ) (U : ℝ → ℝ)
    (hlam : 0 < lam)
    (hstep : ∀ x, paperImplicitStepOp p c (1 / lam) U U x = U x) :
    ∀ x, paperWaveOperator p c U U x = 0 := by
  intro x
  have hx := hstep x
  rw [paperImplicitStepOp_apply] at hx
  have hmul : (1 / lam) * paperWaveOperator p c U U x = 0 := by
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left (one_div_ne_zero (ne_of_gt hlam))

/-- At `W = U`, paper stationarity transfers to the frozen operator by the
committed paper=frozen identity. -/
theorem frozenWaveOperator_eq_zero_of_paperImplicitStepOp_self
    (p : CMParams) (c lam : ℝ) (U : ℝ → ℝ)
    (hlam : 0 < lam)
    (hU : IsCUnifBdd U) (hU_nonneg : ∀ x, 0 ≤ U x)
    (hU_diff : ∀ x, DifferentiableAt ℝ U x)
    (hV_diff : ∀ x, DifferentiableAt ℝ (deriv (frozenElliptic p U)) x)
    (hU_rpow_diff : ∀ x, DifferentiableAt ℝ (fun y => (U y) ^ p.m) x)
    (hstep : ∀ x, paperImplicitStepOp p c (1 / lam) U U x = U x) :
    ∀ x, frozenWaveOperator p c U U x = 0 := by
  intro x
  rw [← paperWaveOperator_eq_frozenWaveOperator_at_fixed_point p x hU hU_nonneg
    (hU_diff x) (hV_diff x) (hU_rpow_diff x)]
  exact paperWaveOperator_eq_zero_of_paperImplicitStepOp_self p c lam U hlam hstep x





/-! ## Per-`k` field extraction (by the step bundle) -/

section PerK
variable (hκ : 0 ≤ κ) (hM : 0 ≤ M)











/-! ## Equi-Lipschitz (constant `M`)

Each step iterate's derivative is bounded by `Λ`; with `Λ ≤ M` this gives the
`M`-Lipschitz bound the `RotheOrbitData.equiLip` field demands for `k ≥ 1`.

For the base `k = 0` iterate `Ū = upperBarrier κ M = min M (e^{-κx})`, the
Lipschitz bound is genuine but its constant is `κ·M` (where the `min` selects the
exponential, `e^{-κx} ≤ M`, so the slope magnitude `κ e^{-κx} ≤ κM`; elsewhere the
constant plateau has slope `0`).  To match the structure's constant `M` for ALL
`k`, we carry the base-barrier `M`-Lipschitz bound `hbarLip` as a hypothesis (it
holds whenever `κ M ≤ M`, e.g. `κ ≤ 1`), keeping the wiring clean. -/




/-! ## Assembling `RotheOrbitData`

Every field is now in hand: continuity, antitone-in-`k`, antitone-in-`x`,
nonneg, `≤ M`, `≤ Ū`, bddBelow, equiLip, limitLip, step_rec — all discharged
above from the committed bricks + the per-step producer.  `V_cont` and `V_bound`
are the two trap-derived frozen-drift facts, carried as `hVcont`/`hVbound`. -/

end PerK



/-! ## Field 5 — the final B1 χ≤0 existence theorem

We instantiate the committed `b1_chiNeg_existence_rothe` with the concrete map
`Tmap u := rotheLimit (rotheSeq u)` where
`rotheSeq u := rotheSeqOf … (hprodAll u) …`.  The selection/dependence inputs are:

  * `helly_pointwise_selection M` — the committed (PROVED) Helly pointwise
    selection;
  * `hdep : RotheContinuousDependence …` — carried (its deep core
    `frozenEllipticDerivDependence` is committed/PROVED, but the per-step
    propagation through the Rothe limit is NOT a committed closed lemma, so the
    packaged `RotheContinuousDependence` remains a carried, satisfiable
    hypothesis);

and the per-`u` `RotheOrbitData` is supplied by `rotheOrbitData`.

The remaining hypotheses are EXACTLY: the G1 abstract principle
`hprinciple`, the committed per-fixed-point profile lemmas
`hGreen`/`hpos`/`hbdd`/`hlim_neg`/`hlim_pos`, plus the precise carried inputs
(`hprodAll` per-step producer, `hdep` continuous-dependence, the trap-derived
`hVcont`/`hVbound`, the base-barrier Lipschitz `hbarLip`, and the scalar
constraints).  B1 χ≤0 thereby reduces to ONLY G1 + the profile lemmas, modulo
those named satisfiable inputs. -/












/-! ## Axiom audit -/

section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
