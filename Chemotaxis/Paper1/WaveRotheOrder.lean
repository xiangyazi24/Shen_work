/-
Order comparison for the implicit traveling-wave step.
-/
import Chemotaxis.Paper1.WaveRotheTrap

open Filter Topology MeasureTheory Real Set

noncomputable section

namespace Chemotaxis.Paper1

variable {c lam : ℝ}

/-! ## 1 — the reaction increment vs. the `λ`-shift (quasi-monotonicity)

The single genuinely-discharged order estimate: on `[0,M]` the reaction
nonlinearity `s ↦ s(1 − s^a)` is `L_rxn`-Lipschitz (`reaction_lipschitz_on_Icc`,
`L_rxn = reactionLip a M`), so for any `λ ≥ L_rxn` and any `w ≤ b` in `[0,M]`,

    `reaction(b) − reaction(w)  ≥  −λ·(b − w)`,

i.e. `λ I + reaction` is monotone increasing.  This is the mechanism by which the
`λ`-shift absorbs the negative part of the reaction increment. -/

/-- **Reaction Lipschitz increment.**  On `[0,M]`, `|reaction(b) − reaction(w)| ≤
reactionLip a M · |b − w|`.  Direct from the committed `LipschitzOnWith`. -/
theorem reaction_increment_abs_le {a M : ℝ} (ha : 1 ≤ a) (hM : 0 ≤ M)
    {w b : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) M) (hb : b ∈ Set.Icc (0 : ℝ) M) :
    |reactionFun a b - reactionFun a w| ≤ reactionLip a M * |b - w| := by
  have hLip := reaction_lipschitz_on_Icc (a := a) (M := M) ha hM
  have hd := hLip.dist_le_mul b hb w hw
  rw [Real.dist_eq, Real.dist_eq] at hd
  rw [Real.coe_toNNReal _ (reactionLip_nonneg ha hM)] at hd
  exact hd


/-! ## 2 — the chemotaxis-plus-step residual obligation

After the reaction increment is absorbed by the `λ`-shift, the defect source
satisfies (pointwise)

    `R_B − R_W ≥ λ·(W − Z) − χ·[∂ₓ(B^m·V') − ∂ₓ(W^m·V')]`,

so `R_W ≤ R_B` is implied by the residual sign

    `λ·(W y − Z y) − χ·[flux_B y − flux_W y] ≥ 0`,

where `flux_W y = (W y)^m · V'(y)`, `flux_B y = (B y)^m · V'(y)`.  This residual
bundles the monotone-step relation (`Z = z_k ≥ z_{k+1} = W`, i.e. `W ≤ Z`, so the
`λ(W−Z)` term is a controllable nonpositive contribution that the chemotaxis
defect must dominate) with the chemotaxis defect's sign on the trapped range.  We
carry it as one explicit predicate — the same discipline as the committed
`ChemotaxisSandwich`. -/


/-! ## 4 — dual: the sub-barrier sub-ordering

Symmetric: for a sub-barrier `A ≤ W` with the dual residual, `R_A ≤ R_W`.  The
reaction part is again quasi-monotonicity (`λ I + reaction` monotone), now applied
to `A ≤ W`; the residual is the dual chemotaxis-plus-step sign. -/


/-! ## Axiom audit -/

section AxiomAudit


end AxiomAudit


end Chemotaxis.Paper1
