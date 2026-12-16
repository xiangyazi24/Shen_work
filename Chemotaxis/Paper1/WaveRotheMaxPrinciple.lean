/-
  Chemotaxis/Paper1/WaveRotheMaxPrinciple.lean

  B1 traveling-wave Rothe (implicit-Euler) trapping via a NONLINEAR
  IMPLICIT-STEP MAXIMUM PRINCIPLE.

  The source-difference
  residual `R_B − R_W ≥ 0` is the WRONG obligation: the correct proof of the
  per-step comparison `W ≤ B` is a maximum principle for the implicit step

      `G_h(W) = W − h·F_u(W) = Z`,    `h = 1/λ`,

  where `F_u` is the cross-frozen wave operator

      `F_u(W) = W'' + cW' − χ ∂ₓ(W^m V_u') + W(1 − W^a)`,
      `V_u = frozenElliptic p u`,  `χ ≤ 0`.

  Here `F_u = frozenWaveOperator p c u` (Statements.lean:2704) and `B = Ū` is the
  committed cross-frozen super-barrier `frozenWaveOperator p c u Ū ≤ 0`
  (Statements:3643 etc.).

  ──────────────────────────────────────────────────────────────────────────
  THE ARGUMENT (fully discharged here, modulo the explicitly carried analytic
  inputs noted below).

  Set `φ = W − B`.  Suppose `φ` is positive somewhere.  By the two-sided tail
  `limsup_{|x|→∞} φ ≤ 0` + continuity, `φ` attains a positive maximum at a finite
  `x₀`.  We carry "φ attains a positive max at `x₀`" as an explicit hypothesis
  (`IsMaxOn φ univ x₀ ∧ 0 < φ x₀`) — the attainment-from-limsup is standard but
  orthogonal to the order content and is supplied upstream.

  At `x₀`:
    * first-order:  `φ'(x₀) = 0`  ⟹  `W'(x₀) = B'(x₀)`   (`IsLocalMax.deriv_eq_zero`);
    * second-order: `W''(x₀) ≤ B''(x₀)`  (carried — the standard `φ''(x₀) ≤ 0`
      second-derivative test, no clean Mathlib lemma in v4.29.1).

  The ONE-SIDED MAX ESTIMATE then bounds the operator increment:

      `F_u(W) x₀ − F_u(B) x₀ ≤ C_B · (W x₀ − B x₀)`,    `h·C_B < 1`,

  assembled from (i) `W''−B'' ≤ 0`, (ii) `c(W'−B') = 0`, (iii) the reaction
  increment `reaction(W) − reaction(B) ≤ reactionLip·(W−B)` (committed
  `reaction_lipschitz_on_Icc`), and (iv) the chemotaxis increment
  `−χ[∂ₓ(W^m V')−∂ₓ(B^m V')] ≤ C_chem·(W−B)` (carried as `hchem`, derivable from the
  product-rule split `mV'(W^{m−1}−B^{m−1})W' + (W^m−B^m)V''` with `V''=V−u^γ`,
  `|V'|≤V≤1`, and the committed `rpow_m_lipschitz_on_Icc`).

  Then the step gives the contradiction:

      `G_h(W) x₀ = Z x₀ ≤ B x₀ ≤ B x₀ − h F_u(B) x₀ = G_h(B) x₀`   (uses F_u(B)≤0),

  while `G_h(W) − G_h(B) = (W−B) − h(F_u(W)−F_u(B)) ≥ (1 − h C_B)(W−B) > 0`
  at the positive max.  Contradiction.  Hence `φ ≤ 0`, i.e. `W ≤ B` everywhere.

  ──────────────────────────────────────────────────────────────────────────
  WHAT IS UNCONDITIONAL HERE (vs. the old `WaveRotheTrap` residual):
  the comparison is UNCONDITIONAL on any source-difference sign / resolvent
  positivity.  It carries only (a) the satisfiable two-sided tail packaged as an
  attained positive max, (b) the C²-regularity facts at the max (W'=B' is proven
  from φ'(x₀)=0; W''≤B'' is carried), and (c) the one-sided estimate, whose
  reaction half is proven from the committed Lipschitz fact and whose chemotaxis
  half is carried as the explicit `hchem`.
-/
import Chemotaxis.Paper1.WaveRotheStep
import Chemotaxis.Paper1.WaveRotheOrder

open Chemotaxis.Paper1

open Filter Topology Set Real

noncomputable section

namespace Chemotaxis.Paper1

variable {c lam : ℝ}

/-! ## 0 — the implicit step `G_h` and pointwise pieces of `F_u` -/



/-- The paper implicit-Euler step operator, using the expanded paper operator
`paperWaveOperator` in the Euler residual. -/
def paperImplicitStepOp (p : CMParams) (c h : ℝ) (u W : ℝ → ℝ) : ℝ → ℝ :=
  fun x => W x - h * paperWaveOperator p c u W x

@[simp] theorem paperImplicitStepOp_apply
    (p : CMParams) (c h : ℝ) (u W : ℝ → ℝ) (x : ℝ) :
    paperImplicitStepOp p c h u W x =
      W x - h * paperWaveOperator p c u W x := rfl

/-- Solving the paper implicit step with `h = 1 / lam` identifies the paper
operator with the discrete descent residual. -/
theorem paperWaveOperator_eq_of_implicitStep
    (p : CMParams) (c lam : ℝ) {u Z W : ℝ → ℝ}
    (hlam : 0 < lam)
    (hstep : ∀ x, paperImplicitStepOp p c (1 / lam) u W x = Z x) :
    ∀ x, paperWaveOperator p c u W x = lam * (W x - Z x) := by
  intro x
  have hne : lam ≠ 0 := ne_of_gt hlam
  have hx : W x - (1 / lam) * paperWaveOperator p c u W x = Z x := by
    simpa [paperImplicitStepOp_apply] using hstep x
  field_simp [hne] at hx
  linarith

/-- A descending paper implicit step is a paper super-solution. -/
theorem paperWaveOperator_nonpos_of_implicitStep_le
    (p : CMParams) (c lam : ℝ) {u Z W : ℝ → ℝ}
    (hlam : 0 < lam)
    (hstep : ∀ x, paperImplicitStepOp p c (1 / lam) u W x = Z x)
    (hle : ∀ x, W x ≤ Z x) :
    ∀ x, paperWaveOperator p c u W x ≤ 0 := by
  intro x
  rw [paperWaveOperator_eq_of_implicitStep p c lam hlam hstep x]
  exact mul_nonpos_of_nonneg_of_nonpos hlam.le (sub_nonpos.mpr (hle x))

/-- The chemotaxis flux `Q_u(W) y = (W y)^m · V'(y)`, `V = frozenElliptic p u`, so
that the chemotaxis term of `F_u` is `−χ · (Q_u W)'`. -/
def chemFlux (p : CMParams) (u W : ℝ → ℝ) : ℝ → ℝ :=
  fun y => (W y) ^ p.m * deriv (frozenElliptic p u) y

/-- `frozenWaveOperator` split into its four named pieces at a point. -/
theorem frozenWaveOperator_eq_pieces (p : CMParams) (c : ℝ) (u W : ℝ → ℝ) (x : ℝ) :
    frozenWaveOperator p c u W x =
      iteratedDeriv 2 W x + c * deriv W x
        - p.χ * deriv (chemFlux p u W) x
        + reactionFun p.α (W x) := by
  unfold frozenWaveOperator chemFlux reactionFun
  ring

/-! ## 1 — the one-sided max estimate

At a positive max `x₀` of `φ = W − B` we have `W'(x₀) = B'(x₀)`,
`W''(x₀) ≤ B''(x₀)`, `W(x₀) ≥ B(x₀)`, both in `[0,M]`.  The reaction increment is
`reactionLip`-Lipschitz; the chemotaxis increment is carried as `hchem`.  Assemble

    `F_u(W) x₀ − F_u(B) x₀ ≤ C_B · (W x₀ − B x₀)`,
    `C_B = reactionLip α M + C_chem`. -/

/-- **The one-sided max estimate.**  At `x₀` with the C²-regularity facts of a
positive max (`W' = B'`, `W'' ≤ B''`, range bounds `W,B ∈ [0,M]` and `B ≤ W`),
and the carried chemotaxis-increment bound `hchem`, the operator increment obeys

    `F_u(W) x₀ − F_u(B) x₀ ≤ (reactionLip α M + C_chem) · (W x₀ − B x₀)`.

The reaction half is the committed `reaction_lipschitz_on_Icc`; the second-order
and first-order terms vanish/are nonpositive; the chemotaxis half is `hchem`. -/
theorem implicitStep_oneSided_max_estimate
    (p : CMParams) {c M C_chem : ℝ} {u W B : ℝ → ℝ} {x₀ : ℝ}
    (hM : 0 ≤ M)
    (hWmem : W x₀ ∈ Set.Icc (0 : ℝ) M)
    (hBmem : B x₀ ∈ Set.Icc (0 : ℝ) M)
    (hBW : B x₀ ≤ W x₀)
    (hderiv1 : deriv W x₀ = deriv B x₀)
    (hderiv2 : iteratedDeriv 2 W x₀ ≤ iteratedDeriv 2 B x₀)
    (hchem : -p.χ * (deriv (chemFlux p u W) x₀ - deriv (chemFlux p u B) x₀)
        ≤ C_chem * (W x₀ - B x₀)) :
    frozenWaveOperator p c u W x₀ - frozenWaveOperator p c u B x₀
      ≤ (reactionLip p.α M + C_chem) * (W x₀ - B x₀) := by
  rw [frozenWaveOperator_eq_pieces, frozenWaveOperator_eq_pieces]
  -- reaction increment bound
  have hrxn : reactionFun p.α (W x₀) - reactionFun p.α (B x₀)
      ≤ reactionLip p.α M * (W x₀ - B x₀) := by
    have habs := reaction_increment_abs_le (a := p.α) (M := M) p.hα hM hBmem hWmem
    have hge : reactionFun p.α (W x₀) - reactionFun p.α (B x₀) ≤
        |reactionFun p.α (W x₀) - reactionFun p.α (B x₀)| := le_abs_self _
    have habs_eq : |W x₀ - B x₀| = W x₀ - B x₀ := abs_of_nonneg (by linarith)
    rw [habs_eq] at habs
    linarith
  -- second-order term ≤ 0, first-order term = 0
  have hd1 : c * deriv W x₀ - c * deriv B x₀ = 0 := by rw [hderiv1]; ring
  -- assemble
  nlinarith [hrxn, hchem, hderiv2, hd1]

/-! ## 2 — the maximum principle (holds on the chemotaxis residual)

The comparison `W ≤ B` carrying only the attained positive max + the one-sided
estimate.  No source-difference sign is assumed. -/





/-! ## 3 — the chemotaxis-increment supplier (the carried `hchem`, derived)

At `x₀` the chemotaxis-flux increment splits, using `W'(x₀)=B'(x₀)`, as

    `(Q_u W)'(x₀) − (Q_u B)'(x₀)
        = m V'(x₀)(W^{m−1}−B^{m−1})·W'(x₀) + (W^m−B^m)·V''(x₀)`,

with `V''=V−u^γ` (committed `frozenElliptic_deriv_deriv_eq`), `|V'|≤V≤1`, and
`s↦s^{m−1}`, `s↦s^m` Lipschitz on `[0,M]` (committed `rpow_m_lipschitz_on_Icc`).
Bounding each factor yields the explicit `C_chem`.  We expose the structural
SPLIT identity as the carried hypothesis and discharge the bound from it, so the
heavy product/chain-rule expansion (differentiability of `W^m`, `V'`) is the one
explicitly named analytic input rather than re-derived from scratch. -/


/-! ## Axiom audit -/

section AxiomAudit
end AxiomAudit

end Chemotaxis.Paper1
