import Chemotaxis.Paper1.WholeLineChiPosSupercriticalAtoms

open Chemotaxis.Paper1

/-!
# The supercritical positive-sensitivity relaxing ceiling

Mirror of `wholeLineCauchyChiPosCeiling` for the branch
`q := m + γ - 1 < α`, based at the explicit parameter threshold
`wholeLineCauchyParameterCeiling p` and relaxing at the parameter-only rate
`d := α - q > 0`.

The worst-case scalar field at an approximate spatial maximum is
`F(s) = χ * s ^ (m + γ) + reactionFun α s`: after expanding the flux and using
`v_xx = v - u^γ`, the favorable zeroth-order piece `-χ u^m v ≤ 0` is discarded
and the adverse piece is exactly `+χ u^{m+γ}` (the resolver upper bound is only
used for the first-order drift coefficient, which vanishes at the contact
point).  No smallness condition on `χ > 0` is needed here — the only
load-bearing hypothesis is `d > 0`.
-/

open Real

noncomputable section

namespace Chemotaxis.Paper1

/-- The parameter-only relaxation rate of the supercritical ceiling. -/
def wholeLineCauchyChiPosSupercriticalRate (p : CMParams) : ℝ :=
  p.α - (p.m + p.γ - 1)

theorem wholeLineCauchyChiPosSupercriticalRate_pos
    {p : CMParams} (hsuper : p.m + p.γ - 1 < p.α) :
    0 < wholeLineCauchyChiPosSupercriticalRate p := by
  unfold wholeLineCauchyChiPosSupercriticalRate
  linarith

/-- The explicit supercritical parameter threshold is at least one. -/
theorem one_le_wholeLineCauchyParameterCeiling_of_supercritical
    (p : CMParams) (hsuper : p.m + p.γ - 1 < p.α) :
    1 ≤ wholeLineCauchyParameterCeiling p := by
  unfold wholeLineCauchyParameterCeiling
  rw [if_pos hsuper]
  exact le_max_left _ _

/-- Above the explicit threshold the `d`-power exceeds `1 + χ`.  This is the
scalar margin that pays for the relaxation rate. -/
theorem wholeLineCauchyParameterCeiling_pow_gap_of_supercritical
    (p : CMParams) (hχ : 0 ≤ p.χ)
    (hsuper : p.m + p.γ - 1 < p.α)
    {M : ℝ} (hM : wholeLineCauchyParameterCeiling p ≤ M) :
    1 + p.χ ≤ M ^ (p.α - (p.m + p.γ - 1)) := by
  have hd : 0 < p.α - (p.m + p.γ - 1) := by linarith
  have hbase : (0 : ℝ) ≤ 1 + max p.χ 0 := by positivity
  have hthreshold :
      max 1 ((1 + max p.χ 0) ^ (1 / (p.α - (p.m + p.γ - 1)))) ≤ M := by
    have := hM
    unfold wholeLineCauchyParameterCeiling at this
    rwa [if_pos hsuper] at this
  have hrootM : (1 + max p.χ 0) ^ (1 / (p.α - (p.m + p.γ - 1))) ≤ M :=
    (le_max_right _ _).trans hthreshold
  have hroot :
      ((1 + max p.χ 0) ^ (1 / (p.α - (p.m + p.γ - 1)))) ^
          (p.α - (p.m + p.γ - 1)) = 1 + max p.χ 0 := by
    rw [one_div, Real.rpow_inv_rpow hbase hd.ne']
  have hstep := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hrootM hd.le
  rw [hroot] at hstep
  simpa [max_eq_left hχ] using hstep

/-! ### One-sided Lipschitz bound for the supercritical effective field -/

/-- The supercritical worst-case field, `F(s) = χ s^{m+γ} + s(1 - s^α)`. -/
def supercriticalEffectiveReaction (p : CMParams) (s : ℝ) : ℝ :=
  p.χ * s ^ (p.m + p.γ) + reactionFun p.α s

/-- One-sided Lipschitz estimate for the supercritical field: the same
constant `effectiveReactionLip` as the critical branch suffices, because for
`χ ≥ 0` the chemotactic power difference is favorable at a lower contact. -/
theorem supercriticalEffectiveReaction_sub_le
    {p : CMParams} (hχ : 0 ≤ p.χ)
    {u B A : ℝ} (hu : 0 ≤ u) (huB : u ≤ B) (hBA : B ≤ A) (hA : 0 ≤ A) :
    supercriticalEffectiveReaction p u - supercriticalEffectiveReaction p B ≤
      effectiveReactionLip p A * (B - u) := by
  -- the χ-free specialization of the committed critical estimate
  let p0 : CMParams := ⟨p.m, p.α, p.γ, 0, p.hm, p.hα, p.hγ⟩
  have hbase := effectiveReaction_sub_le (p := p0)
    (le_refl (0 : ℝ)) (by norm_num) hu huB hBA hA
  have hlip : effectiveReactionLip p0 A = effectiveReactionLip p A := rfl
  rw [hlip] at hbase
  have hbase' : reactionFun p.α u - reactionFun p.α B ≤
      effectiveReactionLip p A * (B - u) := by
    have hrw : ∀ s : ℝ,
        s * (1 - (1 - (p0.χ : ℝ)) * s ^ p0.α) = reactionFun p.α s := by
      intro s
      change s * (1 - (1 - (0 : ℝ)) * s ^ p.α) = reactionFun p.α s
      unfold reactionFun
      ring
    rw [hrw u, hrw B] at hbase
    exact hbase
  -- the chemotactic power difference is favorable at a lower contact
  have hmono : u ^ (p.m + p.γ) ≤ B ^ (p.m + p.γ) :=
    Real.rpow_le_rpow hu huB (by linarith [p.hm, p.hγ])
  have hchem : p.χ * u ^ (p.m + p.γ) - p.χ * B ^ (p.m + p.γ) ≤ 0 := by
    nlinarith
  unfold supercriticalEffectiveReaction
  linarith

end Chemotaxis.Paper1
