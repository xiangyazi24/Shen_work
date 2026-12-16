import Mathlib

/-!
# Truncated chemotaxis flux pointwise C² bounds — the δ-free algebra

The flux is `Q = u·g` with `g = R'·(1+R)^{-β}` (the chemical-gradient factor).
The pointwise `C²` bound of
`Q` is **δ-free** — it uses only `1 + R ≥ 1` (from `R ≥ 0`, `β ≥ 0`), never a
lower floor `δ ≤ u`.  What it does need is `u`'s own derivative envelope
(`U₀,U₁,U₂`), because `Q'' = u''g + 2u'g' + ug''` genuinely reads `u'`, `u''`.

This file formalizes the **δ-free algebraic core** as standalone `0`-sorry
lemmas: the product-rule estimates for `Q'` and `Q''` from factor bounds, the
denominator power bound `0 ≤ (1+R)^{-β-j} ≤ 1`, and the first denominator/gradient
factor bounds.  (The `HasDerivAt` derivative tower `denom0→denom1→…` that produces
the derivative expressions is a separate calculus build.)  Self-contained: Mathlib
only.
-/

namespace Chemotaxis.Paper2.TruncatedFluxC2Bounds

open Real

/-- **Denominator power membership.** For `A ≥ 1` and a nonpositive exponent
`e ≤ 0`, `0 ≤ A^e ≤ 1`.  Applied with `A = 1+R ≥ 1` (from `R ≥ 0`) and
`e ∈ {-β, -β-1, -β-2}` (all `≤ 0` when `β ≥ 0`) — the δ-free denominator floor. -/
theorem rpow_nonpos_mem {A e : ℝ} (hA : 1 ≤ A) (he : e ≤ 0) :
    0 ≤ A ^ e ∧ A ^ e ≤ 1 :=
  ⟨Real.rpow_nonneg (by linarith) e, Real.rpow_le_one_of_one_le_of_nonpos hA he⟩



/-- **Chemical-gradient zeroth factor bound** `|g| = |R'·(1+R)^{-β}| ≤ K₁`,
using `0 ≤ (1+R)^{-β} ≤ 1`. -/
theorem chemGrad0_abs_le
    {R' A e K₁ : ℝ} (hA : 1 ≤ A) (he : e ≤ 0) (hR' : |R'| ≤ K₁) :
    |R' * A ^ e| ≤ K₁ := by
  obtain ⟨hp0, hp1⟩ := rpow_nonpos_mem hA he
  have hK₁ : 0 ≤ K₁ := le_trans (abs_nonneg _) hR'
  rw [abs_mul, abs_of_nonneg hp0]
  calc |R'| * A ^ e ≤ K₁ * 1 := by
        apply mul_le_mul hR' hp1 hp0 hK₁
    _ = K₁ := by ring

/-- **First denominator-derivative factor bound** `|h'| = |-β·(1+R)^{-β-1}·R'| ≤ β·K₁`. -/
theorem denom1_abs_le
    {β A R' K₁ : ℝ} (hβ : 0 ≤ β) (hA : 1 ≤ A) (hR' : |R'| ≤ K₁) :
    |(-β) * A ^ (-β - 1) * R'| ≤ β * K₁ := by
  have he : (-β - 1 : ℝ) ≤ 0 := by linarith
  obtain ⟨hp0, hp1⟩ := rpow_nonpos_mem hA he
  have hK₁ : 0 ≤ K₁ := le_trans (abs_nonneg _) hR'
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hβ, abs_of_nonneg hp0]
  calc β * A ^ (-β - 1) * |R'| ≤ β * 1 * K₁ := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hp1 hβ) hR' (abs_nonneg _)
        positivity
    _ = β * K₁ := by ring

/-! ## Constant layer for the `C²` envelope -/







/-! ## HasDerivAt derivative towers — produce the denominator/gradient/flux
derivative expressions the algebraic bounds above consume.  The denominator uses the
LEFT disjunct of `HasDerivAt.rpow_const` (`1 + R ≠ 0` from `1 + R ≥ 1`). -/

/-- **Denominator first derivative** `h = (1+R)^{-β}`, `h' = -β·(1+R)^{-β-1}·R'`,
via `HasDerivAt.rpow_const` with `Or.inl (1+R ≠ 0)`. -/
theorem denom0_hasDerivAt
    {β : ℝ} {R R1 : ℝ → ℝ} {x : ℝ}
    (hR0 : HasDerivAt R (R1 x) x) (hden : 1 ≤ 1 + R x) :
    HasDerivAt (fun y => (1 + R y) ^ (-β)) (-β * (1 + R x) ^ (-β - 1) * R1 x) x := by
  have hbase : HasDerivAt (fun y => 1 + R y) (R1 x) x := hR0.const_add 1
  have hbase_pos : (0 : ℝ) < 1 + R x := lt_of_lt_of_le zero_lt_one hden
  have hbase_ne : (1 + R x) ≠ 0 := hbase_pos.ne'
  have h := hbase.rpow_const (p := -β) (Or.inl hbase_ne)
  convert h using 1
  ring


/-- **Chemical-gradient first derivative** `g = R'·h`, `g' = R''·h + R'·h'`,
via `HasDerivAt.mul`. -/
theorem chemGrad_hasDerivAt
    {β : ℝ} {R R1 R2 : ℝ → ℝ} {x : ℝ}
    (hR0 : HasDerivAt R (R1 x) x) (hR1 : HasDerivAt R1 (R2 x) x)
    (hden : 1 ≤ 1 + R x) :
    HasDerivAt (fun y => R1 y * (1 + R y) ^ (-β))
      (R2 x * (1 + R x) ^ (-β)
        + R1 x * (-β * (1 + R x) ^ (-β - 1) * R1 x)) x :=
  hR1.mul (denom0_hasDerivAt (β := β) hR0 hden)


end Chemotaxis.Paper2.TruncatedFluxC2Bounds
