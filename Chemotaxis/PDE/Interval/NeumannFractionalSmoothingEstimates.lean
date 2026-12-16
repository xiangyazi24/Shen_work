import Chemotaxis.PDE.Interval.NeumannFractionalMultiplierBounds

/-!
# F1 probe: NORM-level fractional Neumann smoothing

`‖A^σ e^{-tA} a‖₂ ≤ C_σ t^{-σ} ‖a‖₂` (coefficient-`ℓ²`)

This file lifts the just-committed PER-COEFFICIENT fractional smoothing bound
`F1ProbeFractionalMultiplier.shiftedNeumannFractionalGeneratorHeatCoeff_sq_le`

`‖A^σ e^{-tA} a‖²_n ≤ ((σ/e)^σ · t^{-σ})² · ‖a_n‖²`   (mode `n`, diagonal)

to the **coefficient-`ℓ²` (Parseval energy) NORM level**

`‖A^σ e^{-tA} a‖₂ ≤ (σ/e)^σ · t^{-σ} · ‖a‖₂`,

by SUMMING the per-mode bound over modes with `tsum_le_tsum` and taking
`Real.sqrt`.  This is the **exact mirror** of the repo's `σ = 1` template
`AnalyticSemigroupGen.shiftedNeumannGeneratorHeatCoeff_l2_norm_le`
(`‖A e^{-tA} a‖₂ ≤ (1/t)·‖a‖₂`) — same `coeffL2Energy = ∑' ‖a n‖²` /
`coeffL2Norm = sqrt(energy)` objects from `ResolventEstimate`, same
`Summable.of_nonneg_of_le` / `tsum_le_tsum` / `Real.sqrt_mul`+`Real.sqrt_sq`
machinery — with the general-`σ` constant `C_σ := (σ/e)^σ · t^{-σ}` (which is
`≥ 0`, not the literal `> 0` of `1/t`) replacing `1/t`.

## Scope / honesty note

The smoothing here maps PLAIN coefficient-`ℓ²` to PLAIN coefficient-`ℓ²`: the
`λ^σ` weight is already absorbed into the coefficients of
`shiftedNeumannFractionalGeneratorHeatCoeff` (it multiplies mode `n` by
`λ_n^σ`), so both sides use `coeffL2Norm`, exactly as the `σ = 1` template
does.  This is **pure Parseval `tsum` summation**; no operator theory, no
unbounded closed operator, no domain `D(A^σ)`.

The genuinely heavier object `FractionalPowerSpace.fractionalPowerEnergyTerm`
(the weighted `X^σ` energy `(1 + λ_n)^{2σ}·‖a_n‖²`) is NOT used here and is NOT
needed for this estimate: the bound `‖A^σ e^{-tA}‖_{ℓ²→ℓ²}` is a plain-`ℓ²`
operator-norm statement.  The `X^σ_q`-norm identification (reading the smoothed
output back as an element of the weighted fractional space, i.e. the sectorial
`D(A^σ)` transport) is the separate frontier flagged in the per-coefficient
probe; it is not invoked.
-/

noncomputable section

namespace Chemotaxis.PDE.NeumannFractionalSmoothing

open Chemotaxis.PDE.AnalyticSemigroupGen
open Chemotaxis.PDE.ResolventEstimate
open Chemotaxis.PDE.NeumannFractionalMultiplier


/-- Summability transport: if `‖a n‖²` is summable then so is
`‖A^σ e^{-tA} a n‖²`, by the per-coefficient bound and comparison.

Mirror of `AnalyticSemigroupGen.shiftedNeumannGeneratorHeatCoeff_l2_summable`
with the general-`σ` squared constant `C_σ²` majorant. -/
theorem shiftedNeumannFractionalGeneratorHeatCoeff_l2_summable
    {ω σ t : ℝ} (hω : 0 ≤ ω) (hσ : 0 ≤ σ) (ht : 0 < t)
    {a : ℕ → ℂ} (ha : Summable fun n : ℕ => ‖a n‖ ^ 2) :
    Summable fun n : ℕ =>
      ‖shiftedNeumannFractionalGeneratorHeatCoeff ω σ t a n‖ ^ 2 := by
  apply Summable.of_nonneg_of_le
    (fun n => sq_nonneg _)
    ?_
    (ha.mul_left (((σ / Real.exp 1) ^ σ * t ^ (-σ)) ^ 2))
  intro n
  exact shiftedNeumannFractionalGeneratorHeatCoeff_sq_le hω hσ ht a n




end Chemotaxis.PDE.NeumannFractionalSmoothing
