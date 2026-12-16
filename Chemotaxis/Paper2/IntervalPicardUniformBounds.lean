/-
Uniform bounds for Picard iterates. The endpoint estimates use the zero extension.
-/
import Chemotaxis.Paper2.IntervalPicardUniformImplication
import Chemotaxis.Paper2.IntervalCompactSliceGradientBounds

open Chemotaxis.Paper2

open MeasureTheory Filter Topology
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalDuhamelClosedC2 (DuhamelSourceTimeC1)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalMildPicard (picardIter)
open Chemotaxis.IntervalHomogeneousQuantBound (eigExpWeight)
open Chemotaxis.IntervalPicardIterateTimeC1 (duhamelGainConst duhamelGainConst_nonneg)
open Chemotaxis.IntervalPicardIterateUniform
    (CL G1profile G2profile Benv homWeightBound GateCondition g1_kernel_bound G1profile_nonneg)
open Chemotaxis.Paper2.CompactSliceGradientBounds (deriv2_lift_eq_zero_left
  deriv2_lift_eq_zero_right deriv_lift_eq_zero_on_Iio deriv_lift_eq_zero_on_Ioi
  deriv_lift_eq_zero_at_left deriv_lift_eq_zero_at_right)

noncomputable section

namespace Chemotaxis.IntervalPicardUniformBounds

/-! ## §0 — Nonnegativity of the profile and the budget from the gate. -/

/-- `0 ≤ Benv p M A₂ t` from the `max`-with-a-nonneg-term shape of the envelope. -/
theorem Benv_nonneg {p : CM2Params} {M A₂ t : ℝ} (hMnn : 0 ≤ M) :
    0 ≤ Benv p M A₂ t := by
  unfold Benv Chemotaxis.IntervalPicardIterateSourceC1.iterateSourceEnvelopeConst
  refine le_trans ?_ (le_max_right _ _)
  have hpow : 0 ≤ M ^ p.α := Real.rpow_nonneg hMnn _
  have : 0 ≤ p.a + p.b * M ^ p.α := by
    have := mul_nonneg p.hb hpow; have := p.ha; linarith
  exact mul_nonneg hMnn this

/-! ## §1 — The four endpoint discharges (genuinely proved).

The second derivative of the zero-extended lift VANISHES at `0` and `1` for every
iterate level and every time, so the endpoint bound is `|0| ≤ profile`. -/

/-- **G2 step endpoint, left (`x = 0`).**  Proved: the budget shape `∃ M₁'≤2M ∧ …`
holds with `M₁' = 0`, since `deriv∘deriv` at `0` is `0` and the budget RHS is
`≥ 0` (gain term nonneg). -/
theorem hStepEnd0
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ} {M A₂ T : ℝ}
    (hMnn : 0 ≤ M) :
    ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ T → ∃ M₁' : ℝ, M₁' ≤ 2 * M ∧
      |deriv (deriv (intervalDomainLift (picardIter p u₀ (n + 1) t))) 0|
        ≤ M₁' * eigExpWeight (t / 2)
          + duhamelGainConst * (t / 2) ^ ((1 : ℝ) / 4) * Benv p M A₂ t := by
  intro n t ht _htT
  refine ⟨0, by linarith, ?_⟩
  rw [deriv2_lift_eq_zero_left (fun s => picardIter p u₀ (n + 1) s) t, abs_zero]
  have hτ : 0 < t / 2 := by positivity
  have hgain_nn : 0 ≤ duhamelGainConst * (t / 2) ^ ((1 : ℝ) / 4) * Benv p M A₂ t :=
    mul_nonneg (mul_nonneg duhamelGainConst_nonneg (Real.rpow_nonneg hτ.le _))
      (Benv_nonneg hMnn)
  simpa using hgain_nn

/-- **G2 step endpoint, right (`x = 1`).** -/
theorem hStepEnd1
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ} {M A₂ T : ℝ}
    (hMnn : 0 ≤ M) :
    ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ T → ∃ M₁' : ℝ, M₁' ≤ 2 * M ∧
      |deriv (deriv (intervalDomainLift (picardIter p u₀ (n + 1) t))) 1|
        ≤ M₁' * eigExpWeight (t / 2)
          + duhamelGainConst * (t / 2) ^ ((1 : ℝ) / 4) * Benv p M A₂ t := by
  intro n t ht _htT
  refine ⟨0, by linarith, ?_⟩
  rw [deriv2_lift_eq_zero_right (fun s => picardIter p u₀ (n + 1) s) t, abs_zero]
  have hτ : 0 < t / 2 := by positivity
  have hgain_nn : 0 ≤ duhamelGainConst * (t / 2) ^ ((1 : ℝ) / 4) * Benv p M A₂ t :=
    mul_nonneg (mul_nonneg duhamelGainConst_nonneg (Real.rpow_nonneg hτ.le _))
      (Benv_nonneg hMnn)
  simpa using hgain_nn


end Chemotaxis.IntervalPicardUniformBounds
