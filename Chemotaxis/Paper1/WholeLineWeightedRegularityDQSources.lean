import Chemotaxis.Paper1.WholeLineWeightedRegularitySpatialDifference
import Chemotaxis.Paper1.WholeLineWeightedRegularityFourProfileReaction

open Filter MeasureTheory Set

noncomputable section

namespace Chemotaxis.Paper1

theorem capWeight_spatialDifferenceQuotient_integrable_of_value
    {eta R h : ℝ} (heta : 0 ≤ eta) (hh : h ≠ 0)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hvalue : Integrable (fun x : ℝ =>
      capWeight eta R x * |w x| ^ 2)) :
    Integrable (fun x : ℝ =>
        capWeight eta R x * |spatialDifferenceQuotient h w x| ^ 2) ∧
      (∫ x : ℝ,
          capWeight eta R x * |spatialDifferenceQuotient h w x| ^ 2) ≤
        2 * |h⁻¹| ^ 2 *
          (Real.exp (2 * eta * |h|) + 1) *
            ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
  have _ := hh
  have hshift := capWeight_shift_sq_integrable_and_integral_le
    (eta := eta) (R := R) (d := h) heta hw hvalue
  let q : ℝ → ℝ := fun x => w (x + h)
  let d : ℝ → ℝ := w
  let out : ℝ → ℝ := spatialDifferenceQuotient h w
  have hhinv : 0 ≤ |h⁻¹| := abs_nonneg _
  have hout_cont : Continuous out := by
    dsimp [out, spatialDifferenceQuotient]
    exact ((hw.comp (continuous_id.add continuous_const)).sub hw).div_const h
  have hpoint : ∀ x, |out x| ≤ |h⁻¹| * |q x| + |h⁻¹| * |d x| := by
    intro x
    dsimp [out, q, d, spatialDifferenceQuotient]
    rw [div_eq_mul_inv, abs_mul]
    calc
      |w (x + h) - w x| * |h⁻¹| ≤
          (|w (x + h)| + |w x|) * |h⁻¹| :=
        mul_le_mul_of_nonneg_right (abs_sub _ _ ) (abs_nonneg _)
      _ = |h⁻¹| * |w (x + h)| + |h⁻¹| * |w x| := by ring
  have hcore := capWeighted_twoTerm_l2_bounded
    (eta := eta) (R := R) hhinv hhinv hout_cont
    (by simpa only [q] using hshift.1)
    (by simpa only [d] using hvalue) hpoint
  have hout : Integrable (fun x : ℝ =>
      capWeight eta R x * |spatialDifferenceQuotient h w x| ^ 2) := by
    refine hcore.1.congr (Eventually.of_forall fun x => ?_)
    exact capWeightSqrt_mul_sq_eq eta R x
      (spatialDifferenceQuotient h w x)
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x *
        |spatialDifferenceQuotient h w x| ^ 2) =
        ∫ x : ℝ,
          (capWeightSqrt eta R x * spatialDifferenceQuotient h w x) ^ 2 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x =>
        (capWeightSqrt_mul_sq_eq eta R x
          (spatialDifferenceQuotient h w x)).symm
    _ ≤ 2 * |h⁻¹| ^ 2 *
          (∫ x : ℝ, capWeight eta R x * |w (x + h)| ^ 2) +
        2 * |h⁻¹| ^ 2 *
          ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
      simpa only [out, q, d] using hcore.2
    _ ≤ 2 * |h⁻¹| ^ 2 *
          (Real.exp (2 * eta * |h|) *
            ∫ x : ℝ, capWeight eta R x * |w x| ^ 2) +
        2 * |h⁻¹| ^ 2 *
          ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hshift.2
          (mul_nonneg (by norm_num) (sq_nonneg _))) le_rfl
    _ = 2 * |h⁻¹| ^ 2 *
          (Real.exp (2 * eta * |h|) + 1) *
            ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by ring








end Chemotaxis.Paper1
