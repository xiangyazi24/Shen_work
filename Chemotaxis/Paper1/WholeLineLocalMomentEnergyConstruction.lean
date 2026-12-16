import Chemotaxis.Paper1.WholeLineLocalMomentTimeConstruction
import Chemotaxis.Paper1.WholeLineWeightedRegularitySlice
import Chemotaxis.Paper1.WholeLineWeightedRegularityForcingWindowNatural
import Chemotaxis.Paper1.WholeLineCauchyClassicalSolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Canonical producer for whole-line local-moment energy data

This file supplies the fixed-time spatial integration-by-parts package for a
positive canonical mild slice.  The only non-formal point is the possible
negative power `u ^ (P - 2)` when `1 < P < 2`.  A global Landau--Glaeser
estimate bounds it by the integrable density `u ^ (P - 1)`.
-/

open Filter Function MeasureTheory Real Set Topology

noncomputable section

namespace Chemotaxis.Paper1

/-! ## A Landau--Glaeser estimate -/

/-- A nonnegative `C²` function whose second derivative is bounded by `B`
satisfies the (non-sharp, but sufficient) Landau--Glaeser estimate
`(f')² ≤ 4 B f`. -/
theorem localMoment_deriv_sq_le
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf0 : ∀ x, 0 ≤ f x) {B : ℝ} (hB : 0 < B)
    (hsecond : ∀ x, |iteratedDeriv 2 f x| ≤ B) (x : ℝ) :
    (deriv f x) ^ 2 ≤ 4 * B * f x := by
  let y : ℝ := x - deriv f x / (2 * B)
  have hdf : ContDiff ℝ 1 (deriv f) := by
    simpa using (hf.deriv' : ContDiff ℝ 1 (deriv f))
  have hLip : ∀ z, |deriv f z - deriv f x| ≤ B * |z - x| := by
    intro z
    have hraw := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (s := Set.univ) (f := deriv f) (x := x) (y := z)
      (fun q _ => hdf.differentiable (by norm_num) q)
      (fun q _ => by
        rw [Real.norm_eq_abs]
        simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hsecond q)
      (by simp) (by simp)
    simpa [Real.norm_eq_abs] using hraw
  let R : ℝ → ℝ := fun z => f z - f x - deriv f x * (z - x)
  have hRhas : ∀ z, HasDerivAt R (deriv f z - deriv f x) z := by
    intro z
    dsimp [R]
    have hmain :=
      ((hf.differentiable (by norm_num) z).hasDerivAt.sub_const (f x)).sub
        (((hasDerivAt_id z).sub_const x).const_mul (deriv f x))
    refine hmain.congr_deriv ?_
    ring
  have hRdiff : ∀ z, DifferentiableAt ℝ R z :=
    fun z => (hRhas z).differentiableAt
  have hRderiv : ∀ z, deriv R z = deriv f z - deriv f x :=
    fun z => (hRhas z).deriv
  have hRbound : ∀ z ∈ Set.uIcc x y,
      ‖deriv R z‖ ≤ B * |y - x| := by
    intro z hz
    rw [hRderiv, Real.norm_eq_abs]
    exact (hLip z).trans (mul_le_mul_of_nonneg_left
      (abs_sub_left_of_mem_uIcc hz) hB.le)
  have hrem := (convex_uIcc x y).norm_image_sub_le_of_norm_deriv_le
    (s := Set.uIcc x y) (f := R) (x := x) (y := y)
    (fun z _ => hRdiff z) hRbound left_mem_uIcc right_mem_uIcc
  have hRzero : R x = 0 := by simp [R]
  rw [hRzero, sub_zero, Real.norm_eq_abs] at hrem
  have hupper : R y ≤ B * |y - x| ^ 2 := by
    calc
      R y ≤ |R y| := le_abs_self _
      _ ≤ B * |y - x| * ‖y - x‖ := hrem
      _ = B * |y - x| ^ 2 := by rw [Real.norm_eq_abs]; ring
  have hy0 := hf0 y
  dsimp [R] at hupper
  dsimp [y] at hupper hy0
  have h2B : 2 * B ≠ 0 := by positivity
  rw [show x - deriv f x / (2 * B) - x =
      -deriv f x / (2 * B) by ring, sq_abs] at hupper
  field_simp [h2B] at hupper
  ring_nf at hupper
  have hyarg : B * x * B⁻¹ + deriv f x * B⁻¹ * (-1 / 2) =
      x - deriv f x / (2 * B) := by
    field_simp [ne_of_gt hB]
    ring
  rw [hyarg] at hupper
  nlinarith [sq_nonneg (deriv f x)]

/-! ## Weight tails and reusable weighted-integrability helpers -/

theorem localizingWeightAt_tendsto_atTop_zero
    {κ : ℝ} (hκ : 0 < κ) (x₀ : ℝ) :
    Tendsto (localizingWeightAt κ x₀) atTop (nhds 0) := by
  have hsub : Tendsto (fun x : ℝ => x - x₀) atTop atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-x₀) tendsto_id)
  have habs : Tendsto (fun x : ℝ => |x - x₀|) atTop atTop :=
    tendsto_abs_atTop_atTop.comp hsub
  have hscale : Tendsto (fun x : ℝ => κ * |x - x₀|) atTop atTop :=
    habs.const_mul_atTop hκ
  have hmajor : Tendsto (fun x : ℝ => Real.exp (-κ * |x - x₀|))
      atTop (nhds 0) := by
    have hsimpa := Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale;
    simp only [neg_mul] at hsimpa ⊢; exact hsimpa
  exact squeeze_zero
    (fun x => (localizingWeightAt_pos κ x₀ x).le)
    (fun x => localizingWeight_le_exp_abs hκ.le (x - x₀)) hmajor

theorem localizingWeightAt_tendsto_atBot_zero
    {κ : ℝ} (hκ : 0 < κ) (x₀ : ℝ) :
    Tendsto (localizingWeightAt κ x₀) atBot (nhds 0) := by
  have hsub : Tendsto (fun x : ℝ => x - x₀) atBot atBot := by
    simpa [sub_eq_add_neg] using
      (tendsto_atBot_add_const_right atBot (-x₀) tendsto_id)
  have habs : Tendsto (fun x : ℝ => |x - x₀|) atBot atTop :=
    tendsto_abs_atBot_atTop.comp hsub
  have hscale : Tendsto (fun x : ℝ => κ * |x - x₀|) atBot atTop :=
    habs.const_mul_atTop hκ
  have hmajor : Tendsto (fun x : ℝ => Real.exp (-κ * |x - x₀|))
      atBot (nhds 0) := by
    have hsimpa := Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale;
    simp only [neg_mul] at hsimpa ⊢; exact hsimpa
  exact squeeze_zero
    (fun x => (localizingWeightAt_pos κ x₀ x).le)
    (fun x => localizingWeight_le_exp_abs hκ.le (x - x₀)) hmajor











/-! ## Generic fixed-time assembler -/


/-! ## Canonical mild-solution producer -/



end Chemotaxis.Paper1
