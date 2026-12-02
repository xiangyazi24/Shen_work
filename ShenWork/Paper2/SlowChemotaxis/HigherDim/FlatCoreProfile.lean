/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.SlowChemotaxis.HigherDim.DomainGeometry

/-!
# A cubic profile that vanishes on a ball

The profile `(|x - x₀|² - ρ²)₊³` is twice continuously differentiable.  This file computes
its gradient and Laplacian and bounds them on a larger closed ball.  It also proves the
scalar chain rules that the comparison argument uses.
-/

open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped ContDiff

namespace ShenWork.HigherDim.FlatCore

/-- Derivative of an integer power of the positive part, including at zero. -/
private lemma posPow_hasDerivAt (j : ℕ) (hj : 2 ≤ j) (s : ℝ) :
    HasDerivAt (fun r : ℝ => (max 0 r) ^ j)
      ((j : ℝ) * (max 0 s) ^ (j - 1)) s := by
  have hj0 : j ≠ 0 := by omega
  have hj1 : j - 1 ≠ 0 := by omega
  rcases lt_trichotomy s 0 with hn | hz | hp
  · have he : (fun r : ℝ => (max 0 r) ^ j) =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds hn] with r hr
      simp [max_eq_left hr.le, hj0]
    have h := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq he
    simpa [max_eq_left hn.le, hj1] using h
  · subst s
    have hleft : HasDerivWithinAt (fun r : ℝ => (max 0 r) ^ j)
        0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      · intro y hy
        have hy' : y ≤ 0 := hy
        simp [max_eq_left hy', hj0]
      · simp [hj0]
    have hright : HasDerivWithinAt (fun r : ℝ => (max 0 r) ^ j)
        0 (Ici 0) 0 := by
      have h : HasDerivAt (fun r : ℝ => r ^ j) 0 0 := by
        simpa [hj1] using (hasDerivAt_pow j (0 : ℝ))
      apply h.hasDerivWithinAt.congr
      · intro y hy
        have hy' : 0 ≤ y := hy
        simp [max_eq_right hy']
      · simp
    have hu : Iic (0 : ℝ) ∪ Ici 0 = univ := by
      ext y
      simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]
      exact le_total y 0
    have h := hleft.union hright
    rw [hu, hasDerivWithinAt_univ] at h
    simpa [hj1] using h
  · have he : (fun r : ℝ => (max 0 r) ^ j) =ᶠ[𝓝 s] (fun r => r ^ j) := by
      filter_upwards [lt_mem_nhds hp] with r hr
      rw [max_eq_right hr.le]
    have h := (hasDerivAt_pow j s).congr_of_eventuallyEq he
    simpa [max_eq_right hp.le] using h

/-- First derivative of the positive-part cube. -/
private lemma posCube_deriv (s : ℝ) :
    HasDerivAt (fun r : ℝ => (max 0 r) ^ 3)
      (3 * (max 0 s) ^ 2) s := by
  simpa using posPow_hasDerivAt 3 (by decide) s

/-- Second derivative data for the positive-part cube. -/
private lemma posCube_deriv2 (s : ℝ) :
    HasDerivAt (fun r : ℝ => 3 * (max 0 r) ^ 2)
      (6 * max 0 s) s := by
  have h := (posPow_hasDerivAt 2 (by decide) s).const_mul (3 : ℝ)
  refine h.congr_deriv ?_
  norm_num [← mul_assoc]

/-- The positive-part cube is twice continuously differentiable. -/
private lemma posCube_contDiff : ContDiff ℝ 2 (fun r : ℝ => (max 0 r) ^ 3) := by
  have hsq : ContDiff ℝ 1 (fun r : ℝ => (max 0 r) ^ 2) := by
    refine contDiff_one_iff_deriv.2 ⟨fun s =>
      (posPow_hasDerivAt 2 (by decide) s).differentiableAt, ?_⟩
    have hd : deriv (fun r : ℝ => (max 0 r) ^ 2) =
        fun s => 2 * max 0 s := by
      funext s
      simpa using (posPow_hasDerivAt 2 (by decide) s).deriv
    rw [hd]
    fun_prop
  have hd : deriv (fun r : ℝ => (max 0 r) ^ 3) =
      fun s => 3 * (max 0 s) ^ 2 :=
    funext fun s => (posCube_deriv s).deriv
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s => (posCube_deriv s).differentiableAt, by simp, ?_⟩
  rw [hd]
  exact contDiff_const.mul hsq

/-- Coordinate-basis expression for the Laplacian as a sum of diagonal derivatives. -/
private lemma laplacian_diag {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Δ f x = ∑ i : Fin n, fderiv ℝ (fderiv ℝ f) x
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [iteratedFDeriv_two_apply]

/-- Chain rule for the gradient of a scalar composition. -/
lemma gradient_comp_jet {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : ℝ → ℝ} {p' : ℝ}
    (hf : DifferentiableAt ℝ f x) (hp : HasDerivAt p p' (f x)) :
    gradient (fun y => p (f y)) x = p' • gradient f x := by
  have h : fderiv ℝ (fun y => p (f y)) x = p' • fderiv ℝ f x :=
    (hp.comp_hasFDerivAt x hf.hasFDerivAt).fderiv
  apply ext_inner_right ℝ
  intro v
  simp only [inner_gradient_eq_fderiv, real_inner_smul_left, h, ContinuousLinearMap.smul_apply,
      smul_eq_mul]

/-- Chain rule for the Laplacian, expressed using local scalar derivative data. -/
lemma laplacian_comp_jet {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p p' : ℝ → ℝ} {p'' : ℝ}
    (hf : ContDiffAt ℝ 2 f x)
    (hp : ∀ᶠ s in 𝓝 (f x), HasDerivAt p (p' s) s)
    (hpp : HasDerivAt p' p'' (f x)) :
    Δ (fun y => p (f y)) x =
      p' (f x) * Δ f x + p'' * ‖gradient f x‖ ^ 2 := by
  have hnear : fderiv ℝ (fun y => p (f y)) =ᶠ[𝓝 x]
      (fun y => p' (f y) • fderiv ℝ f y) := by
    filter_upwards [hf.eventually (by simp),
      hf.continuousAt.tendsto.eventually hp] with y hy hy'
    exact (hy'.comp_hasFDerivAt y
      (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hd : HasFDerivAt (fun y => p' (f y)) (p'' • fderiv ℝ f x) x :=
    hpp.comp_hasFDerivAt x (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hd2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hprod := (hd.smul hd2).fderiv
  have hdiag (v : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (fderiv ℝ (fun y => p (f y))) x v v =
        p' (f x) * fderiv ℝ (fderiv ℝ f) x v v +
          p'' * (fderiv ℝ f x v) ^ 2 := by
    rw [hnear.fderiv_eq]
    erw [hprod]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  have hsum :
      (∑ i : Fin n, (fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i)) ^ 2) =
        ‖gradient f x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_gradient_eq_fderiv, real_inner_comm, EuclideanSpace.basisFun_inner]
  rw [laplacian_diag, laplacian_diag f x]
  simp_rw [hdiag]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]

/-- Squared distance from the center, shifted by the core radius squared. -/
private noncomputable def sqShift {n : ℕ} (ρ : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x - x₀‖ ^ 2 - ρ ^ 2

/-- The shifted squared distance is smooth to order two. -/
private lemma sqShift_contDiff {n : ℕ} (ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (sqShift ρ x₀) := by
  have h : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) => x - x₀) :=
    contDiff_id.sub contDiff_const
  exact (h.norm_sq ℝ).sub contDiff_const

/-- Fréchet derivative of the shifted squared distance. -/
private lemma sqShift_fderiv {n : ℕ} (ρ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (sqShift ρ x₀) x = (2 : ℝ) • innerSL ℝ (x - x₀) := by
  have h := (((hasFDerivAt_id x).sub_const x₀).norm_sq.sub_const (ρ ^ 2)).fderiv
  rw [ContinuousLinearMap.comp_id] at h
  rw [two_smul, ← two_nsmul]
  exact h

/-- Gradient of the shifted squared distance. -/
private lemma sqShift_gradient {n : ℕ} (ρ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    gradient (sqShift ρ x₀) x = (2 : ℝ) • (x - x₀) := by
  apply ext_inner_right ℝ
  intro v
  simp only [inner_gradient_eq_fderiv, sqShift_fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul,
    innerSL_apply_apply, real_inner_smul_left]

/-- Second directional derivative of the shifted squared distance. -/
private lemma sqShift_diag {n : ℕ} (ρ : ℝ) (x₀ x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (sqShift ρ x₀)) x v v = 2 * ‖v‖ ^ 2 := by
  have hline := (line_derivs (x := x) (sqShift_contDiff ρ x₀).contDiffAt v).2
  have he : (fun s : ℝ => fderiv ℝ (sqShift ρ x₀) (x + s • v) v) =
      fun s => 2 * inner ℝ (x - x₀) v + s * (2 * ‖v‖ ^ 2) := by
    funext s
    have hv : x + s • v - x₀ = (x - x₀) + s • v := by abel
    rw [sqShift_fderiv, hv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  rw [he] at hline
  have hlin : HasDerivAt
      (fun s : ℝ => 2 * inner ℝ (x - x₀) v + s * (2 * ‖v‖ ^ 2))
      (2 * ‖v‖ ^ 2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (2 * ‖v‖ ^ 2)).const_add
      (2 * inner ℝ (x - x₀) v))
  exact hline.unique hlin

/-- Laplacian of the shifted squared distance, also in dimension zero. -/
private lemma sqShift_laplacian {n : ℕ} (ρ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    Δ (sqShift ρ x₀) x = 2 * (n : ℝ) := by
  rw [laplacian_diag]
  simp_rw [sqShift_diag, (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one]
  simp
  ring

/-- The flat-core cubic profile, zero on the closed ball of radius ρ. -/
noncomputable def coreProfile {n : ℕ} (ρ : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (max 0 (‖x - x₀‖ ^ 2 - ρ ^ 2)) ^ 3

/-- The flat-core profile is nonnegative. -/
lemma coreProfile_nonneg {n : ℕ} (ρ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ coreProfile ρ x₀ x := by
  unfold coreProfile
  positivity

/-- The flat-core profile is C² across the core interface. -/
lemma coreProfile_contDiff {n : ℕ} (ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (coreProfile ρ x₀) :=
  posCube_contDiff.comp (sqShift_contDiff ρ x₀)

/-- The flat-core gradient is a nonnegative radial multiple. -/
lemma coreProfile_gradient {n : ℕ} (ρ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    gradient (coreProfile ρ x₀) x =
      (6 * (max 0 (‖x - x₀‖ ^ 2 - ρ ^ 2)) ^ 2) • (x - x₀) := by
  change gradient (fun y => (max 0 (sqShift ρ x₀ y)) ^ 3) x = _
  rw [gradient_comp_jet ((sqShift_contDiff ρ x₀).differentiable (by norm_num) x)
    (posCube_deriv (sqShift ρ x₀ x)), sqShift_gradient, smul_smul]
  congr 1
  simp only [sqShift]
  ring

/-- The flat-core Laplacian formula, valid on both sides and at the interface. -/
lemma coreProfile_laplacian {n : ℕ} (ρ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    Δ (coreProfile ρ x₀) x =
      6 * (n : ℝ) * (max 0 (‖x - x₀‖ ^ 2 - ρ ^ 2)) ^ 2 +
      24 * ‖x - x₀‖ ^ 2 * max 0 (‖x - x₀‖ ^ 2 - ρ ^ 2) := by
  change Δ (fun y => (max 0 (sqShift ρ x₀ y)) ^ 3) x = _
  rw [laplacian_comp_jet (p' := fun s => 3 * (max 0 s) ^ 2)
    (sqShift_contDiff ρ x₀).contDiffAt (Eventually.of_forall posCube_deriv)
    (posCube_deriv2 (sqShift ρ x₀ x)),
    sqShift_gradient, sqShift_laplacian, norm_smul, Real.norm_eq_abs]
  norm_num [sqShift]
  ring

/-- Bound the profile and its Laplacian throughout the closed comparison ball. -/
lemma coreProfile_bounds {n : ℕ} {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (x₀ x : EuclideanSpace ℝ (Fin n))
    (hx : ‖x - x₀‖ ≤ R) :
    coreProfile ρ x₀ x ≤ (R ^ 2 - ρ ^ 2) ^ 3 ∧
    Δ (coreProfile ρ x₀) x ≤
      6 * (n : ℝ) * (R ^ 2 - ρ ^ 2) ^ 2 + 24 * R ^ 2 * (R ^ 2 - ρ ^ 2) := by
  have hR : 0 < R := hρ.trans hρR
  have hr2 : ‖x - x₀‖ ^ 2 ≤ R ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx)
      (add_nonneg hR.le (norm_nonneg (x - x₀)))]
  have hs0 : 0 ≤ R ^ 2 - ρ ^ 2 := by
    have : ρ ^ 2 ≤ R ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hρR.le) (add_nonneg hR.le hρ.le)]
    linarith
  have hs : max 0 (‖x - x₀‖ ^ 2 - ρ ^ 2) ≤ R ^ 2 - ρ ^ 2 :=
    max_le hs0 (by linarith)
  have hpos : 0 ≤ max 0 (‖x - x₀‖ ^ 2 - ρ ^ 2) := le_max_left _ _
  constructor
  · unfold coreProfile
    gcongr
  · rw [coreProfile_laplacian]
    gcongr

end ShenWork.HigherDim.FlatCore
