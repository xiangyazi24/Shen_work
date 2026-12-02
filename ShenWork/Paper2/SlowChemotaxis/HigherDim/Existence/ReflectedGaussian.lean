import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.MatrixGaussian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Integral

/-!
# Reflected kernels and source-freezing cancellation

The full-space and half-space model kernels used by P02 and P07.
In a boundary chart the distinguished coordinate points inward.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

namespace ShenWork.HigherDim.Existence

noncomputable section

/-- Reflection in the coordinate hyperplane perpendicular to `k`. -/
def coordinateReflection {n : ℕ} (k : Fin n) (x : E n) : E n :=
  x - (2 * x k) • EuclideanSpace.single k (1 : ℝ)

/-- The closed model half-space in the inward normal coordinate. -/
def coordinateHalfSpace {n : ℕ} (k : Fin n) : Set (E n) :=
  {x | 0 ≤ x k}

/-- The normal block condition produced by boundary normal coordinates. -/
def NormalMatrixBlock {n : ℕ} (k : Fin n) (A : KernelMatrix n) : Prop :=
  A k k = 1 ∧ ∀ i : Fin n, i ≠ k → A k i = 0 ∧ A i k = 0

/-- The reflected Neumann Gaussian for a frozen normal-block matrix. -/
def reflectedGaussian {n : ℕ} (k : Fin n) (A : KernelMatrix n)
    (t : ℝ) (ξ η : E n) : ℝ :=
  matrixGaussian A t (ξ - η) +
    matrixGaussian A t (ξ - coordinateReflection k η)

/-- The integration region of either an interior or a boundary chart. -/
def modelDomain {n : ℕ} (k : Fin n) (boundary : Bool) : Set (E n) :=
  if boundary = true then coordinateHalfSpace k else univ

/-- The full-space or reflected kernel, according to the chart kind. -/
def modelGaussian {n : ℕ} (k : Fin n) (boundary : Bool)
    (A : KernelMatrix n) (t : ℝ) (ξ η : E n) : ℝ :=
  if boundary = true then reflectedGaussian k A t ξ η
  else matrixGaussian A t (ξ - η)

/-- Mixed time and evaluation-variable derivatives of a model kernel. -/
def modelMixedJet {n : ℕ} (k : Fin n) (boundary : Bool)
    (p q : ℕ) (A : KernelMatrix n) (t : ℝ) (ξ η : E n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => E n) ℝ :=
  iteratedFDeriv ℝ p
    (fun z : E n =>
      iteratedDeriv q (fun s : ℝ => modelGaussian k boundary A s z η) t) ξ

/-- Reflection negates exactly the distinguished coordinate. -/
private theorem rg_reflect_apply {n : ℕ} (k i : Fin n) (x : E n) :
    coordinateReflection k x i = if i = k then -x i else x i := by
  by_cases hi : i = k
  · subst i
    simp [coordinateReflection, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  · simp [coordinateReflection, PiLp.sub_apply, PiLp.smul_apply, hi, smul_eq_mul]

/-- Reflection applied twice is the identity. -/
private theorem rg_reflect_twice {n : ℕ} (k : Fin n) (x : E n) :
    coordinateReflection k (coordinateReflection k x) = x := by
  apply PiLp.ext
  intro i
  by_cases hi : i = k <;> simp [rg_reflect_apply, hi]

/-- The reflection is a real linear isometry, so it preserves Euclidean volume. -/
private def rgReflection {n : ℕ} (k : Fin n) : E n ≃ₗᵢ[ℝ] E n where
  toFun := coordinateReflection k
  invFun := coordinateReflection k
  left_inv := rg_reflect_twice k
  right_inv := rg_reflect_twice k
  map_add' x y := by
    apply PiLp.ext
    intro i
    by_cases hi : i = k <;> simp [rg_reflect_apply, hi] <;> ring
  map_smul' r x := by
    apply PiLp.ext
    intro i
    by_cases hi : i = k <;> simp [rg_reflect_apply, hi, smul_eq_mul]
  norm_map' x := by
    have he : ‖coordinateReflection k x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hk : i = k <;> simp [rg_reflect_apply, hk]
    exact le_antisymm
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.le)
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.ge)

/-- The coordinate boundary is a strict linear subspace and has volume zero. -/
private theorem rg_plane_null {n : ℕ} (k : Fin n) :
    volume {x : E n | x k = 0} = 0 := by
  let P : E n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  change volume (P.toLinearMap.ker : Set (E n)) = 0
  apply Measure.addHaar_submodule
  intro h
  have he : EuclideanSpace.single k (1 : ℝ) ∈ P.toLinearMap.ker := by
    rw [h]
    exact Submodule.mem_top
  change (EuclideanSpace.single k (1 : ℝ)) k = 0 at he
  simp [EuclideanSpace.single_apply] at he

/-- The nonnegative coordinate half-space is measurable. -/
private theorem rg_half_measurable {n : ℕ} (k : Fin n) :
    MeasurableSet (coordinateHalfSpace k) := by
  let P : E n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  exact (isClosed_le continuous_const P.continuous).measurableSet

/-- Reflection sends the closed positive half-space to the closed negative
half-space, which agrees almost everywhere with the open complement. -/
private theorem rg_image_half_ae {n : ℕ} (k : Fin n) :
    (rgReflection k '' coordinateHalfSpace k : Set (E n)) =ᵐ[volume]
      (coordinateHalfSpace k)ᶜ := by
  have himage : rgReflection k '' coordinateHalfSpace k =
      {x : E n | x k ≤ 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change 0 ≤ y k at hy
      change coordinateReflection k y k ≤ 0
      rw [rg_reflect_apply, if_pos rfl]
      linarith
    · intro hx
      change x k ≤ 0 at hx
      refine ⟨coordinateReflection k x, ?_, rg_reflect_twice k x⟩
      change 0 ≤ coordinateReflection k x k
      rw [rg_reflect_apply, if_pos rfl]
      linarith
  have hn : ∀ᵐ x : E n ∂volume, x k ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using rg_plane_null k
  rw [himage]
  filter_upwards [hn] with x hx
  change (x k ≤ 0) = (¬ 0 ≤ x k)
  apply propext
  constructor
  · intro h
    exact not_le.mpr (lt_of_le_of_ne h hx)
  · intro h
    exact (lt_of_not_ge h).le

/-- At positive time, the Gaussian is smooth in its spatial argument. -/
private theorem rg_space_smooth {n : ℕ} {A : KernelMatrix n}
    (hdet : 0 < Matrix.det A) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (matrixGaussian A t) := by
  have hmap : ContDiff ℝ ∞ (fun z : E n => (A, (t, z))) := by fun_prop
  exact matrixGaussian_joint_contDiff.comp_contDiff hmap (fun _ => ⟨hdet, ht⟩)

/-- At positive time, the Gaussian is differentiable in its time argument. -/
private theorem rg_time_diff {n : ℕ} {A : KernelMatrix n}
    (hdet : 0 < Matrix.det A) {t : ℝ} (ht : 0 < t) (z : E n) :
    DifferentiableAt ℝ (fun s : ℝ => matrixGaussian A s z) t := by
  have hmap : ContDiff ℝ ∞ (fun s : ℝ => (A, (s, z))) := by fun_prop
  have h : ContDiffOn ℝ ∞ (fun s : ℝ => matrixGaussian A s z) (Ioi 0) :=
    matrixGaussian_joint_contDiff.comp hmap.contDiffOn (by
      intro s hs
      exact ⟨hdet, hs⟩)
  exact (h.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by simp)

/-- The normal row and column of the inverse have the same zero off-diagonal entries. -/
private theorem rg_inverse_normal {n : ℕ} (k : Fin n) {A : KernelMatrix n}
    (hdet : 0 < Matrix.det A) (hblock : NormalMatrixBlock k A) :
    ∀ i : Fin n, i ≠ k → A⁻¹ k i = 0 ∧ A⁻¹ i k = 0 := by
  have hunit : IsUnit (Matrix.det A) := isUnit_iff_ne_zero.mpr hdet.ne'
  have hleft := Matrix.mul_nonsing_inv A hunit
  have hright := Matrix.nonsing_inv_mul A hunit
  intro i hi
  have hr : (A * A⁻¹) k i = A⁻¹ k i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · rw [hblock.1, one_mul]
    · intro j hj hjk
      rw [(hblock.2 j hjk).1, zero_mul]
    · simp
  have hc : (A⁻¹ * A) i k = A⁻¹ i k := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · rw [hblock.1, mul_one]
    · intro j hj hjk
      rw [(hblock.2 j hjk).2, mul_zero]
    · simp
  rw [hleft] at hr
  rw [hright] at hc
  exact ⟨by simpa [Matrix.one_apply, hi.symm] using hr.symm,
    by simpa [Matrix.one_apply, hi] using hc.symm⟩

/-- The inverse quadratic form of a normal-block matrix is invariant under reflection. -/
private theorem rg_quad_reflect {n : ℕ} (k : Fin n) {A : KernelMatrix n}
    (hdet : 0 < Matrix.det A) (hblock : NormalMatrixBlock k A) (z : E n) :
    matrixQuadratic A⁻¹ (coordinateReflection k z) = matrixQuadratic A⁻¹ z := by
  unfold matrixQuadratic
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hik : i = k
  · subst i
    by_cases hjk : j = k
    · subst j
      simp [rg_reflect_apply] <;> ring
    · simp [rg_reflect_apply, hjk, (rg_inverse_normal k hdet hblock j hjk).1]
  · by_cases hjk : j = k
    · subst j
      simp [rg_reflect_apply, hik, (rg_inverse_normal k hdet hblock i hik).2]
    · simp [rg_reflect_apply, hik, hjk]

/-- The frozen Gaussian is invariant under reflection of its displacement. -/
private theorem rg_gaussian_reflect {n : ℕ} (k : Fin n) {A : KernelMatrix n}
    (hdet : 0 < Matrix.det A) (hblock : NormalMatrixBlock k A) (t : ℝ) (z : E n) :
    matrixGaussian A t (coordinateReflection k z) = matrixGaussian A t z := by
  unfold matrixGaussian
  rw [rg_quad_reflect k hdet hblock]

/-- Translation commutes with two successive spatial Fréchet derivatives. -/
private theorem rg_hess_translate {n : ℕ} (g : E n → ℝ) (a x : E n) :
    fderiv ℝ (fderiv ℝ (fun z => g (z - a))) x =
      fderiv ℝ (fderiv ℝ g) (x - a) := by
  have he : fderiv ℝ (fun z => g (z - a)) =
      fun z => fderiv ℝ g (z - a) :=
    funext fun _ => fderiv_comp_sub a
  rw [he, fderiv_comp_sub]

/-- A time slice of order zero or one is spatially smooth. For order one,
use the frozen heat equation to express it as a finite sum of second jets. -/
private theorem rg_mixed_slice_smooth {n : ℕ} (hn : 0 < n)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {A : KernelMatrix n} (hA : MatrixElliptic lam Λ A)
    {t : ℝ} (ht : 0 < t) (q : ℕ) (hq : q ≤ 1) :
    ContDiff ℝ ∞ (fun y : E n => iteratedDeriv q (fun s => matrixGaussian A s y) t) := by
  have hspace := rg_space_smooth (matrixElliptic_det_pos hlam hlamΛ hA) ht
  have hq' : q = 0 ∨ q = 1 := by omega
  rcases hq' with rfl | rfl
  · simpa only [iteratedDeriv_zero] using hspace
  · simp only [iteratedDeriv_one]
    have hD : ContDiff ℝ ∞ (fderiv ℝ (matrixGaussian A t)) :=
      hspace.fderiv_right (by simp)
    have hDD : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (matrixGaussian A t))) :=
      hD.fderiv_right (by simp)
    have he : (fun y : E n => deriv (fun s : ℝ => matrixGaussian A s y) t) =
        fun y => ∑ i, ∑ l, A i l *
          fderiv ℝ (fderiv ℝ (matrixGaussian A t)) y
            (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single l (1 : ℝ)) :=
      funext (matrixGaussian_heat_equation hn hlam hlamΛ hA ht)
    rw [he]
    apply ContDiff.sum
    intro i hi
    apply ContDiff.sum
    intro l hl
    exact contDiff_const.mul ((hDD.clm_apply contDiff_const).clm_apply contDiff_const)

/-- A model mixed jet is one translated full-space jet or a sum of two
translated full-space jets. The reflection acts on the source only. -/
private theorem rg_model_jet {n : ℕ} (hn : 0 < n)
    (k : Fin n) (boundary : Bool) {lam Λ : ℝ}
    (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {A : KernelMatrix n} (hA : MatrixElliptic lam Λ A)
    {t : ℝ} (ht : 0 < t) (p q : ℕ) (hq : q ≤ 1) (ξ η : E n) :
    modelMixedJet k boundary p q A t ξ η =
      if boundary = true then
        gaussianMixedJet p q A t (ξ - η) +
          gaussianMixedJet p q A t (ξ - coordinateReflection k η)
      else gaussianMixedJet p q A t (ξ - η) := by
  let f : E n → ℝ := fun y => iteratedDeriv q (fun s => matrixGaussian A s y) t
  have hf : ContDiff ℝ ∞ f := rg_mixed_slice_smooth hn hlam hlamΛ hA ht q hq
  have hdet := matrixElliptic_det_pos hlam hlamΛ hA
  cases boundary
  · change iteratedFDeriv ℝ p (fun z => f (z - η)) ξ =
      iteratedFDeriv ℝ p f (ξ - η)
    exact iteratedFDeriv_comp_sub p η ξ
  · let a := coordinateReflection k η
    have he : (fun z : E n =>
        iteratedDeriv q (fun s => modelGaussian k true A s z η) t) =
        (fun z => f (z - η)) + (fun z => f (z - a)) := by
      funext z
      have hq' : q = 0 ∨ q = 1 := by omega
      rcases hq' with h | h
      · subst q
        simp [f, a, modelGaussian, reflectedGaussian, iteratedDeriv_zero]
      · subst q
        simp only [f, iteratedDeriv_one]
        change deriv (fun s : ℝ => matrixGaussian A s (z - η) +
          matrixGaussian A s (z - a)) t =
          deriv (fun s : ℝ => matrixGaussian A s (z - η)) t +
            deriv (fun s : ℝ => matrixGaussian A s (z - a)) t
        exact deriv_fun_add (rg_time_diff hdet ht _) (rg_time_diff hdet ht _)
    have hfp : ContDiff ℝ p f := contDiff_infty.mp hf p
    have hs1 : ContDiff ℝ p (fun z : E n => f (z - η)) :=
      hfp.comp (contDiff_id.sub contDiff_const)
    have hs2 : ContDiff ℝ p (fun z : E n => f (z - a)) :=
      hfp.comp (contDiff_id.sub contDiff_const)
    unfold modelMixedJet
    rw [he, iteratedFDeriv_add_apply hs1.contDiffAt hs2.contDiffAt,
      iteratedFDeriv_comp_sub p η ξ, iteratedFDeriv_comp_sub p a ξ] <;> rfl

/-- P02: reflection increases the source distance when both points lie in the
closed model half-space. -/
theorem distance_le_reflected_distance {n : ℕ} (k : Fin n)
    {ξ η : E n} (hξ : ξ ∈ coordinateHalfSpace k)
    (hη : η ∈ coordinateHalfSpace k) :
    ‖ξ - η‖ ≤ ‖ξ - coordinateReflection k η‖ := by
  change 0 ≤ ξ k at hξ
  change 0 ≤ η k at hη
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hik : i = k
  · subst i
    simp [PiLp.sub_apply, rg_reflect_apply] <;>
      nlinarith only [mul_nonneg hξ hη]
  · simp [rg_reflect_apply, hik]

/-- P02: a frozen model kernel has unit mass. -/
theorem modelGaussian_mass {n : ℕ} (hn : 0 < n)
    (k : Fin n) (boundary : Bool)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {A : KernelMatrix n} (hA : MatrixElliptic lam Λ A)
    (hblock : boundary = true → NormalMatrixBlock k A)
    {t : ℝ} (ht : 0 < t) (ξ : E n) :
    IntegrableOn (fun η => modelGaussian k boundary A t ξ η)
      (modelDomain k boundary) ∧
    (∫ η in modelDomain k boundary, modelGaussian k boundary A t ξ η) = 1 := by
  obtain ⟨hi, hm⟩ := matrixGaussian_mass hn hlam hlamΛ hA ht
  let f : E n → ℝ := fun η => matrixGaussian A t (ξ - η)
  have hf : Integrable f := hi.comp_sub_left ξ
  have hfm : (∫ η, f η) = 1 := by
    change (∫ η, matrixGaussian A t (ξ - η)) = 1
    rw [integral_sub_left_eq_self _ volume ξ]
    exact hm
  cases boundary
  · change IntegrableOn f univ ∧ (∫ η in univ, f η) = 1
    simpa only [integrableOn_univ, setIntegral_univ] using And.intro hf hfm
  · let S := coordinateHalfSpace k
    let R := rgReflection k
    have hR : Integrable (f ∘ R) :=
      (MeasureTheory.integrable_comp R f).mpr hf
    have hpart : (∫ η in S, f (R η)) = ∫ η in Sᶜ, f η := by
      calc
        _ = ∫ η in R '' S, f η :=
          (R.measurePreserving.setIntegral_image_emb
            R.toMeasurableEquiv.measurableEmbedding f S).symm
        _ = _ := setIntegral_congr_set (rg_image_half_ae k)
    change IntegrableOn (fun η => f η + f (R η)) S ∧
      (∫ η in S, f η + f (R η)) = 1
    have hR' : Integrable (fun η : E n => f (R η)) := hR
    refine ⟨hf.integrableOn.add hR'.integrableOn, ?_⟩
    calc
      _ = (∫ η in S, f η) + ∫ η in S, f (R η) :=
        integral_add hf.integrableOn hR'.integrableOn
      _ = 1 := by
        rw [hpart, integral_add_compl (rg_half_measurable k) hf, hfm]

/-- P02: the reflected kernel satisfies the homogeneous coordinate Neumann
condition at every boundary evaluation point. -/
theorem reflectedGaussian_neumann {n : ℕ} (hn : 0 < n)
    (k : Fin n) {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {A : KernelMatrix n} (hA : MatrixElliptic lam Λ A)
    (hblock : NormalMatrixBlock k A)
    {t : ℝ} (ht : 0 < t) {ξ : E n} (hξ : ξ k = 0) (η : E n) :
    fderiv ℝ (fun z => reflectedGaussian k A t z η) ξ
      (EuclideanSpace.single k (1 : ℝ)) = 0 := by
  let f : E n → ℝ := fun z => reflectedGaussian k A t z η
  let R := rgReflection k
  let e := EuclideanSpace.single k (1 : ℝ)
  let L : E n →L[ℝ] E n := R.toContinuousLinearEquiv.toContinuousLinearMap
  have hdet := matrixElliptic_det_pos hlam hlamΛ hA
  have hg := rg_space_smooth hdet ht
  have hf : ContDiff ℝ ∞ f := by
    unfold f reflectedGaussian
    exact (hg.comp (contDiff_id.sub contDiff_const)).add
      (hg.comp (contDiff_id.sub contDiff_const))
  have hfix : R ξ = ξ := by
    apply PiLp.ext
    intro i
    change coordinateReflection k ξ i = ξ i
    by_cases hi : i = k
    · subst i
      simp [rg_reflect_apply, hξ]
    · simp [rg_reflect_apply, hi]
  have he : R e = -e := by
    apply PiLp.ext
    intro i
    change coordinateReflection k e i = (-e) i
    by_cases hi : i = k <;>
      simp [rg_reflect_apply, hi, e, EuclideanSpace.single_apply]
  have hsym : f ∘ L = f := by
    funext z
    change matrixGaussian A t (R z - η) +
      matrixGaussian A t (R z - R η) =
        matrixGaussian A t (z - η) + matrixGaussian A t (z - R η)
    have h1 : R z - η = R (z - R η) := by
      rw [map_sub]
      change R z - η = R z - coordinateReflection k (coordinateReflection k η)
      rw [rg_reflect_twice]
    have h2 : R z - R η = R (z - η) := (map_sub R z η).symm
    rw [h1, h2]
    change matrixGaussian A t (coordinateReflection k (z - R η)) +
      matrixGaussian A t (coordinateReflection k (z - η)) = _
    rw [rg_gaussian_reflect k hdet hblock, rg_gaussian_reflect k hdet hblock, add_comm]
  have hfd : DifferentiableAt ℝ f (L ξ) := hf.differentiable (by simp) _
  have hcomp := (hfd.hasFDerivAt.comp ξ L.hasFDerivAt).fderiv
  rw [hsym] at hcomp
  have hap := congrArg (fun D : E n →L[ℝ] ℝ => D e) hcomp
  change fderiv ℝ f ξ e = fderiv ℝ f (R ξ) (R e) at hap
  rw [hfix, he, map_neg] at hap
  change fderiv ℝ f ξ e = 0
  linarith only [hap]

/-- P02: the model kernel satisfies the frozen heat equation. -/
theorem modelGaussian_heat_equation {n : ℕ} (hn : 0 < n)
    (k : Fin n) (boundary : Bool)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {A : KernelMatrix n} (hA : MatrixElliptic lam Λ A)
    (hblock : boundary = true → NormalMatrixBlock k A)
    {t : ℝ} (ht : 0 < t) (ξ η : E n) :
    deriv (fun s : ℝ => modelGaussian k boundary A s ξ η) t =
      ∑ i, ∑ j, A i j *
        fderiv ℝ (fderiv ℝ (fun z => modelGaussian k boundary A t z η)) ξ
          (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) := by
  have hdet := matrixElliptic_det_pos hlam hlamΛ hA
  have hg := rg_space_smooth hdet ht
  cases boundary
  · change deriv (fun s : ℝ => matrixGaussian A s (ξ - η)) t =
      ∑ i, ∑ j, A i j *
        fderiv ℝ (fderiv ℝ (fun z => matrixGaussian A t (z - η))) ξ
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    simp only [rg_hess_translate]
    exact matrixGaussian_heat_equation hn hlam hlamΛ hA ht (ξ - η)
  · let a := coordinateReflection k η
    let f : E n → ℝ := fun z => matrixGaussian A t (z - η)
    let g : E n → ℝ := fun z => matrixGaussian A t (z - a)
    have hf : ContDiff ℝ ∞ f := hg.comp (contDiff_id.sub contDiff_const)
    have hg' : ContDiff ℝ ∞ g := hg.comp (contDiff_id.sub contDiff_const)
    have hDf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    have hDg : ContDiff ℝ ∞ (fderiv ℝ g) := hg'.fderiv_right (by simp)
    have hD : fderiv ℝ (fun z => f z + g z) =
        fderiv ℝ f + fderiv ℝ g := by
      funext z
      exact fderiv_fun_add (hf.differentiable (by simp) z)
        (hg'.differentiable (by simp) z)
    change deriv (fun s : ℝ => matrixGaussian A s (ξ - η) +
      matrixGaussian A s (ξ - a)) t =
      ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (fun z => f z + g z)) ξ
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    rw [deriv_fun_add (rg_time_diff hdet ht _) (rg_time_diff hdet ht _),
      matrixGaussian_heat_equation hn hlam hlamΛ hA ht (ξ - η),
      matrixGaussian_heat_equation hn hlam hlamΛ hA ht (ξ - a), hD,
      fderiv_add (hDf.differentiable (by simp) ξ) (hDg.differentiable (by simp) ξ)]
    simp only [ContinuousLinearMap.add_apply, f, g, rg_hess_translate,
      mul_add, Finset.sum_add_distrib]

/-- P02: the model kernels have the same weighted moment bounds as the
full-space Gaussian. -/
theorem modelGaussian_moments {n : ℕ} (hn : 0 < n)
    (k : Fin n) (boundary : Bool)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ A : KernelMatrix n, MatrixElliptic lam Λ A →
      (boundary = true → NormalMatrixBlock k A) →
      ∀ p q : ℕ, p + 2 * q ≤ 3 →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 2 →
      ∀ t : ℝ, 0 < t →
      ∀ ξ ∈ modelDomain k boundary,
        IntegrableOn
          (fun η => ‖modelMixedJet k boundary p q A t ξ η‖ * ‖ξ - η‖ ^ ρ)
          (modelDomain k boundary) ∧
        (∫ η in modelDomain k boundary,
          ‖modelMixedJet k boundary p q A t ξ η‖ * ‖ξ - η‖ ^ ρ) ≤
            C * t ^ ((ρ - (p : ℝ) - 2 * (q : ℝ)) / 2) := by
  obtain ⟨C, hC, hM⟩ := gaussian_mixed_moments hn hlam hlamΛ
  refine ⟨2 * C, by positivity, ?_⟩
  intro A hA hblock p q hpq ρ hρ0 hρ2 t ht ξ hξ
  have hq : q ≤ 1 := by omega
  let J := gaussianMixedJet p q A t
  let V := fun z : E n => ‖J z‖ * ‖z‖ ^ ρ
  let U := C * t ^ ((ρ - (p : ℝ) - 2 * (q : ℝ)) / 2)
  obtain ⟨hV, hVint⟩ := hM A hA p q hpq ρ hρ0 hρ2 t ht
  have hV0 (z : E n) : 0 ≤ V z := by
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hJ : Continuous J := by
    unfold J gaussianMixedJet
    exact (contDiff_infty.mp
      (rg_mixed_slice_smooth hn hlam hlamΛ hA ht q hq) p).continuous_iteratedFDeriv'
  have hweight : Continuous (fun η : E n => ‖ξ - η‖ ^ ρ) :=
    (Real.continuous_rpow_const hρ0).comp (continuous_const.sub continuous_id).norm
  have hVint' : (∫ z, V z) ≤ U := hVint
  have hV' : Integrable V := hV
  let F : E n → ℝ := fun η => V (ξ - η)
  have hF : Integrable F := hV'.comp_sub_left ξ
  have hFi : (∫ η, F η) ≤ U := by
    change (∫ η, V (ξ - η)) ≤ U
    rw [integral_sub_left_eq_self V volume ξ]
    exact hVint'
  cases boundary
  · have he : (fun η => ‖modelMixedJet k false p q A t ξ η‖ * ‖ξ - η‖ ^ ρ) = F := by
      funext η
      rw [rg_model_jet hn k false hlam hlamΛ hA ht p q hq ξ η] <;> rfl
    rw [he]
    change IntegrableOn F univ ∧ (∫ η in univ, F η) ≤
      (2 * C) * t ^ ((ρ - (p : ℝ) - 2 * (q : ℝ)) / 2)
    rw [integrableOn_univ, setIntegral_univ]
    refine ⟨hF, hFi.trans ?_⟩
    change U ≤ _
    calc
      U ≤ 2 * U := by linarith only [hU]
      _ = _ := by dsimp [U]; ring
  · let S := coordinateHalfSpace k
    let R := rgReflection k
    let G : E n → ℝ := fun η => V (ξ - R η)
    let W : E n → ℝ := fun η => ‖J (ξ - η) + J (ξ - R η)‖ * ‖ξ - η‖ ^ ρ
    have hG : Integrable G := (MeasureTheory.integrable_comp R F).mpr hF
    have hGi : (∫ η, G η) ≤ U := by
      change (∫ η, F (R η)) ≤ U
      rw [MeasureTheory.integral_comp R F]
      exact hFi
    have hWc : Continuous W := by
      have hc1 : Continuous (fun η => J (ξ - η)) :=
        hJ.comp (continuous_const.sub continuous_id)
      have hc2 : Continuous (fun η => J (ξ - R η)) :=
        hJ.comp (continuous_const.sub R.continuous)
      exact (hc1.add hc2).norm.mul hweight
    have hWs (η : E n) (hη : η ∈ S) : W η ≤ F η + G η := by
      have hd : ‖ξ - η‖ ≤ ‖ξ - R η‖ :=
        distance_le_reflected_distance k (by exact hξ) hη
      have hp : ‖ξ - η‖ ^ ρ ≤ ‖ξ - R η‖ ^ ρ :=
        Real.rpow_le_rpow (norm_nonneg _) hd hρ0
      change ‖J (ξ - η) + J (ξ - R η)‖ * ‖ξ - η‖ ^ ρ ≤
        ‖J (ξ - η)‖ * ‖ξ - η‖ ^ ρ + ‖J (ξ - R η)‖ * ‖ξ - R η‖ ^ ρ
      calc
        _ ≤ (‖J (ξ - η)‖ + ‖J (ξ - R η)‖) * ‖ξ - η‖ ^ ρ :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _)
            (Real.rpow_nonneg (norm_nonneg _) _)
        _ = ‖J (ξ - η)‖ * ‖ξ - η‖ ^ ρ + ‖J (ξ - R η)‖ * ‖ξ - η‖ ^ ρ :=
          add_mul _ _ _
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
    have hFG : IntegrableOn (fun η => F η + G η) S :=
      hF.integrableOn.add hG.integrableOn
    have hWi : IntegrableOn W S := by
      apply hFG.mono' hWc.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (rg_half_measurable k)] with η hη
      have hW0 : 0 ≤ W η :=
        mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      rw [Real.norm_of_nonneg hW0]
      exact hWs η hη
    have he : (fun η => ‖modelMixedJet k true p q A t ξ η‖ * ‖ξ - η‖ ^ ρ) = W := by
      funext η
      rw [rg_model_jet hn k true hlam hlamΛ hA ht p q hq ξ η] <;> rfl
    rw [he]
    change IntegrableOn W S ∧ (∫ η in S, W η) ≤
      (2 * C) * t ^ ((ρ - (p : ℝ) - 2 * (q : ℝ)) / 2)
    refine ⟨hWi, ?_⟩
    calc
      _ ≤ ∫ η in S, F η + G η :=
        setIntegral_mono_on hWi hFG (rg_half_measurable k) hWs
      _ = (∫ η in S, F η) + ∫ η in S, G η :=
        integral_add hF.integrableOn hG.integrableOn
      _ ≤ (∫ η, F η) + ∫ η, G η :=
        add_le_add
          (setIntegral_le_integral hF (ae_of_all _ fun η => hV0 (ξ - η)))
          (setIntegral_le_integral hG (ae_of_all _ fun η => hV0 (ξ - R η)))
      _ ≤ U + U := add_le_add hFi hGi
      _ = _ := by dsimp [U]; ring

/-- P07: derivatives of the mass of a genuinely frozen kernel vanish.
The matrix is held fixed throughout the differentiation. -/
theorem modelGaussian_derivative_mass_zero {n : ℕ} (hn : 0 < n)
    (k : Fin n) (boundary : Bool)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {A : KernelMatrix n} (hA : MatrixElliptic lam Λ A)
    (hblock : boundary = true → NormalMatrixBlock k A)
    {p q : ℕ} (hpq0 : 0 < p + 2 * q) (hpq3 : p + 2 * q ≤ 3)
    {t : ℝ} (ht : 0 < t) (ξ : E n) :
    IntegrableOn (fun η => modelMixedJet k boundary p q A t ξ η)
      (modelDomain k boundary) ∧
    (∫ η in modelDomain k boundary, modelMixedJet k boundary p q A t ξ η) = 0 := by
  sorry

/-- The mass of a kernel whose matrix is frozen at the source point. It is not
defined to be one and in general is not one. -/
def sourceFrozenMass {n : ℕ} (k : Fin n) (boundary : Bool)
    (A : E n → KernelMatrix n) (t : ℝ) (ξ : E n) : ℝ :=
  ∫ η in modelDomain k boundary, modelGaussian k boundary (A η) t ξ η

/-- P07: differentiating the source-frozen mass is justified by Gaussian
majorants; the source matrix is not differentiated. -/
theorem sourceFrozenMass_derivative_formula {n : ℕ} (hn : 0 < n)
    (k : Fin n) (boundary : Bool)
    {lam Λ L : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) (hL : 0 ≤ L)
    (A : E n → KernelMatrix n)
    (hA : ∀ z, MatrixElliptic lam Λ (A z))
    (hblock : boundary = true → ∀ z, NormalMatrixBlock k (A z))
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    {p q : ℕ} (hpq : p + 2 * q ≤ 3) {t : ℝ} (ht : 0 < t) (ξ : E n) :
    IntegrableOn (fun η => modelMixedJet k boundary p q (A η) t ξ η)
      (modelDomain k boundary) ∧
    iteratedFDeriv ℝ p
        (fun z : E n =>
          iteratedDeriv q (fun s : ℝ => sourceFrozenMass k boundary A s z) t) ξ =
      ∫ η in modelDomain k boundary, modelMixedJet k boundary p q (A η) t ξ η := by
  sorry

/-- P07: comparing the source-frozen matrix with the matrix at the evaluation
point gains one spatial power. This is the residual mass cancellation estimate. -/
theorem sourceFrozenMass_second_order_cancellation {n : ℕ} (hn : 0 < n)
    (k : Fin n) (boundary : Bool)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ L : ℝ, 0 ≤ L →
      ∀ A : E n → KernelMatrix n,
      (∀ z, MatrixElliptic lam Λ (A z)) →
      (boundary = true → ∀ z, NormalMatrixBlock k (A z)) →
      (∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) →
      ∀ t : ℝ, 0 < t →
      ∀ ξ ∈ modelDomain k boundary,
        ‖iteratedFDeriv ℝ 2 (sourceFrozenMass k boundary A t) ξ‖ +
          |deriv (fun s : ℝ => sourceFrozenMass k boundary A s ξ) t| ≤
            C * L * t ^ (-(1 : ℝ) / 2) := by
  sorry

end

end ShenWork.HigherDim.Existence
