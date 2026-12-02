import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.Base
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Matrix Gaussians

The constant-coefficient kernels and quantitative estimates used by P01.
The matrix inequalities are stated explicitly in Euclidean coordinates.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

namespace ShenWork.HigherDim.Existence

noncomputable section

/-- Real square matrices acting on the ambient Euclidean coordinates. -/
abbrev KernelMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The operator norm on continuous linear maps out of matrices, supplied explicitly
because the matrix topology is not reducibly the elementwise-norm topology. -/
instance kernelMatrixCLMNorm {n : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] : Norm (KernelMatrix n →L[ℝ] G) :=
  ContinuousLinearMap.hasOpNorm

/-- The quadratic form associated with a real matrix. -/
def matrixQuadratic {n : ℕ} (A : KernelMatrix n) (z : E n) : ℝ :=
  ∑ i, ∑ j, z i * A i j * z j

/-- Symmetry and two specified Euclidean ellipticity bounds. -/
def MatrixElliptic {n : ℕ} (lam Λ : ℝ) (A : KernelMatrix n) : Prop :=
  A.transpose = A ∧
    ∀ z : E n,
      lam * ‖z‖ ^ 2 ≤ matrixQuadratic A z ∧
      matrixQuadratic A z ≤ Λ * ‖z‖ ^ 2

/-- The constant-coefficient Gaussian. Assertions concerning it use positive time
and positive-definite matrices. -/
def matrixGaussian {n : ℕ} (A : KernelMatrix n) (t : ℝ) (z : E n) : ℝ :=
  (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
    (Matrix.det A) ^ (-(1 : ℝ) / 2) *
    Real.exp (-matrixQuadratic A⁻¹ z / (4 * t))

/-- The spatial `k`-jet of the `j`-th time derivative of the Gaussian. -/
def gaussianMixedJet {n : ℕ} (k j : ℕ) (A : KernelMatrix n)
    (t : ℝ) (z : E n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => E n) ℝ :=
  iteratedFDeriv ℝ k
    (fun y : E n => iteratedDeriv j (fun s : ℝ => matrixGaussian A s y) t) z

/-- P01: positive ellipticity implies a positive determinant. -/
theorem matrixElliptic_det_pos {n : ℕ} {lam Λ : ℝ}
    (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) {A : KernelMatrix n}
    (hA : MatrixElliptic lam Λ A) :
    0 < Matrix.det A := by
  have hpA : A.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · rw [Matrix.IsHermitian]
      ext i j
      have hij := congrArg (fun M : KernelMatrix n => M i j) hA.1
      simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial] using hij
    · intro x hx
      let z : E n := WithLp.toLp 2 x
      have hz : z ≠ 0 := by
        intro he
        apply hx
        funext i
        have hi := congrArg (fun w : E n => w i) he
        change x i = 0 at hi
        exact hi
      have hp : 0 < matrixQuadratic A z :=
        lt_of_lt_of_le (mul_pos hlam (pow_pos (norm_pos_iff.mpr hz) 2)) (hA.2 z).1
      simpa only [matrixQuadratic, z, PiLp.toLp_apply, dotProduct, Matrix.mulVec,
        star_trivial, Finset.mul_sum, mul_assoc] using hp
  exact hpA.det_pos

/-- The determinant of a matrix-valued family with smooth entries is smooth,
by its finite Leibniz expansion. -/
private theorem gaussian_det_of_entries_contDiff {D : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ} {F : D → KernelMatrix n}
    (h : ∀ i j, ContDiff ℝ ∞ (fun x => F x i j)) :
    ContDiff ℝ ∞ (fun x => Matrix.det (F x)) := by
  simp only [Matrix.det_apply']
  apply ContDiff.sum
  intro σ hσ
  apply contDiff_const.mul
  apply contDiff_prod
  intro i hi
  exact h (σ i) i

/-- P01: the explicit formula is smooth wherever its time and determinant
arguments are positive. -/
theorem matrixGaussian_joint_contDiff {n : ℕ} :
    ContDiffOn ℝ ∞
      (fun q : KernelMatrix n × (ℝ × E n) =>
        matrixGaussian q.1 q.2.1 q.2.2)
      {q | 0 < Matrix.det q.1 ∧ 0 < q.2.1} := by
  intro q hq
  change 0 < Matrix.det q.1 ∧ 0 < q.2.1 at hq
  let Q := KernelMatrix n × (ℝ × E n)
  have ht : 0 < q.2.1 := hq.2
  have hM : ∀ i j : Fin n, ContDiff ℝ ∞ (fun p : Q => p.1 i j) := by
    intro i j
    have h : ContDiff ℝ ∞ (fun A : KernelMatrix n => A i j) :=
      contDiff_apply_apply ℝ ℝ i j
    exact h.comp contDiff_fst
  have hd : ContDiff ℝ ∞ (fun p : Q => Matrix.det p.1) :=
    gaussian_det_of_entries_contDiff hM
  have hAdj : ∀ i j : Fin n, ContDiff ℝ ∞ (fun p : Q => p.1.adjugate i j) := by
    intro i j
    simp only [Matrix.adjugate_apply]
    apply gaussian_det_of_entries_contDiff
    intro k l
    by_cases hk : k = j
    · simp only [Matrix.updateRow_apply, if_pos hk]
      exact contDiff_const
    · simp only [Matrix.updateRow_apply, if_neg hk]
      exact hM k l
  have hR : ∀ i j : Fin n, ContDiffAt ℝ ∞ (fun p : Q => (p.1⁻¹) i j) q := by
    intro i j
    simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul] using
      (hd.contDiffAt.inv hq.1.ne').mul (hAdj i j).contDiffAt
  have hvec : ContDiff ℝ ∞ (fun p : Q => p.2.2) := by fun_prop
  have hZ : ∀ i : Fin n, ContDiff ℝ ∞ (fun p : Q => p.2.2 i) := by
    intro i
    let L : E n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
    exact L.contDiff.comp hvec
  have hQ : ContDiffAt ℝ ∞ (fun p : Q => matrixQuadratic (p.1⁻¹) p.2.2) q := by
    unfold matrixQuadratic
    apply ContDiffAt.sum
    intro i hi
    apply ContDiffAt.sum
    intro j hj
    exact ((hZ i).contDiffAt.mul (hR i j)).mul (hZ j).contDiffAt
  have hT : ContDiff ℝ ∞ (fun p : Q => 4 * Real.pi * p.2.1) := by fun_prop
  have h4t : ContDiff ℝ ∞ (fun p : Q => 4 * p.2.1) := by fun_prop
  have hpos : 0 < 4 * Real.pi * q.2.1 := by positivity
  have hden : 4 * q.2.1 ≠ 0 := by positivity
  have hpT : ContDiffAt ℝ ∞
      (fun p : Q => (4 * Real.pi * p.2.1) ^ (-(n : ℝ) / 2)) q :=
    hT.contDiffAt.rpow_const_of_ne hpos.ne'
  have hpD : ContDiffAt ℝ ∞
      (fun p : Q => (Matrix.det p.1) ^ (-(1 : ℝ) / 2)) q :=
    hd.contDiffAt.rpow_const_of_ne hq.1.ne'
  have he : ContDiffAt ℝ ∞
      (fun p : Q => Real.exp (-matrixQuadratic (p.1⁻¹) p.2.2 / (4 * p.2.1))) q :=
    (hQ.neg.div h4t.contDiffAt hden).exp
  exact ((hpT.mul hpD).mul he).contDiffWithinAt

/-- The ellipticity inequality is precisely the positive-definite matrix criterion
on the underlying coordinate vectors. -/
private theorem mg_posDef {n : ℕ} {lam Λ : ℝ} {A : KernelMatrix n}
    (hlam : 0 < lam) (hA : MatrixElliptic lam Λ A) : A.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [Matrix.IsHermitian]
    ext i j
    have hij := congrArg (fun M : KernelMatrix n => M i j) hA.1
    simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial] using hij
  · intro x hx
    let z : E n := WithLp.toLp 2 x
    have hz : z ≠ 0 := by
      intro he
      apply hx
      funext i
      have hi := congrArg (fun w : E n => w i) he
      change x i = 0 at hi
      exact hi
    have hp : 0 < matrixQuadratic A z :=
      lt_of_lt_of_le (mul_pos hlam (pow_pos (norm_pos_iff.mpr hz) 2)) (hA.2 z).1
    simpa only [matrixQuadratic, z, PiLp.toLp_apply, dotProduct, Matrix.mulVec,
      star_trivial, Finset.mul_sum, mul_assoc] using hp

/-- The quadratic form in Euclidean coordinates is diagonal in an orthonormal
eigenbasis of a Hermitian real matrix. -/
private theorem mg_quadratic_eigenbasis {n : ℕ} {B : KernelMatrix n}
    (hB : B.IsHermitian) (z : E n) :
    matrixQuadratic B z =
      ∑ i, hB.eigenvalues i * (hB.eigenvectorBasis.repr z i) ^ 2 := by
  let b := hB.eigenvectorBasis
  let d := hB.eigenvalues
  let L : E n →ₗ[ℝ] E n := Matrix.toEuclideanLin B
  have hL (j : Fin n) : L (b j) = d j • b j := by
    apply PiLp.ext
    intro i
    exact congrFun (hB.mulVec_eigenvectorBasis j) i
  have hLz : L z = ∑ i, (b.repr z i * d i) • b i := by
    calc
      L z = L (∑ i, b.repr z i • b i) := congrArg L (b.sum_repr z).symm
      _ = _ := by simp only [map_sum, map_smul, hL, smul_smul]
  calc
    matrixQuadratic B z = inner ℝ z (L z) := by
      rw [matrixQuadratic, PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Real.inner_apply, L, Matrix.toEuclideanLin_apply, PiLp.toLp_apply,
        Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      rw [hLz, inner_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [real_inner_smul_right, real_inner_comm (b i) z, ← b.repr_apply_apply]
      change b.repr z i * d i * b.repr z i = d i * (b.repr z i) ^ 2
      ring

/-- P01: normalization of the matrix Gaussian with respect to Euclidean volume. -/
theorem matrixGaussian_mass {n : ℕ} (hn : 0 < n)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {A : KernelMatrix n} (hA : MatrixElliptic lam Λ A)
    {t : ℝ} (ht : 0 < t) :
    Integrable (matrixGaussian A t) ∧
      (∫ z : E n, matrixGaussian A t z) = 1 := by
  let B : KernelMatrix n := A⁻¹
  have hpB : B.PosDef := (mg_posDef hlam hA).inv
  let b := hpB.isHermitian.eigenvectorBasis
  let d := hpB.isHermitian.eigenvalues
  have hd (i : Fin n) : 0 < d i := hpB.eigenvalues_pos i
  have hdet : 0 < Matrix.det A := matrixElliptic_det_pos hlam hlamΛ hA
  have hprod : (∏ i, d i) = (Matrix.det A)⁻¹ := by
    calc
      (∏ i, d i) = Matrix.det B := by
        exact hpB.isHermitian.det_eq_prod_eigenvalues.symm
      _ = _ := by simp only [B, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  let F : (Fin n → ℝ) → ℝ := fun y =>
    ∏ i, Real.exp (-(d i / (4 * t)) * (y i) ^ 2)
  let G : E n → ℝ := fun y => F (WithLp.ofLp y)
  have hpoint (z : E n) :
      Real.exp (-matrixQuadratic B z / (4 * t)) = G (b.repr z) := by
    rw [mg_quadratic_eigenbasis hpB.isHermitian]
    change Real.exp (-(∑ i, d i * (b.repr z i) ^ 2) / (4 * t)) =
      ∏ i, Real.exp (-(d i / (4 * t)) * (b.repr z i) ^ 2)
    rw [← Real.exp_sum]
    congr 1
    rw [div_eq_mul_inv, ← Finset.sum_neg_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hint :
      (∫ z : E n, Real.exp (-matrixQuadratic B z / (4 * t))) =
        ∏ i, Real.sqrt (Real.pi / (d i / (4 * t))) := by
    calc
      _ = ∫ z : E n, G (b.repr z) := integral_congr_ae (ae_of_all _ hpoint)
      _ = ∫ y : E n, G y :=
        b.measurePreserving_measurableEquiv.integral_comp' G
      _ = ∫ y : Fin n → ℝ, F y :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp' F
      _ = _ := by
        unfold F
        rw [integral_fintype_prod_volume_eq_prod
          (ι := Fin n) (E := fun _ => ℝ)
          (fun i x => Real.exp (-(d i / (4 * t)) * x ^ 2))]
        apply Finset.prod_congr rfl
        intro i hi
        exact integral_gaussian (d i / (4 * t))
  let D : ℝ := 4 * Real.pi * t
  have hD : 0 < D := by dsimp [D]; positivity
  have hratio (i : Fin n) : Real.pi / (d i / (4 * t)) = D / d i := by
    dsimp [D]
    field_simp [(hd i).ne', ht.ne']
    <;> ring
  have hint' :
      (∫ z : E n, Real.exp (-matrixQuadratic B z / (4 * t))) =
        D ^ ((n : ℝ) / 2) * (Matrix.det A) ^ (1 / 2 : ℝ) := by
    rw [hint]
    simp_rw [hratio, Real.sqrt_eq_rpow]
    rw [Real.finsetProd_rpow _ _ (fun i _ => (div_pos hD (hd i)).le),
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hprod, div_inv_eq_mul, Real.mul_rpow (pow_nonneg hD.le _) hdet.le]
    have he : (n : ℝ) * (1 / 2 : ℝ) = (n : ℝ) / 2 := by ring
    rw [← Real.rpow_natCast_mul hD.le, he]
  have hmass : (∫ z : E n, matrixGaussian A t z) = 1 := by
    change (∫ z : E n, D ^ (-(n : ℝ) / 2) *
      (Matrix.det A) ^ (-(1 : ℝ) / 2) *
        Real.exp (-matrixQuadratic B z / (4 * t))) = 1
    rw [integral_const_mul, hint']
    have h₁ : -(n : ℝ) / 2 = -((n : ℝ) / 2) := by ring
    have h₂ : -(1 : ℝ) / 2 = -(1 / 2 : ℝ) := by ring
    rw [h₁, h₂, Real.rpow_neg hD.le, Real.rpow_neg hdet.le]
    field_simp [(Real.rpow_pos_of_pos hD ((n : ℝ) / 2)).ne',
      (Real.rpow_pos_of_pos hdet (1 / 2 : ℝ)).ne']
  exact ⟨Integrable.of_integral_ne_zero (by rw [hmass]; norm_num), hmass⟩

/-- P01: the Gaussian solves the frozen constant-coefficient heat equation. -/
theorem matrixGaussian_heat_equation {n : ℕ} (hn : 0 < n)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {A : KernelMatrix n} (hA : MatrixElliptic lam Λ A)
    {t : ℝ} (ht : 0 < t) (z : E n) :
    deriv (fun s : ℝ => matrixGaussian A s z) t =
      ∑ i, ∑ j, A i j *
        fderiv ℝ (fderiv ℝ (matrixGaussian A t)) z
          (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) := by
  let B : KernelMatrix n := A⁻¹
  let g : E n → ℝ := matrixGaussian A t
  let P : Fin n → E n →L[ℝ] ℝ := fun i => EuclideanSpace.proj (𝕜 := ℝ) i
  let R : Fin n → E n →L[ℝ] ℝ := fun i => ∑ j, B i j • P j
  let e : Fin n → E n := fun i => EuclideanSpace.single i (1 : ℝ)
  let K : ℝ := (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
    (Matrix.det A) ^ (-(1 : ℝ) / 2)
  let a : ℝ := -(4 * t)⁻¹
  let c : ℝ := -(2 * t)⁻¹
  have ht0 : t ≠ 0 := ht.ne'
  have hB : B.transpose = B := by
    dsimp [B]
    rw [Matrix.transpose_nonsing_inv, hA.1]
  have hsym (i j : Fin n) : B i j = B j i :=
    congrArg (fun M : KernelMatrix n => M j i) hB
  have hAB : A * B = 1 :=
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr
      (matrixElliptic_det_pos hlam hlamΛ hA).ne')
  have hR (i : Fin n) (y : E n) : R i y = ∑ j, B i j * y j := by
    simp only [R, P, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, EuclideanSpace.coe_proj]
  have hQ (y : E n) : matrixQuadratic B y = ∑ i, y i * R i y := by
    simp only [matrixQuadratic, hR, Finset.mul_sum, mul_assoc]
  have he (i j : Fin n) : P j (e i) = if j = i then 1 else 0 := by
    simp [P, e, PiLp.single_apply]
  have hRe (i j : Fin n) : R j (e i) = B j i := by
    simp [hR, e, PiLp.single_apply, mul_ite]
  have hq (y : E n) : HasFDerivAt (matrixQuadratic B)
      (∑ i, (y i • R i + (R i y) • P i)) y := by
    rw [funext hQ]
    exact HasFDerivAt.fun_sum fun i _ => (P i).hasFDerivAt.mul (R i).hasFDerivAt
  have hqe (y : E n) (i : Fin n) :
      (∑ j, (y j • R j + (R j y) • P j)) (e i) = 2 * R i y := by
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, hRe, he, Finset.sum_add_distrib]
    have hleft : (∑ j, y j * B j i) = R i y := by
      rw [hR]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hsym j i, mul_comm]
    rw [hleft]
    simp [mul_ite] <;> ring
  have hgform : g = fun y => K * Real.exp (a * matrixQuadratic B y) := by
    funext y
    change K * Real.exp (-matrixQuadratic B y / (4 * t)) =
      K * Real.exp (a * matrixQuadratic B y)
    have heq : -matrixQuadratic B y / (4 * t) = a * matrixQuadratic B y := by
      dsimp only [a]
      rw [div_eq_mul_inv]
      ring
    rw [heq]
  have hgD (y : E n) : HasFDerivAt g
      (K • (Real.exp (a * matrixQuadratic B y) •
        (a • (∑ i, (y i • R i + (R i y) • P i))))) y := by
    rw [hgform]
    exact (((hq y).const_mul a).exp).const_mul K
  have hca : 2 * a = c := by
    dsimp [a, c]
    field_simp [ht0] <;> ring
  have hg1 (y : E n) (i : Fin n) : fderiv ℝ g y (e i) = c * R i y * g y := by
    rw [(hgD y).fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hqe]
    rw [hgform]
    calc
      _ = (2 * a) * R i y * (K * Real.exp (a * matrixQuadratic B y)) := by ring
      _ = _ := by rw [hca]
  have hgs : ContDiff ℝ 2 g := by
    rw [hgform]
    have hqs : ContDiff ℝ 2 (matrixQuadratic B) := by
      rw [funext hQ]
      apply ContDiff.sum
      intro i hi
      exact (P i).contDiff.mul (R i).contDiff
    exact contDiff_const.mul ((contDiff_const.mul hqs).exp)
  have hgd : DifferentiableAt ℝ (fderiv ℝ g) z := by
    have hs : ContDiff ℝ 1 (fderiv ℝ g) := hgs.fderiv_right (by norm_num)
    exact hs.contDiffAt.differentiableAt (by norm_num)
  have hhess (i j : Fin n) : fderiv ℝ (fderiv ℝ g) z (e i) (e j) =
      c * B j i * g z + c ^ 2 * R i z * R j z * g z := by
    let L : (E n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e j)
    have h1 := L.hasFDerivAt.comp z hgd.hasFDerivAt
    have heq : (fun y => L (fderiv ℝ g y)) = (fun y => c * R j y * g y) :=
      funext fun y => hg1 y j
    change HasFDerivAt (fun y => L (fderiv ℝ g y))
      (L.comp (fderiv ℝ (fderiv ℝ g) z)) z at h1
    rw [heq] at h1
    have h2 := (((R j).hasFDerivAt (x := z)).const_mul c).mul
      (hgD z).differentiableAt.hasFDerivAt
    have hCLM := h1.fderiv.symm.trans h2.fderiv
    have hap := congrArg (fun M : E n →L[ℝ] ℝ => M (e i)) hCLM
    change fderiv ℝ (fderiv ℝ g) z (e i) (e j) =
      ((c * R j z) • fderiv ℝ g z + g z • (c • R j)) (e i) at hap
    rw [hap]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hg1, hRe]
    ring
  have hv : A.mulVec (fun j => R j z) = fun i => z i := by
    have hr : (fun j => R j z) = B.mulVec (fun j => z j) := by
      funext j
      exact hR j z
    rw [hr, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  have htrace : (∑ i, ∑ j, A i j * B j i) = (n : ℝ) := by
    change (∑ i, (A * B) i i) = _
    rw [hAB]
    simp
  have hcontract : (∑ i, ∑ j, A i j * R i z * R j z) = matrixQuadratic B z := by
    calc
      _ = ∑ i, R i z * (A.mulVec (fun j => R j z)) i := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by
        rw [hv, hQ]
        apply Finset.sum_congr rfl
        intro i hi
        simp only
        ring
  have hsp : (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ g) z (e i) (e j)) =
      g z * (c * (n : ℝ) + c ^ 2 * matrixQuadratic B z) := by
    simp only [hhess]
    calc
      _ = ∑ i, ∑ j, ((g z * c) * (A i j * B j i) +
          (g z * c ^ 2) * (A i j * R i z * R j z)) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, htrace, hcontract]
        ring
  let p : ℝ := -(n : ℝ) / 2
  let D : ℝ := (Matrix.det A) ^ (-(1 : ℝ) / 2)
  have hbase : 0 < 4 * Real.pi * t := by positivity
  have hbaseD : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (4 * Real.pi)
  have hpD := hbaseD.rpow_const (p := p) (Or.inl hbase.ne')
  have htD : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul 4
  have hE := ((hasDerivAt_const t (-matrixQuadratic B z)).fun_div htD
    (by positivity : 4 * t ≠ 0)).exp
  have htime := ((hpD.mul_const D).mul hE).deriv
  change deriv (fun s : ℝ => matrixGaussian A s z) t = _ at htime
  change deriv (fun s : ℝ => matrixGaussian A s z) t =
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ g) z (e i) (e j)
  rw [hsp, htime, Real.rpow_sub_one hbase.ne']
  dsimp [g, c, p, D, matrixGaussian, B]
  field_simp [ht0, Real.pi_ne_zero] <;> ring

/-- P01: uniform Gaussian majorants for the required derivatives and their first
derivatives with respect to the matrix parameter. -/
theorem gaussian_mixed_majorants {n : ℕ} (hn : 0 < n)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ A : KernelMatrix n, MatrixElliptic lam Λ A →
      ∀ k j : ℕ, k + 2 * j ≤ 3 →
      ∀ t : ℝ, 0 < t →
      ∀ z : E n,
        DifferentiableAt ℝ
          (fun B : KernelMatrix n => gaussianMixedJet k j B t z) A ∧
        ‖gaussianMixedJet k j A t z‖ +
            ‖fderiv ℝ
              (fun B : KernelMatrix n => gaussianMixedJet k j B t z) A‖ ≤
          C * t ^ (-(n : ℝ) / 2 - (k : ℝ) / 2 - (j : ℝ)) *
            Real.exp (-c * ‖z‖ ^ 2 / t) := by
  sorry

/-- The symmetric matrices satisfying the fixed lower and upper quadratic-form
bounds constitute a convex set in the space of matrix entries. -/
private theorem gaussian_elliptic_convex {n : ℕ} (lam Λ : ℝ) :
    Convex ℝ {A : KernelMatrix n | MatrixElliptic lam Λ A} := by
  intro A hA B hB a b ha hb hab
  change MatrixElliptic lam Λ A at hA
  change MatrixElliptic lam Λ B at hB
  change MatrixElliptic lam Λ (a • A + b • B)
  constructor
  · ext i j
    have haij : A j i = A i j := congrArg (fun M : KernelMatrix n => M i j) hA.1
    have hbij : B j i = B i j := congrArg (fun M : KernelMatrix n => M i j) hB.1
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, haij, hbij]
  · intro z
    have hlin : matrixQuadratic (a • A + b • B) z =
        a * matrixQuadratic A z + b * matrixQuadratic B z := by
      unfold matrixQuadratic
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hlin]
    constructor
    · calc
        lam * ‖z‖ ^ 2 = a * (lam * ‖z‖ ^ 2) + b * (lam * ‖z‖ ^ 2) := by
          rw [← add_mul, hab, one_mul]
        _ ≤ a * matrixQuadratic A z + b * matrixQuadratic B z :=
          add_le_add (mul_le_mul_of_nonneg_left (hA.2 z).1 ha)
            (mul_le_mul_of_nonneg_left (hB.2 z).1 hb)
    · calc
        a * matrixQuadratic A z + b * matrixQuadratic B z ≤
            a * (Λ * ‖z‖ ^ 2) + b * (Λ * ‖z‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hA.2 z).2 ha)
            (mul_le_mul_of_nonneg_left (hB.2 z).2 hb)
        _ = Λ * ‖z‖ ^ 2 := by rw [← add_mul, hab, one_mul]

/-- P01: changing the frozen matrix preserves a Gaussian majorant and costs one
factor of the matrix difference. -/
theorem gaussian_matrix_difference_majorant {n : ℕ} (hn : 0 < n)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ A B : KernelMatrix n,
      MatrixElliptic lam Λ A → MatrixElliptic lam Λ B →
      ∀ k j : ℕ, k + 2 * j ≤ 3 →
      ∀ t : ℝ, 0 < t →
      ∀ z : E n,
        ‖gaussianMixedJet k j A t z - gaussianMixedJet k j B t z‖ ≤
          C * ‖A - B‖ *
            t ^ (-(n : ℝ) / 2 - (k : ℝ) / 2 - (j : ℝ)) *
            Real.exp (-c * ‖z‖ ^ 2 / t) := by
  obtain ⟨C, c, hC, hc, h⟩ := gaussian_mixed_majorants hn hlam hlamΛ
  refine ⟨C, c, hC, hc, ?_⟩
  intro A B hA hB k j hkj t ht z
  let S : Set (KernelMatrix n) := {M | MatrixElliptic lam Λ M}
  let f := fun M : KernelMatrix n => gaussianMixedJet k j M t z
  let K : ℝ := C * t ^ (-(n : ℝ) / 2 - (k : ℝ) / 2 - (j : ℝ)) *
    Real.exp (-c * ‖z‖ ^ 2 / t)
  have hconv : Convex ℝ S := gaussian_elliptic_convex lam Λ
  have hAs : A ∈ S := hA
  have hBs : B ∈ S := hB
  have hdiff : ∀ M ∈ S, DifferentiableAt ℝ f M := by
    intro M hM
    exact (h M hM k j hkj t ht z).1
  have hbound : ∀ M ∈ S, ‖fderiv ℝ f M‖ ≤ K := by
    intro M hM
    exact (le_add_of_nonneg_left (norm_nonneg (f M))).trans (h M hM k j hkj t ht z).2
  calc
    ‖gaussianMixedJet k j A t z - gaussianMixedJet k j B t z‖ ≤ K * ‖A - B‖ :=
      hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hbound hBs hAs
    _ = C * ‖A - B‖ * t ^ (-(n : ℝ) / 2 - (k : ℝ) / 2 - (j : ℝ)) *
        Real.exp (-c * ‖z‖ ^ 2 / t) := by
      dsimp [K]
      ring

/-- The spatial mixed jet is continuous at each positive time.  Only time
orders zero and one occur under the prescribed order bound. -/
private theorem mg_mixed_continuous {n : ℕ} (hn : 0 < n) {lam Λ : ℝ}
    (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) {A : KernelMatrix n}
    (hA : MatrixElliptic lam Λ A) (k j : ℕ) (hkj : k + 2 * j ≤ 3)
    {t : ℝ} (ht : 0 < t) :
    Continuous (gaussianMixedJet k j A t) := by
  have hdet := matrixElliptic_det_pos hlam hlamΛ hA
  have hmap : ContDiff ℝ ∞ (fun z : E n => (A, (t, z))) := by fun_prop
  have hspace : ContDiff ℝ ∞ (matrixGaussian A t) :=
    matrixGaussian_joint_contDiff.comp_contDiff hmap (fun _ => ⟨hdet, ht⟩)
  have hj : j = 0 ∨ j = 1 := by omega
  have htime : ContDiff ℝ ∞
      (fun y : E n => iteratedDeriv j (fun s : ℝ => matrixGaussian A s y) t) := by
    rcases hj with rfl | rfl
    · simpa only [iteratedDeriv_zero] using hspace
    · simp only [iteratedDeriv_one]
      have hD : ContDiff ℝ ∞ (fderiv ℝ (matrixGaussian A t)) :=
        hspace.fderiv_right (by simp)
      have hDD : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (matrixGaussian A t))) :=
        hD.fderiv_right (by simp)
      have heq : (fun y : E n => deriv (fun s : ℝ => matrixGaussian A s y) t) =
          fun y => ∑ i, ∑ l, A i l *
            fderiv ℝ (fderiv ℝ (matrixGaussian A t)) y
              (EuclideanSpace.single i (1 : ℝ))
              (EuclideanSpace.single l (1 : ℝ)) :=
        funext (matrixGaussian_heat_equation hn hlam hlamΛ hA ht)
      rw [heq]
      apply ContDiff.sum
      intro i hi
      apply ContDiff.sum
      intro l hl
      exact contDiff_const.mul ((hDD.clm_apply contDiff_const).clm_apply contDiff_const)
  unfold gaussianMixedJet
  exact (contDiff_infty.mp htime k).continuous_iteratedFDeriv'

/-- An isotropic Gaussian is integrable for Euclidean volume, by the
one-dimensional Gaussian integral and the product-volume identity. -/
private theorem mg_radial_integrable {n : ℕ} {d : ℝ} (hd : 0 < d) :
    Integrable (fun y : E n => Real.exp (-d * ‖y‖ ^ 2)) := by
  let F : (Fin n → ℝ) → ℝ := fun y => ∏ i, Real.exp (-d * (y i) ^ 2)
  have heq (y : E n) : Real.exp (-d * ‖y‖ ^ 2) = F (WithLp.ofLp y) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change Real.exp (-d * ∑ i, (y i) ^ 2) = ∏ i, Real.exp (-d * (y i) ^ 2)
    rw [Finset.mul_sum, Real.exp_sum]
  have hi : (∫ y : E n, Real.exp (-d * ‖y‖ ^ 2)) =
      ∏ i : Fin n, Real.sqrt (Real.pi / d) := by
    calc
      _ = ∫ y : E n, F (WithLp.ofLp y) := integral_congr_ae (ae_of_all _ heq)
      _ = ∫ y : Fin n → ℝ, F y :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp' F
      _ = _ := by
        unfold F
        rw [integral_fintype_prod_volume_eq_prod
          (ι := Fin n) (E := fun _ => ℝ) (fun _ x => Real.exp (-d * x ^ 2))]
        apply Finset.prod_congr rfl
        intro i hi
        exact integral_gaussian d
  apply Integrable.of_integral_ne_zero
  rw [hi]
  exact ne_of_gt (Finset.prod_pos fun _ _ => Real.sqrt_pos.2 (div_pos Real.pi_pos hd))

/-- All real powers between zero and two can be absorbed into half the
Gaussian decay, with a constant independent of the exponent. -/
private theorem mg_weight_envelope {d r ρ : ℝ} (hd : 0 < d) (hr : 0 ≤ r)
    (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2) :
    r ^ ρ * Real.exp (-(2 * d) * r ^ 2) ≤
      (1 + d⁻¹) * Real.exp (-d * r ^ 2) := by
  have hp : r ^ ρ ≤ 1 + r ^ 2 := by
    by_cases h : r ≤ 1
    · have h1 : r ^ ρ ≤ 1 := by
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_ge' hr h (le_refl (0 : ℝ)) hρ0
      linarith only [h1, sq_nonneg r]
    · have h1 : r ^ ρ ≤ r ^ 2 := by
        simpa only [Real.rpow_two] using
          Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h)) hρ2
      linarith only [h1]
  have hu : 0 ≤ d * r ^ 2 := mul_nonneg hd.le (sq_nonneg r)
  have h1 : 1 ≤ Real.exp (d * r ^ 2) := Real.one_le_exp hu
  have h2 : d * r ^ 2 ≤ Real.exp (d * r ^ 2) := by
    linarith only [Real.add_one_le_exp (d * r ^ 2)]
  have h3 : r ^ 2 ≤ d⁻¹ * Real.exp (d * r ^ 2) := by
    calc
      r ^ 2 = d⁻¹ * (d * r ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hd.le)
  calc
    _ ≤ (1 + r ^ 2) * Real.exp (-(2 * d) * r ^ 2) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
    _ ≤ (Real.exp (d * r ^ 2) + d⁻¹ * Real.exp (d * r ^ 2)) *
        Real.exp (-(2 * d) * r ^ 2) :=
      mul_le_mul_of_nonneg_right (add_le_add h1 h3) (Real.exp_nonneg _)
    _ = (1 + d⁻¹) * (Real.exp (d * r ^ 2) *
        Real.exp (-(2 * d) * r ^ 2)) := by ring
    _ = _ := by
      have he : d * r ^ 2 + -(2 * d) * r ^ 2 = -d * r ^ 2 := by ring
      rw [← Real.exp_add, he]

/-- P01: weighted spatial moments, with integrability stated separately from the
value of the Bochner integral. -/
theorem gaussian_mixed_moments {n : ℕ} (hn : 0 < n)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ A : KernelMatrix n, MatrixElliptic lam Λ A →
      ∀ k j : ℕ, k + 2 * j ≤ 3 →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 2 →
      ∀ t : ℝ, 0 < t →
        Integrable (fun z : E n =>
          ‖gaussianMixedJet k j A t z‖ * ‖z‖ ^ ρ) ∧
        (∫ z : E n, ‖gaussianMixedJet k j A t z‖ * ‖z‖ ^ ρ) ≤
          C * t ^ ((ρ - (k : ℝ) - 2 * (j : ℝ)) / 2) := by
  obtain ⟨C, c, hC, hc, hmajor⟩ := gaussian_mixed_majorants hn hlam hlamΛ
  let d : ℝ := c / 2
  have hd : 0 < d := by dsimp only [d]; linarith only [hc]
  have hG : Integrable (fun y : E n => Real.exp (-d * ‖y‖ ^ 2)) :=
    mg_radial_integrable hd
  let J : ℝ := ∫ y : E n, Real.exp (-d * ‖y‖ ^ 2)
  have hJ : 0 ≤ J := integral_nonneg (fun _ => Real.exp_nonneg _)
  have hK : 0 ≤ 1 + d⁻¹ := add_nonneg zero_le_one (inv_nonneg.mpr hd.le)
  refine ⟨C * (1 + d⁻¹) * J + 1, ?_, ?_⟩
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hC.le hK) hJ) zero_lt_one
  intro A hA k j hkj ρ hρ0 hρ2 t ht
  let s : ℝ := Real.sqrt t
  have hs : 0 < s := Real.sqrt_pos.2 ht
  let p : ℝ := -(n : ℝ) / 2 - (k : ℝ) / 2 - (j : ℝ)
  let f : E n → ℝ := fun z => ‖gaussianMixedJet k j A t z‖ * ‖z‖ ^ ρ
  let g : E n → ℝ := fun y => f (s • y)
  let L : ℝ := C * t ^ p * s ^ ρ * (1 + d⁻¹)
  have hcoef : 0 ≤ C * t ^ p * s ^ ρ :=
    mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg ht.le _))
      (Real.rpow_nonneg hs.le _)
  have hf0 (z : E n) : 0 ≤ f z :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hfc : Continuous f :=
    (mg_mixed_continuous hn hlam hlamΛ hA k j hkj ht).norm.mul
      ((Real.continuous_rpow_const hρ0).comp continuous_norm)
  have hgc : Continuous g := hfc.comp (continuous_const.smul continuous_id)
  have hbound (y : E n) : g y ≤ L * Real.exp (-d * ‖y‖ ^ 2) := by
    have hnorm : ‖s • y‖ = s * ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    have hexp : -c * ‖s • y‖ ^ 2 / t = -(2 * d) * ‖y‖ ^ 2 := by
      rw [hnorm, mul_pow]
      have hs2 : s ^ 2 = t := Real.sq_sqrt ht.le
      rw [hs2]
      dsimp only [d]
      field_simp [ht.ne'] <;> ring
    have hweight : ‖s • y‖ ^ ρ = s ^ ρ * ‖y‖ ^ ρ := by
      rw [hnorm, Real.mul_rpow hs.le (norm_nonneg y)]
    have hj : ‖gaussianMixedJet k j A t (s • y)‖ ≤
        C * t ^ p * Real.exp (-c * ‖s • y‖ ^ 2 / t) := by
      let D := fderiv ℝ (fun B : KernelMatrix n => gaussianMixedJet k j B t (s • y)) A
      have hD : 0 ≤ ‖D‖ := by
        change 0 ≤ ContinuousLinearMap.opNorm D
        exact ContinuousLinearMap.opNorm_nonneg D
      exact (le_add_of_nonneg_right hD).trans (hmajor A hA k j hkj t ht (s • y)).2
    change ‖gaussianMixedJet k j A t (s • y)‖ * ‖s • y‖ ^ ρ ≤
      L * Real.exp (-d * ‖y‖ ^ 2)
    calc
      _ ≤ (C * t ^ p * Real.exp (-c * ‖s • y‖ ^ 2 / t)) * ‖s • y‖ ^ ρ :=
        mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg (norm_nonneg _) _)
      _ = (C * t ^ p * s ^ ρ) *
          (‖y‖ ^ ρ * Real.exp (-(2 * d) * ‖y‖ ^ 2)) := by
        rw [hexp, hweight]
        ring
      _ ≤ (C * t ^ p * s ^ ρ) * ((1 + d⁻¹) * Real.exp (-d * ‖y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mg_weight_envelope hd (norm_nonneg y) hρ0 hρ2) hcoef
      _ = _ := by dsimp only [L]; ring
  have henv : Integrable (fun y : E n => L * Real.exp (-d * ‖y‖ ^ 2)) :=
    hG.const_mul L
  have hgi : Integrable g := henv.mono' hgc.aestronglyMeasurable (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 (s • y))]
    exact hbound y)
  have hfi : Integrable f :=
    (integrable_comp_smul_iff (volume : Measure (E n)) f hs.ne').mp hgi
  refine ⟨hfi, ?_⟩
  have hgi_le : (∫ y : E n, g y) ≤ L * J := by
    have hh := integral_mono hgi henv (fun y => hbound y)
    rw [integral_const_mul] at hh
    exact hh
  have hscale : (∫ y : E n, g y) = (s ^ n)⁻¹ * ∫ z : E n, f z := by
    simpa only [g, finrank_euclideanSpace_fin, smul_eq_mul] using
      Measure.integral_comp_smul_of_nonneg (volume : Measure (E n)) f s (hR := hs.le)
  have hpower : s ^ n * t ^ p * s ^ ρ = t ^ ((ρ - (k : ℝ) - 2 * (j : ℝ)) / 2) := by
    dsimp only [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_mul ht.le,
      ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    dsimp only [p]
    ring
  change (∫ z : E n, f z) ≤
    (C * (1 + d⁻¹) * J + 1) * t ^ ((ρ - (k : ℝ) - 2 * (j : ℝ)) / 2)
  calc
    (∫ z : E n, f z) = s ^ n * (∫ y : E n, g y) := by
      rw [hscale, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hs.ne'), one_mul]
    _ ≤ s ^ n * (L * J) := mul_le_mul_of_nonneg_left hgi_le (pow_nonneg hs.le _)
    _ = (C * (1 + d⁻¹) * J) * (s ^ n * t ^ p * s ^ ρ) := by
      dsimp only [L]
      ring
    _ = (C * (1 + d⁻¹) * J) * t ^ ((ρ - (k : ℝ) - 2 * (j : ℝ)) / 2) := by
      rw [hpower]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht.le _)

end

end ShenWork.HigherDim.Existence
