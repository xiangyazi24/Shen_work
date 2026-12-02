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
  sorry

end

end ShenWork.HigherDim.Existence
