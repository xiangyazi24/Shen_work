import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.Base
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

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

/-- P01: normalization of the matrix Gaussian with respect to Euclidean volume. -/
theorem matrixGaussian_mass {n : ℕ} (hn : 0 < n)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {A : KernelMatrix n} (hA : MatrixElliptic lam Λ A)
    {t : ℝ} (ht : 0 < t) :
    Integrable (matrixGaussian A t) ∧
      (∫ z : E n, matrixGaussian A t z) = 1 := by
  sorry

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
  sorry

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
