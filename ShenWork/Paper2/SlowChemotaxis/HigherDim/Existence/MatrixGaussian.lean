import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.Base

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
  sorry

/-- P01: the explicit formula is smooth wherever its time and determinant
arguments are positive. -/
theorem matrixGaussian_joint_contDiff {n : ℕ} :
    ContDiffOn ℝ ∞
      (fun q : KernelMatrix n × (ℝ × E n) =>
        matrixGaussian q.1 q.2.1 q.2.2)
      {q | 0 < Matrix.det q.1 ∧ 0 < q.2.1} := by
  sorry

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
  sorry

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
