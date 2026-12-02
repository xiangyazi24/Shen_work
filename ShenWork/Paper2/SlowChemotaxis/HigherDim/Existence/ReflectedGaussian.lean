import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.MatrixGaussian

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

/-- P02: reflection increases the source distance when both points lie in the
closed model half-space. -/
theorem distance_le_reflected_distance {n : ℕ} (k : Fin n)
    {ξ η : E n} (hξ : ξ ∈ coordinateHalfSpace k)
    (hη : η ∈ coordinateHalfSpace k) :
    ‖ξ - η‖ ≤ ‖ξ - coordinateReflection k η‖ := by
  sorry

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
  sorry

/-- P02: the reflected kernel satisfies the homogeneous coordinate Neumann
condition at every boundary evaluation point. -/
theorem reflectedGaussian_neumann {n : ℕ} (hn : 0 < n)
    (k : Fin n) {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {A : KernelMatrix n} (hA : MatrixElliptic lam Λ A)
    (hblock : NormalMatrixBlock k A)
    {t : ℝ} (ht : 0 < t) {ξ : E n} (hξ : ξ k = 0) (η : E n) :
    fderiv ℝ (fun z => reflectedGaussian k A t z η) ξ
      (EuclideanSpace.single k (1 : ℝ)) = 0 := by
  sorry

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
  sorry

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
  sorry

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
