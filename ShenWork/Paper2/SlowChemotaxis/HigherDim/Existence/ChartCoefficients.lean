import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.NormalAtlas
import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.ReflectedGaussian

/-!
# Extended chart coefficients and pullback identities

P03 extends only the principal matrix needed for source freezing.
The lower-order coefficients are evaluated on compact chart working supports.
P04 fixes the differential and measure conventions.
-/

open MeasureTheory Set Filter Topology Laplacian
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

namespace ShenWork.HigherDim.Existence

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}

/-- A bounded smooth elliptic extension of a chart's principal matrix.
Agreement is required on a closed working box strictly inside the chart. -/
structure ExtendedPrincipalCoefficients (c : NormalChart Ω φ k) (R : ℝ) where
  /-- The globally defined source-freezing matrix. -/
  matrix : E n → KernelMatrix n
  /-- Smoothness on the whole coordinate space. -/
  smooth : ContDiff ℝ ∞ matrix
  /-- A positive lower ellipticity constant. -/
  lower : ℝ
  /-- An upper ellipticity constant. -/
  upper : ℝ
  /-- Positivity of the lower constant. -/
  lower_pos : 0 < lower
  /-- The two bounds are ordered. -/
  lower_le_upper : lower ≤ upper
  /-- Uniform ellipticity on all coordinate points. -/
  elliptic : ∀ z, MatrixElliptic lower upper (matrix z)
  /-- Agreement with the actual transformed Laplacian on the working box. -/
  agrees : EqOn matrix (chartA c) (closedCoordBox n R)
  /-- Boundary charts retain their constant normal and zero mixed blocks. -/
  normal_block : c.boundary = true → ∀ z, NormalMatrixBlock k (matrix z)
  /-- The finitely many derivatives used by the parametrix estimates are bounded. -/
  derivative_bounds :
    ∀ p : ℕ, p ≤ 3 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : E n, ‖iteratedFDeriv ℝ p matrix z‖ ≤ C

/-- P03: cut off the chart coefficients before the chart edge and interpolate
with the identity matrix. Ellipticity is preserved by convexity. -/
theorem extended_principal_nonempty (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (c : NormalChart Ω φ k)
    {R : ℝ} (hR : 0 < R) (hRc : R < c.radius) :
    Nonempty (ExtendedPrincipalCoefficients c R) := by
  sorry

/-- P03: choose one of the extensions proved to exist for each atlas chart. -/
def extendedAtlasCoefficients (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k) :
    ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i) :=
  fun i => Classical.choice
    (extended_principal_nonempty hn hΩ (A.chart i)
      (A.workRadius_pos i) (A.workRadius_lt i))

/-- P03: the extension's first-derivative bound gives a global matrix Lipschitz
bound, including points outside the original chart. -/
theorem extended_principal_lipschitz (c : NormalChart Ω φ k) {R : ℝ}
    (a : ExtendedPrincipalCoefficients c R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : E n, ‖a.matrix x - a.matrix y‖ ≤ L * ‖x - y‖ := by
  sorry

/-- P04: the coordinate Jacobian is positive everywhere in the chart source. -/
theorem chartJacobian_positive (c : NormalChart Ω φ k)
    {z : E n} (hz : z ∈ coordBox n c.radius) :
    0 < chartJacobian c z := by
  sorry

/-- P04: exact pullback formula for the Euclidean Laplacian. -/
theorem laplacian_chart_pullback (c : NormalChart Ω φ k)
    {f : Scalar n} (hf : ContDiffOn ℝ 2 f c.target)
    {z : E n} (hz : z ∈ coordBox n c.radius) :
    Δ f (c.ofChart z) =
      (∑ i, ∑ j, chartA c z i j *
        fderiv ℝ (fderiv ℝ (fun y => f (c.ofChart y))) z
          (coordBasis n i) (coordBasis n j)) +
      ∑ j, chartB c z j *
        fderiv ℝ (fun y => f (c.ofChart y)) z (coordBasis n j) := by
  sorry

/-- P04: the outward normal derivative is minus the inward coordinate derivative
at a boundary-chart boundary point. -/
theorem normal_derivative_chart_pullback
    (hΩ : IsSmoothBoundedDomain Ω φ) (c : NormalChart Ω φ k)
    (hc : c.boundary = true) {f : Scalar n}
    (hf : ContDiffOn ℝ 1 f c.target)
    {z : E n} (hz : z ∈ coordBox n c.radius) (hzk : z k = 0) :
    fderiv ℝ f (c.ofChart z) (outwardNormal φ (c.ofChart z)) =
      -fderiv ℝ (fun y => f (c.ofChart y)) z (coordBasis n k) := by
  sorry

/-- P04: the exact volume change of variables. The difference between the open
and closed model half-space is a null hyperplane. -/
theorem chart_integral_change_of_variables
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (c : NormalChart Ω φ k) {f : Scalar n}
    (hf : IntegrableOn f (c.target ∩ Ω)) :
    IntegrableOn
      (fun z => chartJacobian c z * f (c.ofChart z))
      (coordBox n c.radius ∩ modelDomain k c.boundary) ∧
    (∫ x in c.target ∩ Ω, f x) =
      ∫ z in coordBox n c.radius ∩ modelDomain k c.boundary,
        chartJacobian c z * f (c.ofChart z) := by
  sorry

/-- A coordinate input with explicit zero extension outside the chart source. -/
def chartCoordinateInput (c : NormalChart Ω φ k)
    (χ f : Scalar n) (η : E n) : ℝ := by
  classical
  exact if η ∈ coordBox n c.radius then χ (c.ofChart η) * f (c.ofChart η) else 0

/-- The source-frozen kernel belonging to one extended chart. -/
def chartKernel (c : NormalChart Ω φ k) {R : ℝ}
    (a : ExtendedPrincipalCoefficients c R)
    (t : ℝ) (ξ η : E n) : ℝ :=
  modelGaussian k c.boundary (a.matrix η) t ξ η

/-- The local approximate operator uses coordinate volume. -/
def chartApprox (c : NormalChart Ω φ k) {R : ℝ}
    (a : ExtendedPrincipalCoefficients c R) (χ : Scalar n)
    (t : ℝ) (f : Scalar n) (ξ : E n) : ℝ :=
  ∫ η in modelDomain k c.boundary,
    chartKernel c a t ξ η * chartCoordinateInput c χ f η

/-- The same local kernel expressed against physical volume. Its inverse
Jacobian factor is essential. -/
def chartPhysicalKernel (c : NormalChart Ω φ k) {R : ℝ}
    (a : ExtendedPrincipalCoefficients c R) (χ : Scalar n)
    (t : ℝ) (ξ y : E n) : ℝ := by
  classical
  exact if y ∈ c.target then
    χ y * chartKernel c a t ξ (c.toChart y) /
      chartJacobian c (c.toChart y)
  else 0

/-- P04: the coordinate-volume and physical-volume formulas agree. -/
theorem chartApprox_eq_physical_integral
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {t : ℝ} (ht : 0 < t)
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) (ξ : E n) :
    IntegrableOn
        (fun y => chartPhysicalKernel (A.chart i) (a i) (A.cutoff i) t ξ y * f y)
        Ω ∧
      chartApprox (A.chart i) (a i) (A.cutoff i) t f ξ =
        ∫ y in Ω,
          chartPhysicalKernel (A.chart i) (a i) (A.cutoff i) t ξ y * f y := by
  sorry

end

end ShenWork.HigherDim.Existence
