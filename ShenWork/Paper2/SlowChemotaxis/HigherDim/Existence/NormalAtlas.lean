import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.Geometry

/-!
# Finite normal atlases and normal-flat cutoffs

This file contains G02 and G03. Charts are two-sided ambient charts, so
ordinary derivatives of chart maps are available on open sets. The
coordinate half-space selects the physical part of a boundary chart.
-/

open Set Filter Topology InnerProductSpace
open Laplacian
open scoped ContDiff BigOperators Matrix.Norms.Elementwise

namespace ShenWork.HigherDim.Existence

noncomputable section

variable {n : ℕ}

/-- A smooth interior or boundary chart with a specified normal coordinate. -/
structure NormalChart (Ω : Set (E n)) (φ : Scalar n) (k : Fin n) where
  /-- Whether this is a boundary chart. -/
  boundary : Bool
  /-- Radius of the open coordinate source box. -/
  radius : ℝ
  /-- The source box has positive radius. -/
  radius_pos : 0 < radius
  /-- The ambient target neighborhood. -/
  target : Set (E n)
  /-- The target is open. -/
  target_open : IsOpen target
  /-- The map from physical points to coordinates. -/
  toChart : E n → E n
  /-- The map from coordinates to physical points. -/
  ofChart : E n → E n
  /-- Smoothness of the inverse coordinate map. -/
  smooth_to : ContDiffOn ℝ ∞ toChart target
  /-- Smoothness of the parametrization. -/
  smooth_of : ContDiffOn ℝ ∞ ofChart (coordBox n radius)
  /-- Physical points in the target have valid coordinates. -/
  maps_to : MapsTo toChart target (coordBox n radius)
  /-- Coordinates in the source map into the target. -/
  maps_of : MapsTo ofChart (coordBox n radius) target
  /-- The coordinate inverse identity. -/
  left_inv :
    ∀ z ∈ coordBox n radius, toChart (ofChart z) = z
  /-- The physical inverse identity. -/
  right_inv :
    ∀ x ∈ target, ofChart (toChart x) = x
  /-- Positive normal coordinates describe the domain in a boundary chart. -/
  boundary_domain :
    boundary = true →
      ∀ z ∈ coordBox n radius, ofChart z ∈ Ω ↔ 0 < z k
  /-- Zero normal coordinates describe the boundary in a boundary chart. -/
  boundary_frontier :
    boundary = true →
      ∀ z ∈ coordBox n radius, ofChart z ∈ frontier Ω ↔ z k = 0
  /-- Boundary chart fibers are inward unit normal line segments. -/
  normal_form :
    boundary = true →
      ∀ z ∈ coordBox n radius,
        ofChart z =
          ofChart (normalProjection k z) -
            z k • outwardNormal φ (ofChart (normalProjection k z))
  /-- An interior chart has its entire target in the domain. -/
  interior_domain :
    boundary = false → target ⊆ Ω
  /-- Interior charts may be chosen as translations. -/
  interior_translation :
    boundary = false →
      ∃ center : E n, ∀ z ∈ coordBox n radius, ofChart z = center + z

/-- The principal matrix of the Laplacian in the coordinates of a chart. -/
noncomputable def chartA {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) (z : E n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    ∑ ℓ : Fin n,
      (fderiv ℝ c.toChart (c.ofChart z) (coordBasis n ℓ)) i *
        (fderiv ℝ c.toChart (c.ofChart z) (coordBasis n ℓ)) j

/-- The first-order coefficient of the Laplacian in chart coordinates. -/
noncomputable def chartB {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) (z : E n) (j : Fin n) : ℝ :=
  ∑ ℓ : Fin n,
    (fderiv ℝ (fderiv ℝ c.toChart) (c.ofChart z)
      (coordBasis n ℓ) (coordBasis n ℓ)) j

/-- The absolute Jacobian determinant for physical volume in chart coordinates. -/
noncomputable def chartJacobian {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) (z : E n) : ℝ :=
  |Matrix.det
    (fun i j : Fin n =>
      (fderiv ℝ c.ofChart z (coordBasis n j)) i)|

/-- The coordinate integration domain of a chart. -/
def chartModel {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) : Set (E n) :=
  if c.boundary then modelHalfSpace k else Set.univ

/-- A boundary point admits a normal chart with any chosen coordinate index. -/
theorem exists_boundary_normal_chart {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (k : Fin n) {x : E n}
    (hx : x ∈ frontier Ω) :
    ∃ c : NormalChart Ω φ k,
      c.boundary = true ∧ c.ofChart 0 = x := by
  sorry

/-- An interior point admits an interior translation chart. -/
theorem exists_interior_chart {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (k : Fin n) {x : E n}
    (hx : x ∈ Ω) :
    ∃ c : NormalChart Ω φ k,
      c.boundary = false ∧ c.ofChart 0 = x := by
  sorry

/-- The principal matrix is symmetric at every coordinate point. -/
theorem chartA_symmetric {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) (z : E n) (i j : Fin n) :
    chartA c z i j = chartA c z j i := by
  sorry

/-- Chart coefficients and the Jacobian are smooth on the coordinate source. -/
theorem chart_coefficients_smooth {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) :
    ContDiffOn ℝ ∞ (chartA c) (coordBox n c.radius) ∧
      ContDiffOn ℝ ∞ (fun z => chartB c z) (coordBox n c.radius) ∧
      ContDiffOn ℝ ∞ (chartJacobian c) (coordBox n c.radius) := by
  sorry

/-- The Jacobian determinant does not vanish inside a chart. -/
theorem chartJacobian_pos {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) {z : E n}
    (hz : z ∈ coordBox n c.radius) :
    0 < chartJacobian c z := by
  sorry

/-- The principal matrix has uniform ellipticity bounds on a smaller closed box. -/
theorem chart_ellipticity {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) {r : ℝ} (hr : 0 < r)
    (hrc : r < c.radius) :
    ∃ lam Λ : ℝ, 0 < lam ∧ lam ≤ Λ ∧
      ∀ z ∈ closedCoordBox n r, ∀ ξ : E n,
        lam * ‖ξ‖ ^ 2 ≤
          ∑ i : Fin n, ∑ j : Fin n, chartA c z i j * ξ i * ξ j ∧
        (∑ i : Fin n, ∑ j : Fin n, chartA c z i j * ξ i * ξ j) ≤
          Λ * ‖ξ‖ ^ 2 := by
  sorry

/-- Normal coordinates have unit normal diffusion and no mixed normal terms. -/
theorem normal_chart_principal_block {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {k : Fin n}
    (c : NormalChart Ω φ k) (hc : c.boundary = true)
    {z : E n} (hz : z ∈ coordBox n c.radius) :
    chartA c z k k = 1 ∧
      ∀ j : Fin n, j ≠ k → chartA c z k j = 0 := by
  sorry

/-- The coordinate coefficients of an interior translation chart are constant. -/
theorem interior_chart_coefficients {Ω : Set (E n)} {φ : Scalar n}
    {k : Fin n} (c : NormalChart Ω φ k) (hc : c.boundary = false)
    {z : E n} (hz : z ∈ coordBox n c.radius) :
    chartA c z = 1 ∧ (∀ j : Fin n, chartB c z j = 0) ∧
      chartJacobian c z = 1 := by
  sorry

/-- The ordinary Laplacian transforms to the stated second-order operator. -/
theorem chart_laplacian_formula {Ω : Set (E n)} {φ : Scalar n}
    {k : Fin n} (c : NormalChart Ω φ k) {f : Scalar n}
    (hf : ContDiffOn ℝ 2 f c.target) {z : E n}
    (hz : z ∈ coordBox n c.radius) :
    Δ f (c.ofChart z) =
      (∑ i : Fin n, ∑ j : Fin n,
        chartA c z i j *
          fderiv ℝ (fderiv ℝ (fun y => f (c.ofChart y))) z
            (coordBasis n i) (coordBasis n j)) +
      ∑ j : Fin n,
        chartB c z j *
          fderiv ℝ (fun y => f (c.ofChart y)) z (coordBasis n j) := by
  sorry

/-- On the boundary, the outward normal derivative is minus the normal coordinate derivative. -/
theorem chart_normal_derivative_formula {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {k : Fin n}
    (c : NormalChart Ω φ k) (hc : c.boundary = true)
    {f : Scalar n} (hf : ContDiffOn ℝ 1 f c.target)
    {z : E n} (hz : z ∈ coordBox n c.radius) (hzk : z k = 0) :
    fderiv ℝ f (c.ofChart z) (outwardNormal φ (c.ofChart z)) =
      -fderiv ℝ (fun y => f (c.ofChart y)) z (coordBasis n k) := by
  sorry

/-- A finite normal atlas with compactly supported, normal-flat square cutoffs. -/
structure NormalAtlas (Ω : Set (E n)) (φ : Scalar n) (k : Fin n) where
  /-- Number of charts. -/
  count : ℕ
  /-- The finite chart family. -/
  chart : Fin count → NormalChart Ω φ k
  /-- The smooth ambient cutoffs. -/
  cutoff : Fin count → Scalar n
  /-- Radius of the compact working region for each chart. -/
  workRadius : Fin count → ℝ
  /-- Every working radius is positive. -/
  workRadius_pos : ∀ i, 0 < workRadius i
  /-- Every working region has a buffer inside its chart source. -/
  workRadius_lt : ∀ i, workRadius i < (chart i).radius
  /-- Each cutoff is smooth on the ambient Euclidean space. -/
  cutoff_smooth : ∀ i, ContDiff ℝ ∞ (cutoff i)
  /-- Each cutoff has compact support. -/
  cutoff_compact : ∀ i, HasCompactSupport (cutoff i)
  /-- The support lies in the chart target. -/
  cutoff_support : ∀ i, tsupport (cutoff i) ⊆ (chart i).target
  /-- The support lies in the buffered working part of the chart. -/
  cutoff_working :
    ∀ i, tsupport (cutoff i) ⊆
      (chart i).ofChart '' coordBox n (workRadius i)
  /-- The squares of the cutoffs form a partition of unity on the closure. -/
  square_partition :
    ∀ x ∈ closure Ω, ∑ i : Fin count, (cutoff i x) ^ 2 = 1
  /-- Every cutoff has zero normal derivative on the boundary. -/
  cutoff_neumann : ∀ i, NeumannBC Ω φ (cutoff i)
  /-- Interior cutoff supports stay inside the domain. -/
  interior_support :
    ∀ i, (chart i).boundary = false → tsupport (cutoff i) ⊆ Ω
  /-- Boundary cutoffs are constant on sufficiently short normal fibers. -/
  boundary_flat :
    ∀ i, (chart i).boundary = true →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ z ∈ coordBox n (chart i).radius, |z k| < ε →
          cutoff i ((chart i).ofChart z) =
            cutoff i ((chart i).ofChart (normalProjection k z))

/-- A smooth bounded domain has a finite normal atlas with a chosen normal index. -/
theorem exists_normal_atlas_at_index {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (k : Fin n) :
    Nonempty (NormalAtlas Ω φ k) := by
  sorry

/-- In positive dimension a smooth bounded domain has a finite normal atlas. -/
theorem exists_normal_atlas (hn : 0 < n) {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    ∃ k : Fin n, Nonempty (NormalAtlas Ω φ k) := by
  sorry

/-- The chart targets of a normal atlas cover the closure of the domain. -/
theorem normal_atlas_covers {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (A : NormalAtlas Ω φ k) :
    ∀ x ∈ closure Ω, ∃ i : Fin A.count, x ∈ (A.chart i).target := by
  sorry

/-- All specified finite-order chart and coefficient derivatives are uniformly bounded. -/
theorem atlas_coeff_bounds {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (A : NormalAtlas Ω φ k) (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ i : Fin A.count, ∀ z ∈ closedCoordBox n (A.workRadius i),
        ‖iteratedFDeriv ℝ r (A.chart i).ofChart z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ r (A.chart i).toChart ((A.chart i).ofChart z)‖ ≤ C ∧
        ‖iteratedFDeriv ℝ r (chartA (A.chart i)) z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ r (fun y => chartB (A.chart i) y) z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ r (chartJacobian (A.chart i)) z‖ ≤ C := by
  sorry

end

end ShenWork.HigherDim.Existence
