import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.Base
import ShenWork.Paper2.SlowChemotaxis.HigherDim.DomainGeometry

/-!
# Compact boundary geometry and normal coordinates

This file contains G01 and the concrete coordinate operations used by the
normal atlas. The outward normal is used only where the defining gradient
is nonzero.
-/

open Set Filter Topology InnerProductSpace
open scoped ContDiff BigOperators

namespace ShenWork.HigherDim.Existence

noncomputable section

variable {n : ℕ}

/-- The standard Euclidean coordinate vector with index `j`. -/
noncomputable def coordBasis (n : ℕ) (j : Fin n) : E n :=
  EuclideanSpace.single j (1 : ℝ)

/-- The open coordinate box of radius `R` about zero. -/
def coordBox (n : ℕ) (R : ℝ) : Set (E n) :=
  {z | ∀ j : Fin n, |z j| < R}

/-- The closed coordinate box of radius `R` about zero. -/
def closedCoordBox (n : ℕ) (R : ℝ) : Set (E n) :=
  {z | ∀ j : Fin n, |z j| ≤ R}

/-- Orthogonal projection onto the coordinate hyperplane with normal index `k`. -/
noncomputable def normalProjection (k : Fin n) (z : E n) : E n :=
  z - z k • coordBasis n k

/-- The closed model half-space with inward normal coordinate `k`. -/
def modelHalfSpace (k : Fin n) : Set (E n) :=
  {z | 0 ≤ z k}

/-- The outward unit normal associated with a defining function. -/
noncomputable def outwardNormal (φ : Scalar n) (x : E n) : E n :=
  ‖gradient φ x‖⁻¹ • gradient φ x

/-- The domain structure supplies a nonempty domain. -/
theorem domain_nonempty {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    Ω.Nonempty := by
  sorry

/-- The closure of a smooth bounded domain is compact. -/
theorem compact_closure {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    IsCompact (closure Ω) := by
  sorry

/-- The boundary of a smooth bounded domain is compact. -/
theorem compact_frontier {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    IsCompact (frontier Ω) := by
  sorry

/-- Regularity of the defining function excludes additional zero-level components. -/
theorem frontier_eq_zero_level {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    frontier Ω = {x | φ x = 0} := by
  sorry

/-- The defining gradient has a positive uniform lower bound on the boundary. -/
theorem boundary_gradient_lower_bound {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ frontier Ω, c ≤ ‖gradient φ x‖ := by
  sorry

/-- The normalized defining gradient has unit length on the boundary. -/
theorem outwardNormal_norm {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {x : E n}
    (hx : x ∈ frontier Ω) :
    ‖outwardNormal φ x‖ = 1 := by
  sorry

/-- The outward normal is smooth on the open set where the gradient is nonzero. -/
theorem outwardNormal_smooth {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    ContDiffOn ℝ ∞ (outwardNormal φ) {x | gradient φ x ≠ 0} := by
  sorry

/-- Normalization of the defining gradient does not change the Neumann condition. -/
theorem neumann_iff_unit_normal {Ω : Set (E n)} {φ f : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    NeumannBC Ω φ f ↔
      ∀ x ∈ frontier Ω,
        fderivWithin ℝ f (closure Ω) x (outwardNormal φ x) = 0 := by
  sorry

/-- Projection onto the normal coordinate hyperplane preserves an open box. -/
theorem normalProjection_mem_box {R : ℝ} (hR : 0 < R)
    (k : Fin n) {z : E n} (hz : z ∈ coordBox n R) :
    normalProjection k z ∈ coordBox n R := by
  sorry

/-- A smaller closed coordinate box lies in a larger open coordinate box. -/
theorem closedCoordBox_subset_coordBox {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) :
    closedCoordBox n r ⊆ coordBox n R := by
  sorry

end

end ShenWork.HigherDim.Existence
