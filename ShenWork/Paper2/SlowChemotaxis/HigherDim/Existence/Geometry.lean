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
  exact hΩ.isConnected.nonempty

/-- The closure of a smooth bounded domain is compact. -/
theorem compact_closure {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    IsCompact (closure Ω) := by
  exact hΩ.isBounded.isCompact_closure

/-- The boundary of a smooth bounded domain is compact. -/
theorem compact_frontier {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    IsCompact (frontier Ω) := by
  exact (compact_closure hΩ).of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- Regularity of the defining function excludes additional zero-level components. -/
theorem frontier_eq_zero_level {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    frontier Ω = {x | φ x = 0} := by
  classical
  rw [frontier, hΩ.isOpen.interior_eq]
  ext x
  change (x ∈ closure Ω ∧ x ∉ Ω) ↔ φ x = 0
  constructor
  · rintro ⟨hx, hx'⟩
    exact phi_eq_zero hΩ hx hx'
  · intro hzero
    have hxnot : x ∉ Ω := by
      rw [hΩ.eq_sublevel]
      change ¬ φ x < 0
      rw [hzero]
      exact lt_irrefl 0
    refine ⟨?_, hxnot⟩
    by_contra hx
    have hnear : (closure Ω)ᶜ ∈ 𝓝 x :=
      isClosed_closure.isOpen_compl.mem_nhds hx
    have hmin : IsLocalMin φ x := by
      change ∀ᶠ y in 𝓝 x, φ x ≤ φ y
      filter_upwards [hnear] with y hy
      rw [hzero]
      apply le_of_not_gt
      intro hyneg
      apply hy
      apply subset_closure
      rw [hΩ.eq_sublevel]
      exact hyneg
    have hsq := fderiv_gradient_self φ x
    rw [hmin.fderiv_eq_zero, ContinuousLinearMap.zero_apply] at hsq
    have hpos : 0 < ‖gradient φ x‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (hΩ.gradient_ne_zero x hzero)) 2
    linarith only [hsq, hpos]

/-- The gradient of the global smooth defining function is smooth, by the
Riesz linear isometry applied to the Fréchet derivative. -/
private theorem geo_gradient_smooth {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) : ContDiff ℝ ∞ (gradient φ) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) :=
    (contDiff_infty_iff_fderiv.mp hΩ.smooth).2
  change ContDiff ℝ ∞
    (fun x => (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ φ x))
  exact (InnerProductSpace.toDual ℝ (E n)).symm.contDiff.comp hd

/-- The defining gradient has a positive uniform lower bound on the boundary. -/
theorem boundary_gradient_lower_bound {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ frontier Ω, c ≤ ‖gradient φ x‖ := by
  classical
  have hc : Continuous (gradient φ) := (geo_gradient_smooth hΩ).continuous
  rcases (frontier Ω).eq_empty_or_nonempty with he | he
  · exact ⟨1, one_pos, by simp [he]⟩
  · obtain ⟨z, hz, hmin⟩ :=
      (compact_frontier hΩ).exists_isMinOn he hc.norm.continuousOn
    have hz0 : φ z = 0 := by
      rw [frontier_eq_zero_level hΩ] at hz
      exact hz
    exact ⟨‖gradient φ z‖, norm_pos_iff.mpr (hΩ.gradient_ne_zero z hz0),
      fun _ hx => hmin hx⟩

/-- The normalized defining gradient has unit length on the boundary. -/
theorem outwardNormal_norm {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {x : E n}
    (hx : x ∈ frontier Ω) :
    ‖outwardNormal φ x‖ = 1 := by
  have hx0 : φ x = 0 := by
    rw [frontier_eq_zero_level hΩ] at hx
    exact hx
  have hp : 0 < ‖gradient φ x‖ := norm_pos_iff.mpr (hΩ.gradient_ne_zero x hx0)
  rw [outwardNormal, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    inv_mul_cancel₀ hp.ne']

/-- The outward normal is smooth on the open set where the gradient is nonzero. -/
theorem outwardNormal_smooth {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    ContDiffOn ℝ ∞ (outwardNormal φ) {x | gradient φ x ≠ 0} := by
  intro x hx
  change gradient φ x ≠ 0 at hx
  have hg : ContDiffAt ℝ ∞ (gradient φ) x := (geo_gradient_smooth hΩ).contDiffAt
  have hn : ContDiffAt ℝ ∞ (fun y => ‖gradient φ y‖) x := hg.norm ℝ hx
  have hi : ContDiffAt ℝ ∞ (fun y => ‖gradient φ y‖⁻¹) x :=
    hn.inv (norm_ne_zero_iff.mpr hx)
  exact (hi.smul hg).contDiffWithinAt

/-- Normalization of the defining gradient does not change the Neumann condition. -/
theorem neumann_iff_unit_normal {Ω : Set (E n)} {φ f : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    NeumannBC Ω φ f ↔
      ∀ x ∈ frontier Ω,
        fderivWithin ℝ f (closure Ω) x (outwardNormal φ x) = 0 := by
  unfold NeumannBC
  constructor
  · intro h x hx
    rw [outwardNormal, map_smul, h x hx, smul_zero]
  · intro h x hx
    have hx0 : φ x = 0 := by
      rw [frontier_eq_zero_level hΩ] at hx
      exact hx
    have hg : ‖gradient φ x‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (hΩ.gradient_ne_zero x hx0)
    have he := h x hx
    rw [outwardNormal, map_smul] at he
    change ‖gradient φ x‖⁻¹ *
      fderivWithin ℝ f (closure Ω) x (gradient φ x) = 0 at he
    exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero hg)

/-- Projection onto the normal coordinate hyperplane preserves an open box. -/
theorem normalProjection_mem_box {R : ℝ} (hR : 0 < R)
    (k : Fin n) {z : E n} (hz : z ∈ coordBox n R) :
    normalProjection k z ∈ coordBox n R := by
  classical
  change ∀ j : Fin n, |normalProjection k z j| < R
  intro j
  by_cases hj : j = k
  · subst j
    rw [normalProjection, PiLp.sub_apply, PiLp.smul_apply, coordBasis,
      PiLp.single_apply, if_pos rfl, smul_eq_mul, mul_one, sub_self, abs_zero]
    exact hR
  · rw [normalProjection, PiLp.sub_apply, PiLp.smul_apply, coordBasis,
      PiLp.single_apply, if_neg hj, smul_eq_mul, mul_zero, sub_zero]
    exact hz j

/-- A smaller closed coordinate box lies in a larger open coordinate box. -/
theorem closedCoordBox_subset_coordBox {r R : ℝ}
    (_hr : 0 ≤ r) (hrR : r < R) :
    closedCoordBox n r ⊆ coordBox n R := by
  intro z hz
  change ∀ j : Fin n, |z j| < R
  intro j
  exact (hz j).trans_lt hrR

end

end ShenWork.HigherDim.Existence
