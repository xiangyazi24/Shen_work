import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.Geometry
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.Deriv.Mul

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

/-- An open coordinate box is a finite intersection of strict coordinate inequalities. -/
private lemma na_coordBox_open (R : ℝ) : IsOpen (coordBox n R) := by
  have he : coordBox n R = ⋂ j : Fin n, {z : E n | |z j| < R} := by
    ext z
    simp only [coordBox, Set.mem_setOf_eq, Set.mem_iInter]
  rw [he]
  apply isOpen_iInter_of_finite
  intro j
  have hc : Continuous (fun z : E n => z j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  exact isOpen_lt hc.abs continuous_const

/-- The Euclidean norm on a closed coordinate box has a simple uniform bound. -/
private lemma na_closed_box_norm_le {R : ℝ} (hR : 0 ≤ R)
    {z : E n} (hz : z ∈ closedCoordBox n R) :
    ‖z‖ ≤ ((n : ℝ) + 1) * R := by
  have hsq (j : Fin n) : (z j) ^ 2 ≤ R ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hR]
    exact hz j
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hN : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    nlinarith only [hn, sq_nonneg (n : ℝ)]
  have hbound : ‖z‖ ^ 2 ≤ (((n : ℝ) + 1) * R) ^ 2 := by
    calc
      _ = ∑ j : Fin n, (z j) ^ 2 := EuclideanSpace.real_norm_sq_eq z
      _ ≤ ∑ _j : Fin n, R ^ 2 := Finset.sum_le_sum (fun j _ => hsq j)
      _ = (n : ℝ) * R ^ 2 := by simp
      _ ≤ ((n : ℝ) + 1) ^ 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_right hN (sq_nonneg R)
      _ = _ := by ring
  have h := abs_le_of_sq_le_sq hbound (mul_nonneg (by positivity) hR)
  simpa only [abs_of_nonneg (norm_nonneg z)] using h

/-- Closed coordinate boxes are compact in finite-dimensional Euclidean space. -/
private lemma na_closed_box_compact {R : ℝ} (hR : 0 ≤ R) :
    IsCompact (closedCoordBox n R) := by
  have he : closedCoordBox n R = ⋂ j : Fin n, {z : E n | |z j| ≤ R} := by
    ext z
    simp only [closedCoordBox, Set.mem_setOf_eq, Set.mem_iInter]
  have hc : IsClosed (closedCoordBox n R) := by
    rw [he]
    apply isClosed_iInter
    intro j
    have h : Continuous (fun z : E n => z j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    exact isClosed_le h.abs continuous_const
  apply (isCompact_closedBall (0 : E n) (((n : ℝ) + 1) * R)).of_isClosed_subset hc
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  exact na_closed_box_norm_le hR hz

/-- An interior point admits an interior translation chart. -/
theorem exists_interior_chart {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (k : Fin n) {x : E n}
    (hx : x ∈ Ω) :
    ∃ c : NormalChart Ω φ k,
      c.boundary = false ∧ c.ofChart 0 = x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ.isOpen x hx
  let R : ℝ := (ε / 2) / ((n : ℝ) + 1)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRval : ((n : ℝ) + 1) * R = ε / 2 := by
    dsimp only [R]
    rw [mul_comm ((n : ℝ) + 1), div_mul_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
  let T : Set (E n) := (fun y : E n => y - x) ⁻¹' coordBox n R
  have hT : IsOpen T :=
    (na_coordBox_open R).preimage (continuous_id.sub continuous_const)
  have hTΩ : T ⊆ Ω := by
    intro y hy
    change y - x ∈ coordBox n R at hy
    have hc : y - x ∈ closedCoordBox n R := fun j => (hy j).le
    have hn := na_closed_box_norm_le hR.le hc
    rw [hRval] at hn
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    exact hn.trans_lt (by linarith only [hε])
  let c : NormalChart Ω φ k :=
    { boundary := false
      radius := R
      radius_pos := hR
      target := T
      target_open := hT
      toChart := fun y => y - x
      ofChart := fun z => x + z
      smooth_to := (contDiff_id.sub contDiff_const).contDiffOn
      smooth_of := (contDiff_const.add contDiff_id).contDiffOn
      maps_to := fun _ hy => hy
      maps_of := by
        intro z hz
        change x + z - x ∈ coordBox n R
        have he : x + z - x = z := by abel
        rw [he]
        exact hz
      left_inv := by
        intro z _
        change x + z - x = z
        abel
      right_inv := by
        intro y _
        change x + (y - x) = y
        abel
      boundary_domain := by simp
      boundary_frontier := by simp
      normal_form := by simp
      interior_domain := fun _ => hTΩ
      interior_translation := fun _ => ⟨x, fun _ _ => rfl⟩ }
  exact ⟨c, rfl, by change x + 0 = x; simp⟩

/-- The principal matrix is symmetric at every coordinate point. -/
theorem chartA_symmetric {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) (z : E n) (i j : Fin n) :
    chartA c z i j = chartA c z j i := by
  unfold chartA
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- Differentiating the coordinate inverse identity gives a left inverse. -/
private lemma na_deriv_inverse {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) {z : E n} (hz : z ∈ coordBox n c.radius) :
    (fderiv ℝ c.toChart (c.ofChart z)).comp (fderiv ℝ c.ofChart z) =
      ContinuousLinearMap.id ℝ (E n) := by
  have hbox := (na_coordBox_open (n := n) c.radius).mem_nhds hz
  have hto : DifferentiableAt ℝ c.toChart (c.ofChart z) :=
    (c.smooth_to.contDiffAt (c.target_open.mem_nhds (c.maps_of hz))).differentiableAt
      (by simp)
  have hof : DifferentiableAt ℝ c.ofChart z :=
    (c.smooth_of.contDiffAt hbox).differentiableAt (by simp)
  have he : (id : E n → E n) =ᶠ[𝓝 z] c.toChart ∘ c.ofChart := by
    filter_upwards [hbox] with y hy
    exact (c.left_inv y hy).symm
  have hd := (hto.hasFDerivAt.comp z hof.hasFDerivAt).congr_of_eventuallyEq he
  have h := hd.fderiv
  rw [fderiv_id] at h
  exact h.symm

/-- In the standard coordinate basis the derivative of the chart is invertible. -/
private lemma na_jacobian_pos {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) {z : E n} (hz : z ∈ coordBox n c.radius) :
    0 < chartJacobian c z := by
  classical
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let L := fderiv ℝ c.toChart (c.ofChart z)
  let M := fderiv ℝ c.ofChart z
  let A := LinearMap.toMatrix b b L.toLinearMap
  let B := LinearMap.toMatrix b b M.toLinearMap
  have hinv : L.comp M = ContinuousLinearMap.id ℝ (E n) := na_deriv_inverse c hz
  have hlin : L.toLinearMap.comp M.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    have h := congrArg (fun P : E n →L[ℝ] E n => P v) hinv
    exact h
  have hmat : A * B = 1 := by
    change LinearMap.toMatrix b b L.toLinearMap *
      LinearMap.toMatrix b b M.toLinearMap = 1
    rw [← LinearMap.toMatrix_comp b b b, hlin, LinearMap.toMatrix_id]
  have hdet : B.det ≠ 0 := by
    intro he
    have hd := congrArg Matrix.det hmat
    rw [Matrix.det_mul, he, mul_zero, Matrix.det_one] at hd
    exact zero_ne_one hd
  have hB : B = (fun i j : Fin n => (M (coordBasis n j)) i) := by
    apply Matrix.ext
    intro i j
    change LinearMap.toMatrix b b M.toLinearMap i j = (M (coordBasis n j)) i
    rw [LinearMap.toMatrix_apply]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, coordBasis]
    rfl
  unfold chartJacobian
  change 0 < |Matrix.det (fun i j : Fin n => (M (coordBasis n j)) i)|
  rw [← hB]
  exact abs_pos.mpr hdet

/-- Chart coefficients and the Jacobian are smooth on the coordinate source. -/
theorem chart_coefficients_smooth {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) :
    ContDiffOn ℝ ∞ (chartA c) (coordBox n c.radius) ∧
      ContDiffOn ℝ ∞ (fun z => chartB c z) (coordBox n c.radius) ∧
      ContDiffOn ℝ ∞ (chartJacobian c) (coordBox n c.radius) := by
  classical
  let S := coordBox n c.radius
  have hS : IsOpen S := na_coordBox_open _
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ c.toChart) c.target :=
    (contDiffOn_infty_iff_fderiv_of_isOpen c.target_open).mp c.smooth_to |>.2
  have hDD : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ c.toChart)) c.target :=
    (contDiffOn_infty_iff_fderiv_of_isOpen c.target_open).mp hD |>.2
  have hDo : ContDiffOn ℝ ∞ (fderiv ℝ c.ofChart) S :=
    (contDiffOn_infty_iff_fderiv_of_isOpen hS).mp c.smooth_of |>.2
  have hDA : ContDiffOn ℝ ∞ (fun z => fderiv ℝ c.toChart (c.ofChart z)) S :=
    hD.comp c.smooth_of c.maps_of
  have hDB : ContDiffOn ℝ ∞
      (fun z => fderiv ℝ (fderiv ℝ c.toChart) (c.ofChart z)) S :=
    hDD.comp c.smooth_of c.maps_of
  have hA (i j : Fin n) : ContDiffOn ℝ ∞
      (fun z => (fderiv ℝ c.toChart (c.ofChart z) (coordBasis n j)) i) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      (hDA.clm_apply contDiffOn_const)
  have hB (i j : Fin n) : ContDiffOn ℝ ∞
      (fun z => (fderiv ℝ (fderiv ℝ c.toChart) (c.ofChart z)
        (coordBasis n j) (coordBasis n j)) i) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      ((hDB.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  have hJ (i j : Fin n) : ContDiffOn ℝ ∞
      (fun z => (fderiv ℝ c.ofChart z (coordBasis n j)) i) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      (hDo.clm_apply contDiffOn_const)
  refine ⟨?_, ?_, ?_⟩
  · change ContDiffOn ℝ ∞
      (fun z i j => ∑ l : Fin n,
        (fderiv ℝ c.toChart (c.ofChart z) (coordBasis n l)) i *
          (fderiv ℝ c.toChart (c.ofChart z) (coordBasis n l)) j) S
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    exact ContDiffOn.sum (fun l _ => (hA i l).mul (hA j l))
  · apply contDiffOn_pi.mpr
    intro j
    unfold chartB
    exact ContDiffOn.sum (fun l _ => hB j l)
  · let J : E n → ℝ := fun z =>
      Matrix.det (fun i j : Fin n => (fderiv ℝ c.ofChart z (coordBasis n j)) i)
    have hJs : ContDiffOn ℝ ∞ J S := by
      dsimp only [J]
      simp_rw [Matrix.det_apply']
      exact ContDiffOn.sum (fun p _ => contDiffOn_const.mul
        (contDiffOn_prod (fun i _ => hJ (p i) i)))
    intro z hz
    have hj := hJs.contDiffAt (hS.mem_nhds hz)
    have hne : J z ≠ 0 := by
      intro he
      have hp := na_jacobian_pos c hz
      change 0 < |J z| at hp
      rw [he, abs_zero] at hp
      exact (lt_irrefl 0) hp
    rcases lt_or_gt_of_ne hne with hn | hp
    · have he : (fun y => |J y|) =ᶠ[𝓝 z] fun y => -J y := by
        have hnear : ∀ᶠ y in 𝓝 z, J y < 0 :=
          hj.continuousAt.tendsto (Iio_mem_nhds hn)
        filter_upwards [hnear] with y hy
        exact abs_of_neg hy
      exact (hj.neg.congr_of_eventuallyEq he).contDiffWithinAt
    · have he : (fun y => |J y|) =ᶠ[𝓝 z] J := by
        have hnear : ∀ᶠ y in 𝓝 z, 0 < J y :=
          hj.continuousAt.tendsto (Ioi_mem_nhds hp)
        filter_upwards [hnear] with y hy
        exact abs_of_pos hy
      exact (hj.congr_of_eventuallyEq he).contDiffWithinAt

/-- The Jacobian determinant does not vanish inside a chart. -/
theorem chartJacobian_pos {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) {z : E n}
    (hz : z ∈ coordBox n c.radius) :
    0 < chartJacobian c z := by
  exact na_jacobian_pos c hz

/-- Apply a continuous linear map to the coordinate expansion of a vector. -/
private lemma na_linear_expand {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : E n →L[ℝ] V) (v : E n) :
    L v = ∑ i : Fin n, v i • L (coordBasis n i) := by
  have he : (∑ i : Fin n, v i • coordBasis n i) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, coordBasis]
      using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  calc
    L v = L (∑ i : Fin n, v i • coordBasis n i) := congrArg L he.symm
    _ = _ := by simp only [map_sum, map_smul]

/-- Expand both arguments of a continuous bilinear form in coordinates. -/
private lemma na_bilinear_expand (B : E n →L[ℝ] (E n →L[ℝ] ℝ)) (u v : E n) :
    B u v = ∑ i : Fin n, ∑ j : Fin n,
      (u i * v j) * B (coordBasis n i) (coordBasis n j) := by
  calc
    _ = (∑ i : Fin n, u i • B (coordBasis n i)) v :=
      congrArg (fun L : E n →L[ℝ] ℝ => L v) (na_linear_expand B u)
    _ = _ := by
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [na_linear_expand (B (coordBasis n i)) v]
      simp only [smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Contract a coefficient array against the Gram matrix of a linear map. -/
private lemma na_gram_contract (L : E n →L[ℝ] E n) (a : Fin n → Fin n → ℝ) :
    (∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      (L (coordBasis n l)) i * (L (coordBasis n l)) j * a i j) =
      ∑ i : Fin n, ∑ j : Fin n,
        (∑ l : Fin n, (L (coordBasis n l)) i * (L (coordBasis n l)) j) * a i j := by
  calc
    _ = ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n,
        (L (coordBasis n l)) i * (L (coordBasis n l)) j * a i j :=
      Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        (L (coordBasis n l)) i * (L (coordBasis n l)) j * a i j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by simp only [Finset.sum_mul]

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
  classical
  let K := closedCoordBox n r
  let U := Metric.sphere (0 : E n) 1
  let Q : E n × E n → ℝ := fun p =>
    ∑ i : Fin n, ∑ j : Fin n, chartA c p.1 i j * p.2 i * p.2 j
  have hsub : K ⊆ coordBox n c.radius :=
    closedCoordBox_subset_coordBox hr.le hrc
  have hQ (z v : E n) :
      Q (z, v) = ∑ l : Fin n,
        (∑ i : Fin n, (fderiv ℝ c.toChart (c.ofChart z) (coordBasis n l)) i * v i) ^ 2 := by
    let L := fderiv ℝ c.toChart (c.ofChart z)
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n,
          (∑ l : Fin n, (L (coordBasis n l)) i * (L (coordBasis n l)) j) *
            (v i * v j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        change chartA c z i j * v i * v j = chartA c z i j * (v i * v j)
        ring
      _ = ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (L (coordBasis n l)) i * (L (coordBasis n l)) j * (v i * v j) :=
        (na_gram_contract L (fun i j => v i * v j)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro l _
        rw [pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        change (L (coordBasis n l)) i * (L (coordBasis n l)) j * (v i * v j) =
          ((L (coordBasis n l)) i * v i) * ((L (coordBasis n l)) j * v j)
        ring
  have hpos (z v : E n) (hz : z ∈ K) (hv : v ≠ 0) : 0 < Q (z, v) := by
    let L := fderiv ℝ c.toChart (c.ofChart z)
    let M := fderiv ℝ c.ofChart z
    let P : E n →L[ℝ] ℝ := ∑ i : Fin n, v i • EuclideanSpace.proj (𝕜 := ℝ) i
    have hP (w : E n) : P w = ∑ i : Fin n, w i * v i := by
      simp only [P, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
      apply Finset.sum_congr rfl
      intro i _
      change v i * w i = w i * v i
      exact mul_comm _ _
    by_contra hn
    have hs : (∑ l : Fin n, (P (L (coordBasis n l))) ^ 2) ≤ 0 := by
      simp only [hP, L]
      rw [← hQ z v]
      exact le_of_not_gt hn
    have hzero (l : Fin n) : P (L (coordBasis n l)) = 0 := by
      have hl : (P (L (coordBasis n l))) ^ 2 ≤
          ∑ j : Fin n, (P (L (coordBasis n j))) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (P (L (coordBasis n j))))
          (Finset.mem_univ l)
      by_contra hne
      exact (not_lt_of_ge (hl.trans hs)) (sq_pos_of_ne_zero hne)
    have hLM : L.comp M = ContinuousLinearMap.id ℝ (E n) :=
      na_deriv_inverse c (hsub hz)
    have hLMv : L (M v) = v :=
      congrArg (fun F : E n →L[ℝ] E n => F v) hLM
    have hzero' : P (L (M v)) = 0 := by
      change (P.comp L) (M v) = 0
      rw [na_linear_expand (P.comp L) (M v)]
      simp only [ContinuousLinearMap.comp_apply, hzero, smul_zero, Finset.sum_const_zero]
    rw [hLMv, hP] at hzero'
    have hnorm : ‖v‖ ^ 2 = 0 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa only [pow_two] using hzero'
    exact (ne_of_gt (pow_pos (norm_pos_iff.mpr hv) 2)) hnorm
  have hcompact : IsCompact (K ×ˢ U) :=
    (na_closed_box_compact hr.le).prod (isCompact_sphere (0 : E n) 1)
  have hne : (K ×ˢ U).Nonempty := by
    refine ⟨(0, coordBasis n k), ?_, ?_⟩
    · change ∀ j : Fin n, |(0 : E n) j| ≤ r
      intro j
      simpa using hr.le
    · change coordBasis n k ∈ Metric.sphere (0 : E n) 1
      simp [Metric.mem_sphere, dist_eq_norm, coordBasis]
  have hA := (chart_coefficients_smooth c).1
  have hAc (i j : Fin n) : ContDiffOn ℝ ∞
      (fun p : E n × E n => chartA c p.1 i j) (K ×ˢ U) :=
    ((contDiffOn_pi.mp ((contDiffOn_pi.mp hA) i)) j).comp
      contDiff_fst.contDiffOn (fun p hp => hsub hp.1)
  have hvc (i : Fin n) : ContDiffOn ℝ ∞
      (fun p : E n × E n => p.2 i) (K ×ˢ U) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).contDiffOn
  have hQc : ContinuousOn Q (K ×ˢ U) := by
    have hc : ContDiffOn ℝ ∞ Q (K ×ˢ U) := by
      unfold Q
      exact ContDiffOn.sum (fun i _ =>
        ContDiffOn.sum (fun j _ => ((hAc i j).mul (hvc i)).mul (hvc j)))
    exact hc.continuousOn
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hne hQc
  obtain ⟨q, hq, hmax⟩ := hcompact.exists_isMaxOn hne hQc
  have hpv : ‖p.2‖ = 1 := by
    simpa only [U, Metric.mem_sphere, dist_eq_norm, sub_zero] using hp.2
  have hpne : p.2 ≠ 0 := by
    intro he
    rw [he, norm_zero] at hpv
    exact zero_ne_one hpv
  have hlam : 0 < Q p := hpos p.1 p.2 hp.1 hpne
  have hscale (z v : E n) (s : ℝ) : Q (z, s • v) = s ^ 2 * Q (z, v) := by
    simp only [Q, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine ⟨Q p, Q q, hlam, hmin hq, ?_⟩
  intro z hz v
  by_cases hv : v = 0
  · subst v
    simp
  · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
        inv_mul_cancel₀ hnorm.ne']
    have huv : ‖v‖ • u = v := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
    have hzu : (z, u) ∈ K ×ˢ U := by
      refine ⟨hz, ?_⟩
      simpa only [U, Metric.mem_sphere, dist_eq_norm, sub_zero] using hu
    have hb : Q (z, v) = ‖v‖ ^ 2 * Q (z, u) := by
      calc
        _ = Q (z, ‖v‖ • u) := by rw [huv]
        _ = _ := hscale z u ‖v‖
    change Q p * ‖v‖ ^ 2 ≤ Q (z, v) ∧ Q (z, v) ≤ Q q * ‖v‖ ^ 2
    rw [hb]
    exact ⟨by
      rw [mul_comm (Q p) (‖v‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left (hmin hzu) (sq_nonneg _), by
      rw [mul_comm (Q q) (‖v‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left (hmax hzu) (sq_nonneg _)⟩

/-- Projection of a point of a boundary chart lies on the physical frontier. -/
private lemma na_projected_frontier {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) (hc : c.boundary = true)
    {y : E n} (hy : y ∈ coordBox n c.radius) :
    c.ofChart (normalProjection k y) ∈ frontier Ω := by
  have hy' := normalProjection_mem_box c.radius_pos k hy
  apply (c.boundary_frontier hc (normalProjection k y) hy').2
  rw [normalProjection, PiLp.sub_apply, PiLp.smul_apply, coordBasis,
    PiLp.single_apply, if_pos rfl, smul_eq_mul, mul_one, sub_self]

/-- The projected chart is differentiable and its normal-coordinate derivative vanishes. -/
private lemma na_projected_derivative {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) {z : E n} (hz : z ∈ coordBox n c.radius) :
    DifferentiableAt ℝ (fun y => c.ofChart (normalProjection k y)) z ∧
      fderiv ℝ (fun y => c.ofChart (normalProjection k y)) z (coordBasis n k) = 0 := by
  let e := coordBasis n k
  let P : E n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  let D : E n →L[ℝ] E n := ContinuousLinearMap.id ℝ (E n) - P.smulRight e
  let q : E n → E n := fun y => c.ofChart (normalProjection k y)
  have hek : e k = 1 := by simp [e, coordBasis]
  have hcoord : HasFDerivAt (fun y : E n => y k) P z := P.hasFDerivAt
  have hpD : HasFDerivAt (normalProjection k) D z :=
    (hasFDerivAt_id z).sub (hcoord.smul_const e)
  have hDe : D e = 0 := by
    change e - e k • e = 0
    rw [hek, one_smul, sub_self]
  have hqD : HasFDerivAt q
      ((fderiv ℝ c.ofChart (normalProjection k z)).comp D) z := by
    have hp := normalProjection_mem_box c.radius_pos k hz
    have hd : DifferentiableAt ℝ c.ofChart (normalProjection k z) :=
      (c.smooth_of.contDiffAt ((na_coordBox_open c.radius).mem_nhds hp)).differentiableAt
        (by simp)
    exact hd.hasFDerivAt.comp z hpD
  refine ⟨hqD.differentiableAt, ?_⟩
  change fderiv ℝ q z e = 0
  rw [hqD.fderiv, ContinuousLinearMap.comp_apply, hDe, map_zero]

/-- The unit normal is differentiable at every zero of the defining function. -/
private lemma na_outwardNormal_diff {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {x : E n} (hx : φ x = 0) :
    DifferentiableAt ℝ (outwardNormal φ) x := by
  have hgc : Continuous (gradient φ) := by
    change Continuous
      (fun y => (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ φ y))
    exact (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp
      ((contDiff_infty_iff_fderiv.mp hΩ.smooth).2.continuous)
  have hO : IsOpen {y : E n | gradient φ y ≠ 0} :=
    (isClosed_eq hgc continuous_const).isOpen_compl
  exact ((outwardNormal_smooth hΩ).contDiffAt
    (hO.mem_nhds (hΩ.gradient_ne_zero x hx))).differentiableAt (by simp)

/-- Derivatives of a parametrized zero level are orthogonal to its normal. -/
private lemma na_zero_level_tangent {φ : Scalar n} {q : E n → E n} {z : E n}
    (hf : DifferentiableAt ℝ φ (q z)) (hq : DifferentiableAt ℝ q z)
    (he : φ ∘ q =ᶠ[𝓝 z] (fun _ => (0 : ℝ))) (v : E n) :
    inner ℝ (outwardNormal φ (q z)) (fderiv ℝ q z v) = 0 := by
  have hzero : HasFDerivAt (φ ∘ q) (0 : E n →L[ℝ] ℝ) z :=
    (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq he
  have hd := hf.hasFDerivAt.comp z hq.hasFDerivAt
  have hh := congrArg (fun F : E n →L[ℝ] ℝ => F v) (hd.unique hzero)
  change fderiv ℝ φ (q z) (fderiv ℝ q z v) = 0 at hh
  change inner ℝ (‖gradient φ (q z)‖⁻¹ • gradient φ (q z)) (fderiv ℝ q z v) = 0
  rw [real_inner_smul_left, inner_gradient_left hf, hh, mul_zero]

/-- A locally unit-length vector field has derivative orthogonal to itself. -/
private lemma na_unit_field_tangent {F : E n → E n} {z : E n}
    (hd : DifferentiableAt ℝ F z)
    (he : (fun y => ‖F y‖ ^ 2) =ᶠ[𝓝 z] (fun _ => (1 : ℝ))) (v : E n) :
    inner ℝ (F z) (fderiv ℝ F z v) = 0 := by
  have hzero : HasFDerivAt (fun y => ‖F y‖ ^ 2) (0 : E n →L[ℝ] ℝ) z :=
    (hasFDerivAt_const (1 : ℝ) z).congr_of_eventuallyEq he
  have hh := congrArg (fun D : E n →L[ℝ] ℝ => D v)
    (hd.hasFDerivAt.norm_sq.unique hzero)
  have hh' : 2 * inner ℝ (F z) (fderiv ℝ F z v) = 0 := by
    simpa only [two_nsmul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, two_mul,
      ContinuousLinearMap.zero_apply] using hh
  linarith only [hh']

/-- Evaluate the derivative of a normal-fiber parametrization on a vector. -/
private lemma na_normal_form_derivative {f q N : E n → E n} {z : E n} (k : Fin n)
    (hq : DifferentiableAt ℝ q z) (hN : DifferentiableAt ℝ N z)
    (he : f =ᶠ[𝓝 z] (fun y => q y - y k • N y)) (v : E n) :
    fderiv ℝ f z v = fderiv ℝ q z v - (z k • fderiv ℝ N z v + v k • N z) := by
  let P : E n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  have hcoord : HasFDerivAt (fun y : E n => y k) P z := P.hasFDerivAt
  have hd : HasFDerivAt f
      (fderiv ℝ q z - (z k • fderiv ℝ N z + P.smulRight (N z))) z :=
    (hq.hasFDerivAt.sub (hcoord.smul hN.hasFDerivAt)).congr_of_eventuallyEq he
  have hh := congrArg (fun D : E n →L[ℝ] E n => D v) hd.fderiv
  simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply] using hh

/-- The physical normal extracts the negative normal-coordinate component of the derivative. -/
private lemma na_chart_normal_differential {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {k : Fin n}
    (c : NormalChart Ω φ k) (hc : c.boundary = true)
    {z : E n} (hz : z ∈ coordBox n c.radius) :
    (∀ v : E n, inner ℝ (outwardNormal φ (c.ofChart (normalProjection k z)))
        (fderiv ℝ c.ofChart z v) = -v k) ∧
      fderiv ℝ c.ofChart z (coordBasis n k) =
        -outwardNormal φ (c.ofChart (normalProjection k z)) := by
  let S := coordBox n c.radius
  let e := coordBasis n k
  let q : E n → E n := fun y => c.ofChart (normalProjection k y)
  let N : E n → E n := fun y => outwardNormal φ (q y)
  let M := fderiv ℝ c.ofChart z
  have hSn : S ∈ 𝓝 z := (na_coordBox_open c.radius).mem_nhds hz
  have hfront (y : E n) (hy : y ∈ S) : q y ∈ frontier Ω :=
    na_projected_frontier c hc hy
  have hphi (y : E n) (hy : y ∈ S) : φ (q y) = 0 := by
    have h := hfront y hy
    rw [frontier_eq_zero_level hΩ] at h
    exact h
  have hek : e k = 1 := by simp [e, coordBasis]
  have hproj : DifferentiableAt ℝ q z ∧ fderiv ℝ q z e = 0 :=
    na_projected_derivative c hz
  obtain ⟨hqd, hqe⟩ := hproj
  have hN0 : DifferentiableAt ℝ (outwardNormal φ) (q z) :=
    na_outwardNormal_diff hΩ (hphi z hz)
  have hND : HasFDerivAt N
      ((fderiv ℝ (outwardNormal φ) (q z)).comp (fderiv ℝ q z)) z :=
    hN0.hasFDerivAt.comp z hqd.hasFDerivAt
  have hNd := hND.differentiableAt
  have hNe : fderiv ℝ N z e = 0 := by
    rw [hND.fderiv, ContinuousLinearMap.comp_apply, hqe, map_zero]
  have hlev : φ ∘ q =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
    filter_upwards [hSn] with y hy
    exact hphi y hy
  have hf : DifferentiableAt ℝ φ (q z) := hΩ.smooth.differentiable (by simp) (q z)
  have hqt (v : E n) : inner ℝ (N z) (fderiv ℝ q z v) = 0 :=
    na_zero_level_tangent hf hqd hlev v
  have hunit : (fun y => ‖N y‖ ^ 2) =ᶠ[𝓝 z] (fun _ => (1 : ℝ)) := by
    filter_upwards [hSn] with y hy
    change ‖outwardNormal φ (q y)‖ ^ 2 = 1
    rw [outwardNormal_norm hΩ (hfront y hy), one_pow]
  have hNt (v : E n) : inner ℝ (N z) (fderiv ℝ N z v) = 0 :=
    na_unit_field_tangent hNd hunit v
  have hNN : inner ℝ (N z) (N z) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    change ‖outwardNormal φ (q z)‖ ^ 2 = 1
    rw [outwardNormal_norm hΩ (hfront z hz), one_pow]
  have hform : c.ofChart =ᶠ[𝓝 z] (fun y => q y - y k • N y) := by
    filter_upwards [hSn] with y hy
    exact c.normal_form hc y hy
  have hM (v : E n) : M v =
      fderiv ℝ q z v - (z k • fderiv ℝ N z v + v k • N z) :=
    na_normal_form_derivative k hqd hNd hform v
  change (∀ v : E n, inner ℝ (N z) (M v) = -v k) ∧ M e = -N z
  refine ⟨?_, ?_⟩
  · intro v
    simp only [hM v, inner_sub_right, inner_add_right, real_inner_smul_right,
      hqt v, hNt v, hNN, mul_zero, mul_one, zero_add, zero_sub]
  · rw [hM e, hqe, hNe, hek, smul_zero, one_smul, zero_add, zero_sub]

/-- Differentiating the physical inverse identity gives a right inverse. -/
private lemma na_deriv_inverse_right {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) {z : E n} (hz : z ∈ coordBox n c.radius) :
    (fderiv ℝ c.ofChart z).comp (fderiv ℝ c.toChart (c.ofChart z)) =
      ContinuousLinearMap.id ℝ (E n) := by
  have hSn := (na_coordBox_open (n := n) c.radius).mem_nhds hz
  have hL : DifferentiableAt ℝ c.toChart (c.ofChart z) :=
    (c.smooth_to.contDiffAt (c.target_open.mem_nhds (c.maps_of hz))).differentiableAt
      (by simp)
  have hdo : HasFDerivAt c.ofChart (fderiv ℝ c.ofChart z) (c.toChart (c.ofChart z)) := by
    rw [c.left_inv z hz]
    exact ((c.smooth_of.contDiffAt hSn).differentiableAt (by simp)).hasFDerivAt
  have he : (id : E n → E n) =ᶠ[𝓝 (c.ofChart z)] c.ofChart ∘ c.toChart := by
    filter_upwards [c.target_open.mem_nhds (c.maps_of hz)] with y hy
    exact (c.right_inv y hy).symm
  have hd := (hdo.comp (c.ofChart z) hL.hasFDerivAt).congr_of_eventuallyEq he
  exact hd.unique (hasFDerivAt_id (c.ofChart z))

/-- An inverse pair of derivatives transfers the physical normal to the coordinate row. -/
private lemma na_inverse_normal_row {k : Fin n} (L M : E n →L[ℝ] E n) (ν : E n)
    (hML : M.comp L = ContinuousLinearMap.id ℝ (E n))
    (hLM : L.comp M = ContinuousLinearMap.id ℝ (E n))
    (hMnormal : ∀ v : E n, inner ℝ ν (M v) = -v k)
    (hMe : M (coordBasis n k) = -ν) :
    (∀ v : E n, (L v) k = -inner ℝ ν v) ∧ L ν = -coordBasis n k := by
  refine ⟨?_, ?_⟩
  · intro v
    have hMLv : M (L v) = v :=
      congrArg (fun F : E n →L[ℝ] E n => F v) hML
    have hh := hMnormal (L v)
    rw [hMLv] at hh
    calc
      (L v) k = -(-(L v) k) := (neg_neg _).symm
      _ = -inner ℝ ν v := congrArg Neg.neg hh.symm
  · have hh : L (M (coordBasis n k)) = coordBasis n k :=
      congrArg (fun F : E n →L[ℝ] E n => F (coordBasis n k)) hLM
    rw [hMe, map_neg] at hh
    calc
      L ν = -(-L ν) := (neg_neg _).symm
      _ = -coordBasis n k := congrArg Neg.neg hh

/-- The normal row of the Gram matrix is the corresponding coordinate basis row. -/
private lemma na_normal_gram {k : Fin n} (L : E n →L[ℝ] E n) (ν : E n)
    (hrow : ∀ v : E n, (L v) k = -inner ℝ ν v)
    (hLN : L ν = -coordBasis n k) (j : Fin n) :
    (∑ l : Fin n, (L (coordBasis n l)) k * (L (coordBasis n l)) j) =
      (coordBasis n k) j := by
  have hb (l : Fin n) : inner ℝ ν (coordBasis n l) = ν l := by
    simpa only [EuclideanSpace.basisFun_apply, coordBasis] using
      EuclideanSpace.inner_basisFun_real (Fin n) ν l
  let Q : E n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
  have hsum : (L ν) j = ∑ l : Fin n, ν l * (L (coordBasis n l)) j := by
    simpa only [ContinuousLinearMap.comp_apply, smul_eq_mul] using
      na_linear_expand (Q.comp L) ν
  calc
    _ = ∑ l : Fin n, (-(ν l)) * (L (coordBasis n l)) j := by
      apply Finset.sum_congr rfl
      intro l _
      rw [hrow, hb]
    _ = -(∑ l : Fin n, ν l * (L (coordBasis n l)) j) := by
      simp only [neg_mul, Finset.sum_neg_distrib]
    _ = -(L ν) j := by rw [← hsum]
    _ = (coordBasis n k) j := by rw [hLN, PiLp.neg_apply, neg_neg]

/-- Normal coordinates have unit normal diffusion and no mixed normal terms. -/
theorem normal_chart_principal_block {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {k : Fin n}
    (c : NormalChart Ω φ k) (hc : c.boundary = true)
    {z : E n} (hz : z ∈ coordBox n c.radius) :
    chartA c z k k = 1 ∧
      ∀ j : Fin n, j ≠ k → chartA c z k j = 0 := by
  classical
  let ν := outwardNormal φ (c.ofChart (normalProjection k z))
  let M := fderiv ℝ c.ofChart z
  let L := fderiv ℝ c.toChart (c.ofChart z)
  have hgeom : (∀ v : E n, inner ℝ ν (M v) = -v k) ∧
      M (coordBasis n k) = -ν :=
    na_chart_normal_differential hΩ c hc hz
  have hML : M.comp L = ContinuousLinearMap.id ℝ (E n) :=
    na_deriv_inverse_right c hz
  have hLM : L.comp M = ContinuousLinearMap.id ℝ (E n) :=
    na_deriv_inverse c hz
  obtain ⟨hrow, hLN⟩ := na_inverse_normal_row L M ν hML hLM hgeom.1 hgeom.2
  have hA (j : Fin n) : chartA c z k j = (coordBasis n k) j :=
    na_normal_gram L ν hrow hLN j
  have hek : (coordBasis n k) k = 1 := by simp [coordBasis]
  refine ⟨(hA k).trans hek, ?_⟩
  intro j hj
  rw [hA j]
  simp [coordBasis, hj]

/-- The coordinate coefficients of an interior translation chart are constant. -/
theorem interior_chart_coefficients {Ω : Set (E n)} {φ : Scalar n}
    {k : Fin n} (c : NormalChart Ω φ k) (hc : c.boundary = false)
    {z : E n} (hz : z ∈ coordBox n c.radius) :
    chartA c z = 1 ∧ (∀ j : Fin n, chartB c z j = 0) ∧
      chartJacobian c z = 1 := by
  classical
  obtain ⟨x, hx⟩ := c.interior_translation hc
  have hto (y : E n) (hy : y ∈ c.target) : c.toChart y = y - x := by
    have h := c.right_inv y hy
    rw [hx _ (c.maps_to hy)] at h
    calc
      _ = (x + c.toChart y) - x := by abel
      _ = _ := by rw [h]
  have hDto (y : E n) (hy : y ∈ c.target) :
      fderiv ℝ c.toChart y = ContinuousLinearMap.id ℝ (E n) := by
    have hd : HasFDerivAt (fun u : E n => u - x)
        (ContinuousLinearMap.id ℝ (E n)) y := (hasFDerivAt_id y).sub_const x
    have he : c.toChart =ᶠ[𝓝 y] fun u => u - x := by
      filter_upwards [c.target_open.mem_nhds hy] with u hu
      exact hto u hu
    exact (hd.congr_of_eventuallyEq he).fderiv
  have hDof : fderiv ℝ c.ofChart z = ContinuousLinearMap.id ℝ (E n) := by
    have hd : HasFDerivAt (fun u : E n => x + u)
        (ContinuousLinearMap.id ℝ (E n)) z := (hasFDerivAt_id z).const_add x
    have he : c.ofChart =ᶠ[𝓝 z] fun u => x + u := by
      filter_upwards [(na_coordBox_open (n := n) c.radius).mem_nhds hz] with u hu
      exact hx u hu
    exact (hd.congr_of_eventuallyEq he).fderiv
  have hDDto : fderiv ℝ (fderiv ℝ c.toChart) (c.ofChart z) = 0 := by
    have he : fderiv ℝ c.toChart =ᶠ[𝓝 (c.ofChart z)]
        fun _ => ContinuousLinearMap.id ℝ (E n) := by
      filter_upwards [c.target_open.mem_nhds (c.maps_of hz)] with u hu
      exact hDto u hu
    rw [he.fderiv_eq]
    simp
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    unfold chartA
    rw [hDto _ (c.maps_of hz)]
    simp only [ContinuousLinearMap.id_apply, coordBasis, EuclideanSpace.single_apply]
    rw [Finset.sum_eq_single i]
    · simp [Matrix.one_apply, eq_comm]
    · intro l _ hli
      simp [Ne.symm hli]
    · simp
  · intro j
    simp [chartB, hDDto]
  · unfold chartJacobian
    rw [hDof]
    have he : (fun i j : Fin n => (ContinuousLinearMap.id ℝ (E n)
        (coordBasis n j)) i) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      apply Matrix.ext
      intro i j
      simp [coordBasis, EuclideanSpace.single_apply, Matrix.one_apply]
    rw [he, Matrix.det_one, abs_one]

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
  classical
  let S := coordBox n c.radius
  let g : Scalar n := fun y => f (c.ofChart y)
  let x := c.ofChart z
  let L := fderiv ℝ c.toChart x
  let B := fderiv ℝ (fderiv ℝ c.toChart) x
  let P := fderiv ℝ g z
  let H := fderiv ℝ (fderiv ℝ g) z
  have hS : IsOpen S := na_coordBox_open _
  have hx : x ∈ c.target := c.maps_of hz
  have hchart : c.toChart x = z := c.left_inv z hz
  have hof2 : ContDiffOn ℝ 2 c.ofChart S := contDiffOn_infty.mp c.smooth_of 2
  have hg : ContDiffOn ℝ 2 g S := hf.comp hof2 c.maps_of
  have hDg : ContDiffOn ℝ 1 (fderiv ℝ g) S :=
    hg.fderiv_of_isOpen hS (by norm_num)
  have hDt : ContDiffOn ℝ ∞ (fderiv ℝ c.toChart) c.target :=
    c.smooth_to.fderiv_of_isOpen c.target_open (by simp)
  have hto (y : E n) (hy : y ∈ c.target) : DifferentiableAt ℝ c.toChart y :=
    (c.smooth_to.contDiffAt (c.target_open.mem_nhds hy)).differentiableAt (by simp)
  have hgd (y : E n) (hy : y ∈ S) : DifferentiableAt ℝ g y :=
    (hg.contDiffAt (hS.mem_nhds hy)).differentiableAt (by norm_num)
  have he : fderiv ℝ f =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ g (c.toChart y)).comp (fderiv ℝ c.toChart y)) := by
    filter_upwards [c.target_open.mem_nhds hx] with y hy
    have he' : f =ᶠ[𝓝 y] g ∘ c.toChart := by
      filter_upwards [c.target_open.mem_nhds hy] with w hw
      change f w = f (c.ofChart (c.toChart w))
      rw [c.right_inv w hw]
    rw [he'.fderiv_eq, fderiv_comp y (hgd _ (c.maps_to hy)) (hto y hy)]
  have hD1 : HasFDerivAt (fun y => fderiv ℝ g (c.toChart y)) (H.comp L) x := by
    have hd : DifferentiableAt ℝ (fderiv ℝ g) (c.toChart x) := by
      rw [hchart]
      exact (hDg.contDiffAt (hS.mem_nhds hz)).differentiableAt_one
    have hh := hd.hasFDerivAt.comp x (hto x hx).hasFDerivAt
    rw [hchart] at hh
    exact hh
  have hD2 : HasFDerivAt (fderiv ℝ c.toChart) B x :=
    ((hDt.contDiffAt (c.target_open.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt
  have hd := ((hD1.clm_comp hD2).congr_of_eventuallyEq he).fderiv
  have hhess (v : E n) :
      fderiv ℝ (fderiv ℝ f) x v v = H (L v) (L v) + P (B v v) := by
    have h := congrArg (fun D : E n →L[ℝ] (E n →L[ℝ] ℝ) => D v v) hd
    rw [hchart] at h
    change fderiv ℝ (fderiv ℝ f) x v v = P (B v v) + H (L v) (L v) at h
    exact h.trans (add_comm _ _)
  have hlap : Δ f x = ∑ l : Fin n,
      fderiv ℝ (fderiv ℝ f) x (coordBasis n l) (coordBasis n l) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin n) ℝ)]
    simp [coordBasis, iteratedFDeriv_two_apply]
  have hsecond : (∑ l : Fin n, H (L (coordBasis n l)) (L (coordBasis n l))) =
      ∑ i : Fin n, ∑ j : Fin n, chartA c z i j * H (coordBasis n i) (coordBasis n j) := by
    calc
      _ = ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (L (coordBasis n l)) i * (L (coordBasis n l)) j *
            H (coordBasis n i) (coordBasis n j) := by
        apply Finset.sum_congr rfl
        intro l _
        exact na_bilinear_expand H _ _
      _ = _ := na_gram_contract L (fun i j => H (coordBasis n i) (coordBasis n j))
  have hfirst : (∑ l : Fin n, P (B (coordBasis n l) (coordBasis n l))) =
      ∑ j : Fin n, chartB c z j * P (coordBasis n j) := by
    calc
      _ = ∑ l : Fin n, ∑ j : Fin n,
          (B (coordBasis n l) (coordBasis n l)) j * P (coordBasis n j) := by
        apply Finset.sum_congr rfl
        intro l _
        simpa only [smul_eq_mul] using na_linear_expand P
          (B (coordBasis n l) (coordBasis n l))
      _ = ∑ j : Fin n, ∑ l : Fin n,
          (B (coordBasis n l) (coordBasis n l)) j * P (coordBasis n j) :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        change _ = (∑ l : Fin n, (B (coordBasis n l) (coordBasis n l)) j) *
          P (coordBasis n j)
        rw [Finset.sum_mul]
  change Δ f x = (∑ i : Fin n, ∑ j : Fin n,
    chartA c z i j * H (coordBasis n i) (coordBasis n j)) +
    ∑ j : Fin n, chartB c z j * P (coordBasis n j)
  rw [hlap]
  simp_rw [hhess, Finset.sum_add_distrib]
  rw [hsecond, hfirst]

/-- On the boundary, the outward normal derivative is minus the normal coordinate derivative. -/
theorem chart_normal_derivative_formula {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {k : Fin n}
    (c : NormalChart Ω φ k) (hc : c.boundary = true)
    {f : Scalar n} (hf : ContDiffOn ℝ 1 f c.target)
    {z : E n} (hz : z ∈ coordBox n c.radius) (hzk : z k = 0) :
    fderiv ℝ f (c.ofChart z) (outwardNormal φ (c.ofChart z)) =
      -fderiv ℝ (fun y => f (c.ofChart y)) z (coordBasis n k) := by
  let e := coordBasis n k
  let p : ℝ → E n := fun s => z + s • e
  have hp : HasDerivAt p e 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add z
  have hp0 : p 0 = z := by simp [p]
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), p s ∈ coordBox n c.radius := by
    have hmem := (na_coordBox_open (n := n) c.radius).mem_nhds hz
    rw [← hp0] at hmem
    exact hp.continuousAt.tendsto hmem
  have hpcoord (s : ℝ) : p s k = s := by
    dsimp only [p, e]
    rw [PiLp.add_apply, PiLp.smul_apply, coordBasis, PiLp.single_apply, if_pos rfl,
      smul_eq_mul, mul_one, hzk, zero_add]
  have hproj (s : ℝ) : normalProjection k (p s) = z := by
    rw [normalProjection, hpcoord]
    dsimp only [p, e]
    abel
  let N := outwardNormal φ (c.ofChart z)
  have hevent : (c.ofChart ∘ p) =ᶠ[𝓝 (0 : ℝ)] fun s => c.ofChart z - s • N := by
    filter_upwards [hnear] with s hs
    change c.ofChart (p s) = c.ofChart z - s • N
    rw [c.normal_form hc _ hs, hproj, hpcoord]
  have hof : DifferentiableAt ℝ c.ofChart z := by
    have hbox := (na_coordBox_open (n := n) c.radius).mem_nhds hz
    exact (c.smooth_of.contDiffAt hbox).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ => c.ofChart z - s • N) (-N) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const N).const_sub (c.ofChart z)
  have hd := hof.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp0.symm
  have hnormal : fderiv ℝ c.ofChart z e = -N :=
    hd.unique (hline.congr_of_eventuallyEq hevent)
  have hf' : DifferentiableAt ℝ f (c.ofChart z) :=
    (hf.contDiffAt (c.target_open.mem_nhds (c.maps_of hz))).differentiableAt_one
  rw [fderiv_comp' z hf' hof, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (c.ofChart z) N =
    -fderiv ℝ f (c.ofChart z) (fderiv ℝ c.ofChart z e)
  rw [hnormal, map_neg, neg_neg]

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
  exact ⟨⟨0, hn⟩, exists_normal_atlas_at_index hΩ ⟨0, hn⟩⟩

/-- The chart targets of a normal atlas cover the closure of the domain. -/
theorem normal_atlas_covers {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (A : NormalAtlas Ω φ k) :
    ∀ x ∈ closure Ω, ∃ i : Fin A.count, x ∈ (A.chart i).target := by
  classical
  intro x hx
  by_contra h
  push_neg at h
  have hz (i : Fin A.count) : A.cutoff i x = 0 := by
    by_contra hi
    have hm : x ∈ Function.support (A.cutoff i) := hi
    have hs : x ∈ tsupport (A.cutoff i) := subset_closure hm
    exact h i (A.cutoff_support i hs)
  have hp := A.square_partition x hx
  simp [hz] at hp

/-- All finite-order derivatives of a smooth function are continuous on its open set. -/
private lemma na_iterated_cont {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Set (E n)} {f : E n → Y} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (r : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ r f) s := by
  intro x hx
  have hr : (r : ℕ∞ω) < ∞ := ENat.natCast_lt_of_coe_top_le_withTop le_rfl r
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ r f) x :=
    (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt_iteratedFDeriv hr
  exact hd.continuousAt.continuousWithinAt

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
  classical
  have hb (i : Fin A.count) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ z ∈ closedCoordBox n (A.workRadius i),
        ‖iteratedFDeriv ℝ r (A.chart i).ofChart z‖ +
          ‖iteratedFDeriv ℝ r (A.chart i).toChart ((A.chart i).ofChart z)‖ +
          ‖iteratedFDeriv ℝ r (chartA (A.chart i)) z‖ +
          ‖iteratedFDeriv ℝ r (fun y => chartB (A.chart i) y) z‖ +
          ‖iteratedFDeriv ℝ r (chartJacobian (A.chart i)) z‖ ≤ C := by
    let c := A.chart i
    let K := closedCoordBox n (A.workRadius i)
    let S := coordBox n c.radius
    have hK : IsCompact K := na_closed_box_compact (A.workRadius_pos i).le
    have hsub : K ⊆ S :=
      closedCoordBox_subset_coordBox (A.workRadius_pos i).le (A.workRadius_lt i)
    have hS : IsOpen S := na_coordBox_open _
    obtain ⟨hA, hB, hJ⟩ := chart_coefficients_smooth c
    have h1 := (na_iterated_cont hS c.smooth_of r).norm
    have h2 := ((na_iterated_cont c.target_open c.smooth_to r).comp
      c.smooth_of.continuousOn c.maps_of).norm
    have h3 := (na_iterated_cont hS hA r).norm
    have h4 := (na_iterated_cont hS hB r).norm
    have h5 := (na_iterated_cont hS hJ r).norm
    let g : E n → ℝ := fun z =>
      ‖iteratedFDeriv ℝ r c.ofChart z‖ +
        ‖iteratedFDeriv ℝ r c.toChart (c.ofChart z)‖ +
        ‖iteratedFDeriv ℝ r (chartA c) z‖ +
        ‖iteratedFDeriv ℝ r (fun y => chartB c y) z‖ +
        ‖iteratedFDeriv ℝ r (chartJacobian c) z‖
    have hg : ContinuousOn g K :=
      ((((h1.add h2).add h3).add h4).add h5).mono hsub
    obtain ⟨C, hC⟩ := hK.bddAbove_image hg
    refine ⟨max 0 C, le_max_left _ _, ?_⟩
    intro z hz
    exact (hC (Set.mem_image_of_mem g hz)).trans (le_max_right _ _)
  choose B hB0 hB using hb
  let C := 1 + ∑ i : Fin A.count, B i
  have hsum0 : 0 ≤ ∑ i : Fin A.count, B i :=
    Finset.sum_nonneg (fun i _ => hB0 i)
  refine ⟨C, by dsimp only [C]; linarith only [hsum0], ?_⟩
  intro i z hz
  have hsum : B i ≤ ∑ j : Fin A.count, B j :=
    Finset.single_le_sum (fun j _ => hB0 j) (Finset.mem_univ i)
  have hbound := hB i z hz
  have hC : B i ≤ C := by dsimp only [C]; linarith only [hsum]
  have htot := hbound.trans hC
  have h1 := norm_nonneg (iteratedFDeriv ℝ r (A.chart i).ofChart z)
  have h2 := norm_nonneg
    (iteratedFDeriv ℝ r (A.chart i).toChart ((A.chart i).ofChart z))
  have h3 := norm_nonneg (iteratedFDeriv ℝ r (chartA (A.chart i)) z)
  have h4 := norm_nonneg (iteratedFDeriv ℝ r (fun y => chartB (A.chart i) y) z)
  have h5 := norm_nonneg (iteratedFDeriv ℝ r (chartJacobian (A.chart i)) z)
  exact ⟨by linarith only [htot, h2, h3, h4, h5],
    by linarith only [htot, h1, h3, h4, h5],
    by linarith only [htot, h1, h2, h4, h5],
    by linarith only [htot, h1, h2, h3, h5],
    by linarith only [htot, h1, h2, h3, h4]⟩

end

end ShenWork.HigherDim.Existence
