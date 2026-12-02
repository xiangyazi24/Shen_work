import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.ChartCoefficients

/-!
# The approximate Neumann heat operator

P05 defines the cutoff-patched approximate operator.
P06 records its uncancelled derivative estimates.
-/

open MeasureTheory Set Filter Topology Laplacian
open scoped BigOperators ContDiff

namespace ShenWork.HigherDim.Existence

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}

/-- Pull a local coordinate operator back to the ambient spatial variable. -/
def pulledChartApprox (c : NormalChart Ω φ k) {R : ℝ}
    (a : ExtendedPrincipalCoefficients c R) (χ : Scalar n)
    (t : ℝ) (f : Scalar n) (x : E n) : ℝ :=
  chartApprox c a χ t f (c.toChart x)

/-- The approximate heat operator constructed from the square partition. -/
def approxOp (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (t : ℝ) (f : Scalar n) (x : E n) : ℝ :=
  ∑ i : Fin A.count,
    A.cutoff i x * pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f x

/-- Its pointwise time derivative; the derivative theorem proves that this
total Lean definition has its intended value at every positive time. -/
def timeApproxOp (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (t : ℝ) (f : Scalar n) (x : E n) : ℝ :=
  deriv (fun s : ℝ => approxOp A a s f x) t

/-- The open coordinate source box is measurable. -/
private lemma ao_box_measurable (r : ℝ) : MeasurableSet (coordBox n r) := by
  have he : coordBox n r = ⋂ j : Fin n, {z : E n | |z j| < r} := by
    ext z
    simp [coordBox]
  rw [he]
  apply IsOpen.measurableSet
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).abs continuous_const

/-- Each model integration domain is measurable. -/
private lemma ao_model_measurable (k : Fin n) (b : Bool) :
    MeasurableSet (modelDomain k b) := by
  by_cases hb : b = true
  · rw [modelDomain, if_pos hb, coordinateHalfSpace]
    exact (isClosed_le continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) k)).measurableSet
  · simp [modelDomain, hb]

/-- A valid coordinate source in the model domain represents a point of the closed domain. -/
private lemma ao_source_mem_closure (c : NormalChart Ω φ k) {η : E n}
    (hηQ : η ∈ coordBox n c.radius) (hηD : η ∈ modelDomain k c.boundary) :
    c.ofChart η ∈ closure Ω := by
  by_cases hb : c.boundary = true
  · have hη0 : 0 ≤ η k := by
      simpa only [modelDomain, if_pos hb, coordinateHalfSpace, mem_setOf_eq] using hηD
    by_cases hz : η k = 0
    · exact frontier_subset_closure ((c.boundary_frontier hb η hηQ).2 hz)
    · have hηpos : 0 < η k := lt_of_le_of_ne hη0 (fun he => hz he.symm)
      exact subset_closure ((c.boundary_domain hb η hηQ).2 hηpos)
  · have hb' : c.boundary = false := by cases h : c.boundary <;> simp_all
    exact subset_closure (c.interior_domain hb' (c.maps_of hηQ))

/-- P05: each local coordinate integral is absolutely integrable. -/
theorem chartApprox_integrable (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {t : ℝ} (ht : 0 < t)
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) (ξ : E n) :
    IntegrableOn
      (fun η => chartKernel (A.chart i) (a i) t ξ η *
        chartCoordinateInput (A.chart i) (A.cutoff i) f η)
      (modelDomain k (A.chart i).boundary) := by
  classical
  let c := A.chart i
  let χ := A.cutoff i
  let Q := coordBox n c.radius
  let D := modelDomain k c.boundary
  let F (y : E n) := chartPhysicalKernel c (a i) χ t ξ y * f y
  let G (z : E n) := chartKernel c (a i) t ξ z * chartCoordinateInput c χ f z
  have hFint : IntegrableOn F Ω :=
    (chartApprox_eq_physical_integral hn hΩ A a i ht hf ξ).1
  have hFint' : IntegrableOn F (c.target ∩ Ω) :=
    hFint.mono_set inter_subset_right
  have hcov : IntegrableOn (fun z => chartJacobian c z * F (c.ofChart z)) (Q ∩ D) :=
    (chart_integral_change_of_variables hn hΩ c hFint').1
  have hQ : MeasurableSet Q := ao_box_measurable c.radius
  have hD : MeasurableSet D := ao_model_measurable k c.boundary
  have heq : EqOn G (fun z => chartJacobian c z * F (c.ofChart z)) (Q ∩ D) := by
    intro z hz
    have hzQ : z ∈ coordBox n c.radius := hz.1
    have hzt : c.ofChart z ∈ c.target := c.maps_of hzQ
    have hJ : chartJacobian c z ≠ 0 := (chartJacobian_pos c hzQ).ne'
    dsimp only [G, F]
    rw [chartCoordinateInput, if_pos hzQ, chartPhysicalKernel, if_pos hzt, c.left_inv z hzQ]
    field_simp [hJ]
  have hGint : IntegrableOn G (Q ∩ D) := hcov.congr_fun heq.symm (hQ.inter hD)
  have hI : IntegrableOn ((Q ∩ D).indicator G) D :=
    (hGint.integrable_indicator (hQ.inter hD)).integrableOn
  change IntegrableOn G D
  apply hI.congr_fun _ hD
  intro z hzD
  by_cases hzQ : z ∈ Q
  · exact Set.indicator_of_mem (s := Q ∩ D) ⟨hzQ, hzD⟩ G
  · have hz : z ∉ Q ∩ D := fun h => hzQ h.1
    have hzQ' : z ∉ coordBox n c.radius := hzQ
    simp [Set.indicator, hz, G, chartCoordinateInput, hzQ']

/-- P05: the approximate operator depends only on the values on the closed
domain, regardless of exterior representatives. -/
theorem approxOp_congr (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {f g : Scalar n} (hfg : EqOn f g (closure Ω))
    (t : ℝ) :
    approxOp A a t f = approxOp A a t g := by
  classical
  funext x
  unfold approxOp
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun v : ℝ => A.cutoff i x * v)
  unfold pulledChartApprox chartApprox
  apply setIntegral_congr_fun (ao_model_measurable k (A.chart i).boundary)
  intro η hηD
  by_cases hηQ : η ∈ coordBox n (A.chart i).radius
  · have h := hfg (ao_source_mem_closure (A.chart i) hηQ hηD)
    simp only [chartCoordinateInput, if_pos hηQ, h]
  · simp [chartCoordinateInput, hηQ]

/-- P05: additivity, with integrability supplied by continuity on the compact
closed domain. -/
theorem approxOp_add (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) {f g : Scalar n}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω)) :
    approxOp A a t (fun x => f x + g x) =
      fun x => approxOp A a t f x + approxOp A a t g x := by
  classical
  funext x
  unfold approxOp
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let c := A.chart i
  let χ := A.cutoff i
  let D := modelDomain k c.boundary
  let ξ := c.toChart x
  let G (u : Scalar n) (η : E n) :=
    chartKernel c (a i) t ξ η * chartCoordinateInput c χ u η
  have hfint : IntegrableOn (G f) D := chartApprox_integrable hn hΩ A a i ht hf ξ
  have hgint : IntegrableOn (G g) D := chartApprox_integrable hn hΩ A a i ht hg ξ
  have he : G (fun y => f y + g y) = fun η => G f η + G g η := by
    funext η
    by_cases hη : η ∈ coordBox n c.radius
    · simp only [G, chartCoordinateInput, if_pos hη]
      ring
    · simp [G, chartCoordinateInput, hη]
  change χ x * (∫ η in D, G (fun y => f y + g y) η) =
    χ x * (∫ η in D, G f η) + χ x * (∫ η in D, G g η)
  rw [he, integral_add hfint hgint, mul_add]

/-- P05: homogeneity of the approximate operator. -/
theorem approxOp_smul (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) {f : Scalar n}
    (hf : ContinuousOn f (closure Ω)) (r : ℝ) :
    approxOp A a t (fun x => r * f x) =
      fun x => r * approxOp A a t f x := by
  classical
  funext x
  unfold approxOp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let c := A.chart i
  let χ := A.cutoff i
  let D := modelDomain k c.boundary
  let ξ := c.toChart x
  let G (u : Scalar n) (η : E n) :=
    chartKernel c (a i) t ξ η * chartCoordinateInput c χ u η
  have he : G (fun y => r * f y) = fun η => r * G f η := by
    funext η
    by_cases hη : η ∈ coordBox n c.radius
    · simp only [G, chartCoordinateInput, if_pos hη]
      ring
    · simp [G, chartCoordinateInput, hη]
  change χ x * (∫ η in D, G (fun y => r * f y) η) =
    r * (χ x * (∫ η in D, G f η))
  rw [he, integral_const_mul]
  ring

/-- P05: the cutoff construction is smooth in the ambient variables at positive
times, including on both sides of the physical boundary. -/
theorem approxOp_joint_contDiff (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E n => approxOp A a q.1 f q.2)
      (Ioi 0 ×ˢ univ) := by
  sorry

/-- P05: the reflected kernels and normal-flat cutoffs give the exact homogeneous
Neumann condition before the Volterra correction. -/
theorem approxOp_neumann (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) {f : Scalar n}
    (hf : ContinuousOn f (closure Ω)) :
    NeumannBC Ω φ (approxOp A a t f) := by
  sorry

/-- P05: strong initial convergence for each continuous input. This is not
operator-norm convergence to the identity. -/
theorem approxOp_initial_tendsto (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) :
    Tendsto
      (fun t : ℝ => supNorm Ω (fun x => approxOp A a t f x - f x))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  sorry

/-- P06: the uncancelled spatial bounds through order three. The order-zero case
also supplies uniform boundedness of the approximate operator. -/
theorem approxOp_spatial_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
      ∀ p : ℕ, p ≤ 3 →
        supNorm Ω (iteratedFDeriv ℝ p (approxOp A a t f)) ≤
          C * t ^ (-(p : ℝ) / 2) * supNorm Ω f := by
  sorry

/-- P06: the uncancelled time derivative and its first spatial derivative. -/
theorem approxOp_time_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
        supNorm Ω (timeApproxOp A a t f) ≤
            C * t ^ (-(1 : ℝ)) * supNorm Ω f ∧
        supNorm Ω (fderiv ℝ (timeApproxOp A a t f)) ≤
            C * t ^ (-(3 : ℝ) / 2) * supNorm Ω f := by
  sorry

/-- P06: positive-time continuity of the spatial second jet and time derivative
is uniform over inputs in a bounded sup-norm ball. -/
theorem approxOp_jet_time_continuity (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s : ℝ, 0 < s → |s - t| < ρ →
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
        c2Norm Ω (fun x => approxOp A a s f x - approxOp A a t f x) +
          supNorm Ω (fun x => timeApproxOp A a s f x - timeApproxOp A a t f x) ≤
            ε * supNorm Ω f := by
  sorry

end

end ShenWork.HigherDim.Existence
