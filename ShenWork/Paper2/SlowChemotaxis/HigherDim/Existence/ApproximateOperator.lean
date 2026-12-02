import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.ChartCoefficients
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The approximate Neumann heat operator

P05 defines the cutoff-patched approximate operator.
P06 records its uncancelled derivative estimates.
-/

open MeasureTheory Set Filter Topology Laplacian
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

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

/-- Closed working boxes are compact in the Euclidean coordinate space. -/
private lemma ao_closed_box_compact (r : ℝ) : IsCompact (closedCoordBox n r) := by
  let e : E n ≃ₜ (Fin n → ℝ) := PiLp.homeomorph 2 (fun _ : Fin n => ℝ)
  let K : Set (Fin n → ℝ) := {w | ∀ j, w j ∈ Icc (-r) r}
  have hK : IsCompact K := isCompact_pi_infinite (fun _ : Fin n => isCompact_Icc)
  have he : closedCoordBox n r = e.symm '' K := by
    ext z
    constructor
    · intro hz
      refine ⟨e z, ?_, e.symm_apply_apply z⟩
      intro j
      exact abs_le.mp (hz j)
    · rintro ⟨w, hw, rfl⟩
      intro j
      exact abs_le.mpr (hw j)
  rw [he]
  exact hK.image e.symm.continuous

/-- The model domain is closed, including for a boundary chart. -/
private lemma ao_model_closed (k : Fin n) (b : Bool) :
    IsClosed (modelDomain k b) := by
  by_cases hb : b = true
  · rw [modelDomain, if_pos hb, coordinateHalfSpace]
    exact isClosed_le continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) k)
  · simp [modelDomain, hb]

/-- The actual source of the cutoff integral is a compact working region. -/
private def ao_workSet (A : NormalAtlas Ω φ k) (i : Fin A.count) : Set (E n) :=
  closedCoordBox n (A.workRadius i) ∩ modelDomain k (A.chart i).boundary

/-- Compactness of the working region. -/
private lemma ao_workSet_compact (A : NormalAtlas Ω φ k) (i : Fin A.count) :
    IsCompact (ao_workSet A i) :=
  (ao_closed_box_compact _).inter_right (ao_model_closed k (A.chart i).boundary)

/-- The working region lies strictly inside the coordinate source. -/
private lemma ao_workSet_box (A : NormalAtlas Ω φ k) (i : Fin A.count) :
    ao_workSet A i ⊆ coordBox n (A.chart i).radius := by
  intro y hy
  exact closedCoordBox_subset_coordBox (A.workRadius_pos i).le
    (A.workRadius_lt i) hy.1

/-- The zero extension is continuous on the compact working region. -/
private lemma ao_workInput_cont (A : NormalAtlas Ω φ k) (i : Fin A.count)
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) :
    ContinuousOn (chartCoordinateInput (A.chart i) (A.cutoff i) f)
      (ao_workSet A i) := by
  let c := A.chart i
  have ho : ContinuousOn c.ofChart (ao_workSet A i) :=
    c.smooth_of.continuousOn.mono (ao_workSet_box A i)
  have hm : MapsTo c.ofChart (ao_workSet A i) (closure Ω) :=
    fun y hy => ao_source_mem_closure c (ao_workSet_box A i hy) hy.2
  have hc : ContinuousOn (fun y => A.cutoff i (c.ofChart y) * f (c.ofChart y))
      (ao_workSet A i) :=
    ((A.cutoff_smooth i).continuous.comp_continuousOn ho).mul (hf.comp ho hm)
  refine hc.congr ?_
  intro y hy
  change chartCoordinateInput c (A.cutoff i) f y = _
  rw [chartCoordinateInput, if_pos (ao_workSet_box A i hy)]

/-- The coordinate input vanishes off the working region in the model domain. -/
private lemma ao_workInput_zero (A : NormalAtlas Ω φ k) (i : Fin A.count)
    (f : Scalar n) {y : E n}
    (hy : y ∈ modelDomain k (A.chart i).boundary)
    (hK : y ∉ ao_workSet A i) :
    chartCoordinateInput (A.chart i) (A.cutoff i) f y = 0 := by
  classical
  let c := A.chart i
  by_cases hQ : y ∈ coordBox n c.radius
  · have hχ : A.cutoff i (c.ofChart y) = 0 := by
      by_contra hne
      have hs : c.ofChart y ∈ tsupport (A.cutoff i) := subset_closure hne
      obtain ⟨z, hz, he⟩ := A.cutoff_working i hs
      have hzQ : z ∈ coordBox n c.radius := by
        intro j
        exact (hz j).trans (A.workRadius_lt i)
      have hzy : z = y := by
        calc
          z = c.toChart (c.ofChart z) := (c.left_inv z hzQ).symm
          _ = c.toChart (c.ofChart y) := congrArg c.toChart he
          _ = y := c.left_inv y hQ
      subst z
      exact hK ⟨fun j => (hz j).le, hy⟩
    change chartCoordinateInput c (A.cutoff i) f y = 0
    rw [chartCoordinateInput, if_pos hQ, hχ, zero_mul]
  · change chartCoordinateInput c (A.cutoff i) f y = 0
    simp [chartCoordinateInput, hQ]

/-- Restricting the coordinate integral to the working region changes no values. -/
private lemma ao_chart_restrict (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) (t : ℝ) (f : Scalar n) (ξ : E n) :
    chartApprox (A.chart i) (a i) (A.cutoff i) t f ξ =
      ∫ y in ao_workSet A i, chartCoordinateInput (A.chart i) (A.cutoff i) f y •
        chartKernel (A.chart i) (a i) t ξ y := by
  classical
  unfold chartApprox
  calc
    _ = ∫ y in ao_workSet A i,
        chartKernel (A.chart i) (a i) t ξ y *
          chartCoordinateInput (A.chart i) (A.cutoff i) f y := by
      apply setIntegral_eq_of_subset_of_forall_diff_eq_zero
        (ao_model_measurable k (A.chart i).boundary) inter_subset_right
      intro y hy
      rw [ao_workInput_zero A i f hy.1 hy.2, mul_zero]
    _ = _ := by simp only [smul_eq_mul, mul_comm]

/-- The derivative of a joint kernel in its first variable. -/
private def ao_partial {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (F : X × E n → V)
    (p : X × E n) : X →L[ℝ] V :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ X (E n))

/-- The first-variable derivative of a smooth joint kernel remains smooth. -/
private lemma ao_partial_smooth {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set X} (hU : IsOpen U)
    {F : X × E n → V} (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (ao_partial F) (U ×ˢ univ) := by
  have hOpen : IsOpen (U ×ˢ (univ : Set (E n))) := hU.prod isOpen_univ
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ F) (U ×ˢ univ) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hOpen).mp hF).2
  let L : ((X × E n) →L[ℝ] V) →L[ℝ] (X →L[ℝ] V) :=
    (ContinuousLinearMap.compL ℝ X (X × E n) V).flip
      (ContinuousLinearMap.inl ℝ X (E n))
  exact L.contDiff.comp_contDiffOn hd

set_option maxHeartbeats 1000000 in
/-- Compact source and local compact parameter sets justify differentiation
under the weighted integral, without differentiating the source weight. -/
private lemma ao_compact_integral_deriv {X V : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set X} (hU : IsOpen U) {K : Set (E n)} (hK : IsCompact K)
    {w : E n → ℝ} (hw : ContinuousOn w K) {F : X × E n → V}
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ)) {x : X} (hx : x ∈ U) :
    IntegrableOn (fun y => w y • ao_partial F (x, y)) K ∧
      HasFDerivAt (fun v => ∫ y in K, w y • F (v, y))
        (∫ y in K, w y • ao_partial F (x, y)) x := by
  let G := ao_partial F
  have hG : ContDiffOn ℝ ∞ G (U ×ˢ univ) := ao_partial_smooth hU hF
  have hOpen : IsOpen (U ×ˢ (univ : Set (E n))) := hU.prod isOpen_univ
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hFc (v : X) (hv : v ∈ U) :
      ContinuousOn (fun y => w y • F (v, y)) K := by
    have hc : Continuous (fun y : E n => (v, y)) :=
      continuous_const.prodMk continuous_id
    exact hw.smul (hF.continuousOn.comp hc.continuousOn
      (fun _ _ => ⟨hv, mem_univ _⟩))
  have hGc (v : X) (hv : v ∈ U) :
      ContinuousOn (fun y => w y • G (v, y)) K := by
    have hc : Continuous (fun y : E n => (v, y)) :=
      continuous_const.prodMk continuous_id
    exact hw.smul (hG.continuousOn.comp hc.continuousOn
      (fun _ _ => ⟨hv, mem_univ _⟩))
  have hi : IntegrableOn (fun y => w y • G (x, y)) K :=
    (hGc x hx).integrableOn_compact hK
  refine ⟨hi, ?_⟩
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let S := Metric.closedBall x (δ / 2)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hSn : S ∈ 𝓝 x := Metric.closedBall_mem_nhds _ (by linarith)
  have hSU : S ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hδU
  let N : X × E n → ℝ := fun p => ‖w p.2 • G p‖
  have hc : ContinuousOn N (S ×ˢ K) := by
    have hw' : ContinuousOn (fun p : X × E n => w p.2) (S ×ˢ K) :=
      hw.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    have hg' : ContinuousOn G (S ×ˢ K) :=
      hG.continuousOn.mono (fun _ hp => ⟨hSU hp.1, mem_univ _⟩)
    exact (hw'.smul hg').norm
  obtain ⟨M, hM⟩ := (hS.prod hK).bddAbove_image hc
  have hMi : Integrable (fun _ : E n => M) (volume.restrict K) :=
    (continuousOn_const : ContinuousOn (fun _ : E n => M) K).integrableOn_compact hK
  have hBound : ∀ᵐ y ∂(volume.restrict K),
      ∀ v ∈ S, ‖w y • G (v, y)‖ ≤ M := by
    refine ae_restrict_of_forall_mem hKm ?_
    intro y hy v hv
    have hp : (v, y) ∈ S ×ˢ K := ⟨hv, hy⟩
    have hmem : N (v, y) ∈ N '' (S ×ˢ K) := ⟨(v, y), hp, rfl⟩
    change N (v, y) ≤ M
    exact hM hmem
  have hMeas : ∀ᶠ v in 𝓝 x,
      AEStronglyMeasurable (fun y => w y • F (v, y)) (volume.restrict K) := by
    filter_upwards [hU.mem_nhds hx] with v hv
    exact (hFc v hv).aestronglyMeasurable hKm
  have hFi : IntegrableOn (fun y => w y • F (x, y)) K :=
    (hFc x hx).integrableOn_compact hK
  have hDiff : ∀ᵐ y ∂(volume.restrict K), ∀ v ∈ S,
      HasFDerivAt (fun z : X => w y • F (z, y)) (w y • G (v, y)) v := by
    refine ae_restrict_of_forall_mem hKm ?_
    intro y _ v hv
    have hp : (v, y) ∈ U ×ˢ (univ : Set (E n)) := ⟨hSU hv, mem_univ _⟩
    have hd : DifferentiableAt ℝ F (v, y) :=
      ((contDiffOn_infty.mp hF 1).contDiffAt (hOpen.mem_nhds hp)).differentiableAt_one
    have hs := hd.hasFDerivAt.comp v (hasFDerivAt_prodMk_left (𝕜 := ℝ) v y)
    exact hs.const_smul (w y)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (μ := volume.restrict K) (s := S) (x₀ := x)
    (F := fun v y => w y • F (v, y))
    (F' := fun v y => w y • G (v, y))
    (bound := fun _ => M) hSn hMeas hFi hi.aestronglyMeasurable hBound hMi hDiff

/-- Repeated differentiation of a compact weighted kernel integral gives
arbitrary finite smoothness. The induction is uniform in its target space. -/
private lemma ao_compact_integral_smooth {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {U : Set X} (hU : IsOpen U) {K : Set (E n)} (hK : IsCompact K)
    {w : E n → ℝ} (hw : ContinuousOn w K) :
    ∀ (m : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V],
      ∀ F : X × E n → V, ContDiffOn ℝ ∞ F (U ×ˢ univ) →
        ContDiffOn ℝ m (fun x => ∫ y in K, w y • F (x, y)) U := by
  intro m
  induction m with
  | zero =>
    intro V _ _ F hF
    apply contDiffOn_zero.mpr
    intro x hx
    exact (ao_compact_integral_deriv hU hK hw hF hx).2.continuousAt.continuousWithinAt
  | succ m ih =>
    intro V _ _ F hF
    let H : X → V := fun x => ∫ y in K, w y • F (x, y)
    let J : X → X →L[ℝ] V := fun x => ∫ y in K, w y • ao_partial F (x, y)
    have hd (x : X) (hx : x ∈ U) : HasFDerivAt H (J x) x :=
      (ao_compact_integral_deriv hU hK hw hF hx).2
    have hj : ContDiffOn ℝ m J U :=
      ih (X →L[ℝ] V) (ao_partial F) (ao_partial_smooth hU hF)
    have hf' : ContDiffOn ℝ m (fderiv ℝ H) U :=
      hj.congr (fun x hx => (hd x hx).fderiv)
    have hs : ContDiffOn ℝ ((m : ℕ∞ω) + 1) H U := by
      apply (contDiffOn_succ_iff_fderiv_of_isOpen hU).2
      refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, ?_, hf'⟩
      intro he
      have hne : (m : ℕ∞ω) ≠ ω := by simp
      exact (hne he).elim
    simpa only [Nat.cast_succ] using hs

/-- Source-frozen model kernels are smooth jointly in time, evaluation,
and source on the positive-time locus. -/
private lemma ao_kernel_smooth (c : NormalChart Ω φ k) {R : ℝ}
    (a : ExtendedPrincipalCoefficients c R) :
    ContDiffOn ℝ ∞
      (fun p : (ℝ × E n) × E n => chartKernel c a p.1.1 p.1.2 p.2)
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ) := by
  let U : Set ((ℝ × E n) × E n) :=
    (Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ
  have hcomp (v : E n → E n) (hv : ContDiff ℝ ∞ v) :
      ContDiffOn ℝ ∞ (fun p : (ℝ × E n) × E n =>
        matrixGaussian (a.matrix p.2) p.1.1 (p.1.2 - v p.2)) U := by
    let F : (ℝ × E n) × E n → KernelMatrix n × (ℝ × E n) :=
      fun p => (a.matrix p.2, (p.1.1, p.1.2 - v p.2))
    have hM : ContDiff ℝ ∞ (fun p : (ℝ × E n) × E n => a.matrix p.2) :=
      a.smooth.comp contDiff_snd
    have hT : ContDiff ℝ ∞ (fun p : (ℝ × E n) × E n => p.1.1) :=
      contDiff_fst.comp contDiff_fst
    have hZ : ContDiff ℝ ∞ (fun p : (ℝ × E n) × E n => p.1.2 - v p.2) :=
      (contDiff_snd.comp contDiff_fst).sub (hv.comp contDiff_snd)
    have hF : ContDiff ℝ ∞ F := hM.prodMk (hT.prodMk hZ)
    have hmap : MapsTo F U {q | 0 < Matrix.det q.1 ∧ 0 < q.2.1} := by
      intro p hp
      exact ⟨matrixElliptic_det_pos a.lower_pos a.lower_le_upper (a.elliptic p.2), hp.1.1⟩
    exact matrixGaussian_joint_contDiff.comp hF.contDiffOn hmap
  by_cases hc : c.boundary = true
  · let P : E n →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) k
    have hcoord : ContDiff ℝ ∞ (fun z : E n => z k) := by
      change ContDiff ℝ ∞ (⇑P)
      exact P.contDiff
    have hscalar : ContDiff ℝ ∞ (fun z : E n => 2 * z k) :=
      contDiff_const.mul hcoord
    have href : ContDiff ℝ ∞ (coordinateReflection k : E n → E n) := by
      unfold coordinateReflection
      exact contDiff_id.sub (hscalar.smul contDiff_const)
    simpa only [chartKernel, modelGaussian, if_pos hc, reflectedGaussian, id_eq] using
      (hcomp id contDiff_id).add (hcomp _ href)
  · simpa only [chartKernel, modelGaussian, if_neg hc, id_eq] using hcomp id contDiff_id

/-- The local approximate integral is jointly smooth for positive time. -/
private lemma ao_chart_smooth (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {f : Scalar n} (hf : ContinuousOn f (closure Ω)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E n => chartApprox (A.chart i) (a i) (A.cutoff i) q.1 f q.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  let U : Set (ℝ × E n) := Ioi 0 ×ˢ univ
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hi := contDiffOn_infty.mpr
    (fun m => ao_compact_integral_smooth hU (ao_workSet_compact A i)
      (ao_workInput_cont A i hf) m ℝ
      (fun p : (ℝ × E n) × E n => chartKernel (A.chart i) (a i) p.1.1 p.1.2 p.2)
      (ao_kernel_smooth (A.chart i) (a i)))
  refine hi.congr ?_
  intro q _
  exact ao_chart_restrict A a i q.1 f q.2

/-- A positive-time spatial slice of the local coordinate operator is smooth. -/
private lemma ao_chart_slice (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {f : Scalar n} (hf : ContinuousOn f (closure Ω))
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (chartApprox (A.chart i) (a i) (A.cutoff i) t f) := by
  have hm : ContDiff ℝ ∞ (fun y : E n => (t, y)) := by fun_prop
  exact (ao_chart_smooth A a i hf).comp_contDiff hm
    (fun _ => ⟨ht, mem_univ _⟩)

/-- The local coordinate integral has zero normal derivative on a boundary chart. -/
private lemma ao_chart_neumann (hn : 0 < n) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) (hb : (A.chart i).boundary = true)
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) {t : ℝ} (ht : 0 < t)
    {ξ : E n} (hξ : ξ k = 0) :
    fderiv ℝ (chartApprox (A.chart i) (a i) (A.cutoff i) t f) ξ
      (coordBasis n k) = 0 := by
  let c := A.chart i
  let K := ao_workSet A i
  let w := chartCoordinateInput c (A.cutoff i) f
  let F : E n × E n → ℝ := fun p => chartKernel c (a i) t p.1 p.2
  have hmap : ContDiff ℝ ∞ (fun p : E n × E n => ((t, p.1), p.2)) := by fun_prop
  have hF : ContDiffOn ℝ ∞ F ((univ : Set (E n)) ×ˢ univ) := by
    apply (ao_kernel_smooth c (a i)).comp hmap.contDiffOn
    intro p _
    exact ⟨⟨ht, mem_univ _⟩, mem_univ _⟩
  obtain ⟨hi, hd⟩ := ao_compact_integral_deriv isOpen_univ
    (ao_workSet_compact A i) (ao_workInput_cont A i hf) hF (mem_univ ξ)
  have he : chartApprox c (a i) (A.cutoff i) t f =
      fun z => ∫ y in K, w y • F (z, y) :=
    funext (ao_chart_restrict A a i t f)
  have hfd : fderiv ℝ (chartApprox c (a i) (A.cutoff i) t f) ξ =
      ∫ y in K, w y • ao_partial F (ξ, y) := by
    rw [he]
    exact hd.fderiv
  rw [hfd, ContinuousLinearMap.integral_apply hi]
  have hzero (y : E n) : ao_partial F (ξ, y) (coordBasis n k) = 0 := by
    have hp : (ξ, y) ∈ (univ : Set (E n)) ×ˢ univ := ⟨mem_univ _, mem_univ _⟩
    have hO : IsOpen ((univ : Set (E n)) ×ˢ (univ : Set (E n))) :=
      isOpen_univ.prod isOpen_univ
    have hD : DifferentiableAt ℝ F (ξ, y) :=
      ((contDiffOn_infty.mp hF 1).contDiffAt (hO.mem_nhds hp)).differentiableAt_one
    have h := hD.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_left (𝕜 := ℝ) ξ y)
    have hfd : fderiv ℝ (fun z => chartKernel c (a i) t z y) ξ =
        ao_partial F (ξ, y) := h.fderiv
    rw [← hfd]
    change fderiv ℝ (fun z => modelGaussian k (A.chart i).boundary ((a i).matrix y) t z y) ξ
      (coordBasis n k) = 0
    simp only [modelGaussian, if_pos hb]
    exact reflectedGaussian_neumann hn k (a i).lower_pos (a i).lower_le_upper
      ((a i).elliptic y) ((a i).normal_block hb y) ht hξ y
  have hEq : (fun y => (w y • ao_partial F (ξ, y)) (coordBasis n k)) =
      fun _ => (0 : ℝ) := by
    funext y
    rw [ContinuousLinearMap.smul_apply, hzero, smul_zero]
  rw [hEq, integral_zero]

/-- Pulling back a positive-time local integral is smooth on the chart target. -/
private lemma ao_pulled_smooth (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {f : Scalar n} (hf : ContinuousOn f (closure Ω))
    {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ∞ (pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f)
      (A.chart i).target :=
  (ao_chart_slice A a i hf ht).comp_contDiffOn (A.chart i).smooth_to

/-- Outside the topological support a cutoff is identically zero locally. -/
private lemma ao_cutoff_zero_near {χ : Scalar n} {x : E n}
    (hx : x ∉ tsupport χ) : χ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
  have hclosed : IsClosed (tsupport χ) := isClosed_closure
  filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with y hy
  by_contra hne
  exact hy (subset_closure hne)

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
  classical
  let U : Set (ℝ × E n) := Ioi 0 ×ˢ univ
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  unfold approxOp
  apply ContDiffOn.sum
  intro i _
  let c := A.chart i
  let χ := A.cutoff i
  let J : ℝ × E n → ℝ := fun q => chartApprox c (a i) χ q.1 f (c.toChart q.2)
  intro q hq
  by_cases hx : q.2 ∈ c.target
  · have hto : ContDiffAt ℝ ∞ c.toChart q.2 :=
      c.smooth_to.contDiffAt (c.target_open.mem_nhds hx)
    have hmap : ContDiffAt ℝ ∞ (fun p : ℝ × E n => (p.1, c.toChart p.2)) q :=
      contDiff_fst.contDiffAt.prodMk (hto.comp q contDiff_snd.contDiffAt)
    have hmem : (q.1, c.toChart q.2) ∈ U := ⟨hq.1, mem_univ _⟩
    let L : ℝ × E n → ℝ := fun p => chartApprox c (a i) χ p.1 f p.2
    have houter : ContDiffAt ℝ ∞ L (q.1, c.toChart q.2) :=
      (ao_chart_smooth A a i hf).contDiffAt (hU.mem_nhds hmem)
    have hj : ContDiffAt ℝ ∞ J q := by
      change ContDiffAt ℝ ∞ (L ∘ (fun p : ℝ × E n => (p.1, c.toChart p.2))) q
      exact ContDiffAt.comp (g := L) (f := fun p : ℝ × E n => (p.1, c.toChart p.2))
        q houter hmap
    have hc : ContDiffAt ℝ ∞ (fun p : ℝ × E n => χ p.2) q :=
      ((A.cutoff_smooth i).comp contDiff_snd).contDiffAt
    exact (hc.mul hj).contDiffWithinAt
  · have hs : q.2 ∉ tsupport χ := fun h => hx (A.cutoff_support i h)
    have he : (fun p : ℝ × E n => χ p.2 * J p) =ᶠ[𝓝 q]
        (fun _ => (0 : ℝ)) := by
      have hnear := (ao_cutoff_zero_near hs).comp_tendsto
        (continuous_snd.tendsto q)
      filter_upwards [hnear] with p hp
      change χ p.2 = 0 at hp
      change χ p.2 * J p = 0
      rw [hp, zero_mul]
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

/-- P05: the reflected kernels and normal-flat cutoffs give the exact homogeneous
Neumann condition before the Volterra correction. -/
theorem approxOp_neumann (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) {f : Scalar n}
    (hf : ContinuousOn f (closure Ω)) :
    NeumannBC Ω φ (approxOp A a t f) := by
  classical
  intro x hx
  have hxcl : x ∈ closure Ω := frontier_subset_closure hx
  have hu := uniqueDiffOn_closure hΩ x hxcl
  let v := gradient φ x
  let F (i : Fin A.count) : Scalar n := fun y =>
    A.cutoff i y * pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f y
  have hterm (i : Fin A.count) :
      DifferentiableAt ℝ (F i) x ∧ fderiv ℝ (F i) x v = 0 := by
    let c := A.chart i
    let χ := A.cutoff i
    let g := pulledChartApprox c (a i) χ t f
    by_cases hs : x ∈ tsupport χ
    · have hxt : x ∈ c.target := A.cutoff_support i hs
      have hb : c.boundary = true := by
        by_cases hb : c.boundary = true
        · exact hb
        · have hb' : c.boundary = false := by cases h : c.boundary <;> simp_all
          have hxΩ := A.interior_support i hb' hs
          have hnot : x ∉ interior Ω := hx.2
          exact (hnot (by rwa [hΩ.isOpen.interior_eq])).elim
      let z := c.toChart x
      have hz : z ∈ coordBox n c.radius := c.maps_to hxt
      have hzx : c.ofChart z = x := c.right_inv x hxt
      have hzk : z k = 0 := (c.boundary_frontier hb z hz).mp (by rw [hzx]; exact hx)
      have hg := ao_pulled_smooth A a i hf ht
      have hgd : DifferentiableAt ℝ g x :=
        ((contDiffOn_infty.mp hg 1).contDiffAt
          (c.target_open.mem_nhds hxt)).differentiableAt_one
      have hχd : DifferentiableAt ℝ χ x := (A.cutoff_smooth i).differentiable (by simp) x
      have hχ0 : fderiv ℝ χ x v = 0 := by
        have h := A.cutoff_neumann i x hx
        rw [fderivWithin_eq_fderiv hu hχd] at h
        exact h
      have hQ : IsOpen (coordBox n c.radius) := by
        have he : coordBox n c.radius = ⋂ j : Fin n, {y : E n | |y j| < c.radius} := by
          ext y
          simp [coordBox]
        rw [he]
        exact isOpen_iInter_of_finite fun j =>
          isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).abs continuous_const
      have he : (fun y => g (c.ofChart y)) =ᶠ[𝓝 z]
          chartApprox c (a i) χ t f := by
        filter_upwards [hQ.mem_nhds hz] with y hy
        change chartApprox c (a i) χ t f (c.toChart (c.ofChart y)) =
          chartApprox c (a i) χ t f y
        rw [c.left_inv y hy]
      have hnormal := normal_derivative_chart_pullback hΩ c hb
        (contDiffOn_infty.mp hg 1) hz hzk
      rw [hzx, he.fderiv_eq, ao_chart_neumann hn A a i hb hf ht hzk, neg_zero] at hnormal
      have hg0 : fderiv ℝ g x v = 0 := by
        by_cases hv : v = 0
        · rw [hv, map_zero]
        · have hscale : ‖v‖ • outwardNormal φ x = v := by
            change ‖v‖ • (‖v‖⁻¹ • v) = v
            rw [smul_smul, mul_inv_cancel₀ ((norm_pos_iff.mpr hv).ne'), one_smul]
          rw [← hscale, map_smul, hnormal, smul_zero]
      have hd := hχd.hasFDerivAt.mul hgd.hasFDerivAt
      refine ⟨hd.differentiableAt, ?_⟩
      change fderiv ℝ (fun y => χ y * g y) x v = 0
      have hfd : fderiv ℝ (fun y => χ y * g y) x =
          χ x • fderiv ℝ g x + g x • fderiv ℝ χ x := hd.fderiv
      rw [hfd]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        hg0, hχ0, smul_zero, add_zero]
    · have he : F i =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [ao_cutoff_zero_near hs] with y hy
        change χ y * g y = 0
        change χ y = 0 at hy
        rw [hy, zero_mul]
      have hd : HasFDerivAt (F i) (0 : E n →L[ℝ] ℝ) x :=
        (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq he
      exact ⟨hd.differentiableAt, by rw [hd.fderiv]; rfl⟩
  have hd : HasFDerivAt (approxOp A a t f)
      (∑ i : Fin A.count, fderiv ℝ (F i) x) x :=
    HasFDerivAt.fun_sum fun i _ => (hterm i).1.hasFDerivAt
  rw [fderivWithin_eq_fderiv hu hd.differentiableAt, hd.fderiv]
  change (∑ i : Fin A.count, fderiv ℝ (F i) x) v = 0
  simp only [ContinuousLinearMap.sum_apply]
  exact Finset.sum_eq_zero (fun i _ => (hterm i).2)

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

/-- The cutoff in the output variable removes the chart-edge singularity. -/
private def ao_patched_kernel (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) (p : (ℝ × E n) × E n) : ℝ :=
  A.cutoff i p.1.2 * chartKernel (A.chart i) (a i) p.1.1
    ((A.chart i).toChart p.1.2) p.2

/-- The patched kernel is smooth jointly in positive time and both spatial variables. -/
private lemma ao_patched_kernel_smooth (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) :
    ContDiffOn ℝ ∞ (ao_patched_kernel A a i)
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ) := by
  let c := A.chart i
  let χ := A.cutoff i
  let P := (Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ (univ : Set (E n))
  have hP : IsOpen P := (isOpen_Ioi.prod isOpen_univ).prod isOpen_univ
  let G : (ℝ × E n) × E n → (ℝ × E n) × E n :=
    fun p => ((p.1.1, c.toChart p.1.2), p.2)
  let X : (ℝ × E n) × E n → E n := fun p => p.1.2
  have hX : ContDiff ℝ ∞ X := contDiff_snd.comp contDiff_fst
  intro p hp
  by_cases hx : X p ∈ c.target
  · have hto := c.smooth_to.contDiffAt (c.target_open.mem_nhds hx)
    have hG : ContDiffAt ℝ ∞ G p := by
      exact ((contDiff_fst.comp contDiff_fst).contDiffAt.prodMk
        (hto.comp p hX.contDiffAt)).prodMk contDiff_snd.contDiffAt
    have hGp : G p ∈ P := ⟨⟨hp.1.1, mem_univ _⟩, mem_univ _⟩
    have houter := (ao_kernel_smooth c (a i)).contDiffAt (hP.mem_nhds hGp)
    have hkernel : ContDiffAt ℝ ∞
        (fun q => chartKernel c (a i) q.1.1 (c.toChart q.1.2) q.2) p :=
      houter.comp p hG
    have hχ : ContDiffAt ℝ ∞ (fun q => χ (X q)) p :=
      ((A.cutoff_smooth i).comp hX).contDiffAt
    exact (hχ.mul hkernel).contDiffWithinAt
  · have hs : X p ∉ tsupport χ := fun h => hx (A.cutoff_support i h)
    have he : ao_patched_kernel A a i =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
      have hnear := (ao_cutoff_zero_near hs).comp_tendsto (hX.continuous.tendsto p)
      filter_upwards [hnear] with q hq
      change χ (X q) = 0 at hq
      change χ (X q) * chartKernel c (a i) q.1.1 (c.toChart (X q)) q.2 = 0
      rw [hq, zero_mul]
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

/-- A compact weighted integral with time and evaluation point as parameters. -/
private def ao_jetIntegral {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Set (E n)) (w : E n → ℝ) (F : (ℝ × E n) × E n → V)
    (t : ℝ) (x : E n) : V :=
  ∫ y in K, w y • F ((t, x), y)

/-- Restrict the parameter derivative to its spatial input. -/
private def ao_spacePartial {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : (ℝ × E n) × E n → V) (p : (ℝ × E n) × E n) : E n →L[ℝ] V :=
  (ao_partial F p).comp (ContinuousLinearMap.inr ℝ ℝ (E n))

/-- Evaluate the parameter derivative in the unit time direction. -/
private def ao_timePartial (F : (ℝ × E n) × E n → ℝ)
    (p : (ℝ × E n) × E n) : ℝ :=
  ao_partial F p (ContinuousLinearMap.inl ℝ ℝ (E n) 1)

/-- Spatial partial derivatives of the joint kernel remain jointly smooth. -/
private lemma ao_spacePartial_smooth {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : (ℝ × E n) × E n → V}
    (hF : ContDiffOn ℝ ∞ F
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ)) :
    ContDiffOn ℝ ∞ (ao_spacePartial F)
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ) := by
  let L : ((ℝ × E n) →L[ℝ] V) →L[ℝ] (E n →L[ℝ] V) :=
    (ContinuousLinearMap.compL ℝ (E n) (ℝ × E n) V).flip
      (ContinuousLinearMap.inr ℝ ℝ (E n))
  exact L.contDiff.comp_contDiffOn
    (ao_partial_smooth (isOpen_Ioi.prod isOpen_univ) hF)

/-- The time partial derivative is jointly smooth. -/
private lemma ao_timePartial_smooth {F : (ℝ × E n) × E n → ℝ}
    (hF : ContDiffOn ℝ ∞ F
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ)) :
    ContDiffOn ℝ ∞ (ao_timePartial F)
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ) := by
  let L : ((ℝ × E n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (ContinuousLinearMap.inl ℝ ℝ (E n) 1)
  exact L.contDiff.comp_contDiffOn
    (ao_partial_smooth (isOpen_Ioi.prod isOpen_univ) hF)

/-- A spatial derivative of a compact weighted kernel integral is the integral
of the spatial partial derivative of the kernel. -/
private lemma ao_jetIntegral_space_deriv {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {K : Set (E n)} (hK : IsCompact K) {w : E n → ℝ} (hw : ContinuousOn w K)
    {F : (ℝ × E n) × E n → V}
    (hF : ContDiffOn ℝ ∞ F
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : E n) :
    HasFDerivAt (ao_jetIntegral K w F t)
      (ao_jetIntegral K w (ao_spacePartial F) t x) x := by
  obtain ⟨hi, hd⟩ := ao_compact_integral_deriv (isOpen_Ioi.prod isOpen_univ)
    hK hw hF (x := (t, x)) ⟨ht, mem_univ _⟩
  let L : ((ℝ × E n) →L[ℝ] V) →L[ℝ] (E n →L[ℝ] V) :=
    (ContinuousLinearMap.compL ℝ (E n) (ℝ × E n) V).flip
      (ContinuousLinearMap.inr ℝ ℝ (E n))
  have he : L (∫ y in K, w y • ao_partial F ((t, x), y)) =
      ao_jetIntegral K w (ao_spacePartial F) t x := by
    calc
      _ = ∫ y in K, L (w y • ao_partial F ((t, x), y)) :=
        (L.integral_comp_comm hi).symm
      _ = _ := by
        unfold ao_jetIntegral
        apply setIntegral_congr_fun hK.isClosed.measurableSet
        intro y _
        change L (w y • ao_partial F ((t, x), y)) =
          w y • L (ao_partial F ((t, x), y))
        exact map_smul L (w y) (ao_partial F ((t, x), y))
  have hs := hd.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  change HasFDerivAt (ao_jetIntegral K w F t)
    (L (∫ y in K, w y • ao_partial F ((t, x), y))) x at hs
  rw [he] at hs
  exact hs

/-- A time derivative of a compact weighted kernel integral is the integral
of the time partial derivative of the kernel. -/
private lemma ao_jetIntegral_time_deriv
    {K : Set (E n)} (hK : IsCompact K) {w : E n → ℝ} (hw : ContinuousOn w K)
    {F : (ℝ × E n) × E n → ℝ}
    (hF : ContDiffOn ℝ ∞ F
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : E n) :
    HasDerivAt (fun s => ao_jetIntegral K w F s x)
      (ao_jetIntegral K w (ao_timePartial F) t x) t := by
  obtain ⟨hi, hd⟩ := ao_compact_integral_deriv (isOpen_Ioi.prod isOpen_univ)
    hK hw hF (x := (t, x)) ⟨ht, mem_univ _⟩
  let L : ((ℝ × E n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (ContinuousLinearMap.inl ℝ ℝ (E n) 1)
  have he : L (∫ y in K, w y • ao_partial F ((t, x), y)) =
      ao_jetIntegral K w (ao_timePartial F) t x := by
    calc
      _ = ∫ y in K, L (w y • ao_partial F ((t, x), y)) :=
        (L.integral_comp_comm hi).symm
      _ = _ := by
        unfold ao_jetIntegral
        apply setIntegral_congr_fun hK.isClosed.measurableSet
        intro y _
        change L (w y • ao_partial F ((t, x), y)) =
          w y • L (ao_partial F ((t, x), y))
        exact map_smul L (w y) (ao_partial F ((t, x), y))
  have hs := (hd.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)).hasDerivAt
  change HasDerivAt (fun s => ao_jetIntegral K w F s x)
    (L (∫ y in K, w y • ao_partial F ((t, x), y))) t at hs
  rw [he] at hs
  exact hs

/-- A uniform bound on the kernel difference over a compact source yields
a time-continuity modulus independent of the weight. -/
private lemma ao_jetIntegral_uniform {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {K S : Set (E n)} (hK : IsCompact K) (hS : IsCompact S)
    {F : (ℝ × E n) × E n → V}
    (hF : ContinuousOn F
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ))
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ S, ∀ (w : E n → ℝ) (D : ℝ),
      ContinuousOn w K → 0 ≤ D → (∀ y ∈ K, ‖w y‖ ≤ D) →
      ‖ao_jetIntegral K w F s x - ao_jetIntegral K w F t x‖ ≤ η * D := by
  let T := Icc (t / 2) (t + t / 2)
  let P := (T ×ˢ S) ×ˢ K
  have hP : IsCompact P := (isCompact_Icc.prod hS).prod hK
  have hT : T ⊆ Ioi (0 : ℝ) := by
    intro u hu
    exact (by linarith only [ht] : 0 < t / 2).trans_le hu.1
  have hFc : ContinuousOn F P :=
    hF.mono (fun _ hp => ⟨⟨hT hp.1.1, mem_univ _⟩, mem_univ _⟩)
  let M : ℝ := ∫ y in K, (1 : ℝ)
  have hM : 0 ≤ M := integral_nonneg (fun _ => zero_le_one)
  let κ := η / (M + 1)
  have hκ : 0 < κ := div_pos hη (by linarith only [hM])
  have hκM : κ * M ≤ η := by
    have he : κ * (M + 1) = η := by
      dsimp only [κ]
      exact div_mul_cancel₀ _ (by linarith only [hM] : M + 1 ≠ 0)
    nlinarith only [he, hκ]
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hP.uniformContinuousOn_of_continuous hFc) κ hκ
  have htT : t ∈ T := ⟨by linarith only [ht], by linarith only [ht]⟩
  have hTn : T ∈ 𝓝 t := Icc_mem_nhds (by linarith only [ht]) (by linarith only [ht])
  filter_upwards [hTn, Metric.ball_mem_nhds t hδ] with s hs hdist
  intro x hx w D hw hD hwD
  have hpoint (y : E n) (hy : y ∈ K) :
      ‖F ((s, x), y) - F ((t, x), y)‖ ≤ κ := by
    have h := hmod ((s, x), y) ⟨⟨hs, hx⟩, hy⟩
      ((t, x), y) ⟨⟨htT, hx⟩, hy⟩
    have hdist' : dist ((s, x), y) ((t, x), y) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using
        (Metric.mem_ball.mp hdist)
    have hlt : ‖F ((s, x), y) - F ((t, x), y)‖ < κ := by
      simpa only [dist_eq_norm] using h hdist'
    exact hlt.le
  have hc (u : ℝ) (hu : u ∈ T) :
      ContinuousOn (fun y => w y • F ((u, x), y)) K := by
    have hm : Continuous (fun y : E n => ((u, x), y)) :=
      continuous_const.prodMk continuous_id
    exact hw.smul (hFc.comp hm.continuousOn (fun y hy => ⟨⟨hu, hx⟩, hy⟩))
  have his : IntegrableOn (fun y => w y • F ((s, x), y)) K volume :=
    (hc s hs).integrableOn_compact hK
  have hit : IntegrableOn (fun y => w y • F ((t, x), y)) K volume :=
    (hc t htT).integrableOn_compact hK
  have hci : IntegrableOn (fun _ : E n => D * κ) K volume :=
    continuousOn_const.integrableOn_compact hK
  unfold ao_jetIntegral
  rw [← integral_sub his hit]
  calc
    _ ≤ ∫ _y in K, D * κ := by
      apply norm_integral_le_of_norm_le hci
      refine ae_restrict_of_forall_mem hK.isClosed.measurableSet ?_
      intro y hy
      change ‖w y • F ((s, x), y) - w y • F ((t, x), y)‖ ≤ D * κ
      rw [← smul_sub, norm_smul]
      exact mul_le_mul (hwD y hy) (hpoint y hy) (norm_nonneg _) hD
    _ = (D * κ) * M := by
      dsimp only [M]
      rw [← integral_const_mul]
      simp
    _ = D * (κ * M) := mul_assoc _ _ _
    _ ≤ D * η := mul_le_mul_of_nonneg_left hκM hD
    _ = η * D := mul_comm _ _

/-- The uniform spatial norm of the input bounds every cutoff weight. -/
private lemma ao_input_weight_bound (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k) (i : Fin A.count) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
        0 ≤ supNorm Ω f ∧ ∀ y ∈ ao_workSet A i,
          ‖chartCoordinateInput (A.chart i) (A.cutoff i) f y‖ ≤ B * supNorm Ω f := by
  obtain ⟨C, hC⟩ := (compact_closure hΩ).bddAbove_image
    (A.cutoff_smooth i).continuous.norm.continuousOn
  let B := max 0 C
  have hB : 0 ≤ B := le_max_left _ _
  refine ⟨B, hB, ?_⟩
  intro f hf
  obtain ⟨N, hN⟩ := bounded_of_continuousOn hΩ hf
  have hb : ValuesBounded Ω f := by
    refine ⟨max 0 N, ?_⟩
    intro v hv
    change v ∈ insert 0 {r | ∃ x ∈ closure Ω, r = ‖f x‖} at hv
    rcases Set.mem_insert_iff.mp hv with hv | hv
    · rw [hv]
      exact le_max_left _ _
    · obtain ⟨x, hx, rfl⟩ := hv
      exact (by simpa only [Real.norm_eq_abs] using hN x hx : ‖f x‖ ≤ N).trans
        (le_max_right _ _)
  have h0 : 0 ≤ supNorm Ω f := le_csSup hb (Set.mem_insert 0 _)
  refine ⟨h0, ?_⟩
  intro y hy
  have hyQ := ao_workSet_box A i hy
  have hx := ao_source_mem_closure (A.chart i) hyQ hy.2
  have hχ : ‖A.cutoff i ((A.chart i).ofChart y)‖ ≤ B :=
    (hC (Set.mem_image_of_mem _ hx)).trans (le_max_right _ _)
  have hval : ‖f ((A.chart i).ofChart y)‖ ≤ supNorm Ω f :=
    le_csSup hb (Set.mem_insert_of_mem 0 ⟨_, hx, rfl⟩)
  rw [chartCoordinateInput, if_pos hyQ, norm_mul]
  exact mul_le_mul hχ hval (norm_nonneg _) hB

/-- Nonnegative pointwise bounds pass to the concrete supremum. -/
private lemma ao_sup_le {V : Type*} [NormedAddCommGroup V] {g : E n → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x ∈ closure Ω, ‖g x‖ ≤ C) :
    supNorm Ω g ≤ C := by
  apply csSup_le ⟨0, Set.mem_insert 0 _⟩
  intro r hr
  change r ∈ insert 0 {v | ∃ x ∈ closure Ω, v = ‖g x‖} at hr
  rcases Set.mem_insert_iff.mp hr with he | he
  · rw [he]
    exact hC
  · obtain ⟨x, hx, rfl⟩ := he
    exact h x hx

/-- Summing a finite family of kernel-difference estimates. -/
private lemma ao_sum_diff_le {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    {P Q : ι → V} {C : ℝ} (h : ∀ i, ‖P i - Q i‖ ≤ C) :
    ‖(∑ i, P i) - (∑ i, Q i)‖ ≤ (Fintype.card ι : ℝ) * C := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖P i - Q i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, C := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

/-- The four ordinary jets of the approximate operator are the corresponding
finite sums of compact weighted kernel integrals. -/
private lemma ao_jet_representations (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) :
    let K := ao_workSet A
    let w := fun i => chartCoordinateInput (A.chart i) (A.cutoff i) f
    let F := ao_patched_kernel A a
    (∀ t x, approxOp A a t f x = ∑ i, ao_jetIntegral (K i) (w i) (F i) t x) ∧
      (∀ t, 0 < t → ∀ x, fderiv ℝ (approxOp A a t f) x =
        ∑ i, ao_jetIntegral (K i) (w i) (ao_spacePartial (F i)) t x) ∧
      (∀ t, 0 < t → ∀ x, fderiv ℝ (fderiv ℝ (approxOp A a t f)) x =
        ∑ i, ao_jetIntegral (K i) (w i) (ao_spacePartial (ao_spacePartial (F i))) t x) ∧
      (∀ t, 0 < t → ∀ x, timeApproxOp A a t f x =
        ∑ i, ao_jetIntegral (K i) (w i) (ao_timePartial (F i)) t x) := by
  dsimp only
  let K := ao_workSet A
  let w := fun i => chartCoordinateInput (A.chart i) (A.cutoff i) f
  let F := ao_patched_kernel A a
  have hK (i : Fin A.count) := ao_workSet_compact A i
  have hw (i : Fin A.count) := ao_workInput_cont A i hf
  have hF (i : Fin A.count) := ao_patched_kernel_smooth A a i
  have h0 (t : ℝ) (x : E n) :
      approxOp A a t f x = ∑ i, ao_jetIntegral (K i) (w i) (F i) t x := by
    unfold approxOp
    apply Finset.sum_congr rfl
    intro i _
    unfold pulledChartApprox
    rw [ao_chart_restrict A a i t f]
    change A.cutoff i x * (∫ y in K i, w i y •
      chartKernel (A.chart i) (a i) t ((A.chart i).toChart x) y) = _
    rw [← integral_const_mul]
    unfold ao_jetIntegral
    apply setIntegral_congr_fun (hK i).isClosed.measurableSet
    intro y _
    simp only [F, ao_patched_kernel, smul_eq_mul]
    ring
  have h1 (t : ℝ) (ht : 0 < t) (x : E n) :
      fderiv ℝ (approxOp A a t f) x =
        ∑ i, ao_jetIntegral (K i) (w i) (ao_spacePartial (F i)) t x := by
    rw [funext (h0 t)]
    exact (HasFDerivAt.fun_sum fun i _ =>
      ao_jetIntegral_space_deriv (hK i) (hw i) (hF i) ht x).fderiv
  refine ⟨h0, h1, ?_, ?_⟩
  · intro t ht x
    rw [funext (h1 t ht)]
    exact (HasFDerivAt.fun_sum fun i _ => ao_jetIntegral_space_deriv
      (hK i) (hw i) (ao_spacePartial_smooth (hF i)) ht x).fderiv
  · intro t ht x
    unfold timeApproxOp
    have he : (fun s => approxOp A a s f x) =
        fun s => ∑ i, ao_jetIntegral (K i) (w i) (F i) s x :=
      funext (fun s => h0 s x)
    rw [he]
    exact (HasDerivAt.fun_sum fun i _ =>
      ao_jetIntegral_time_deriv (hK i) (hw i) (hF i) ht x).deriv

/-- The positive-time spatial slice and its ordinary first derivative are smooth. -/
private lemma ao_slice_smooth (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (approxOp A a t f) ∧ ContDiff ℝ ∞ (fderiv ℝ (approxOp A a t f)) := by
  have hm : ContDiff ℝ ∞ (fun x : E n => (t, x)) := by fun_prop
  have hc : ContDiff ℝ ∞ (approxOp A a t f) :=
    (approxOp_joint_contDiff hn hΩ A a hf).comp_contDiff hm
      (fun _ => ⟨ht, mem_univ _⟩)
  exact ⟨hc, (contDiff_infty_iff_fderiv.mp hc).2⟩

/-- On the closure, differences of smooth ambient functions have the
ordinary differences of first and second derivatives as their within jets. -/
private lemma ao_within_sub_jets (hΩ : IsSmoothBoundedDomain Ω φ)
    {f g : Scalar n} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf' : ContDiff ℝ ∞ (fderiv ℝ f)) (hg' : ContDiff ℝ ∞ (fderiv ℝ g)) :
    EqOn (dWithin Ω (fun x => f x - g x))
      (fun x => fderiv ℝ f x - fderiv ℝ g x) (closure Ω) ∧
      EqOn (d2Within Ω (fun x => f x - g x))
        (fun x => fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x) (closure Ω) := by
  have hd (x : E n) (hx : x ∈ closure Ω) :
      dWithin Ω (fun y => f y - g y) x = fderiv ℝ f x - fderiv ℝ g x := by
    unfold dWithin
    rw [fderivWithin_eq_fderiv (uniqueDiffOn_closure hΩ x hx)
      ((hf.sub hg).differentiable (by simp) x)]
    exact fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  refine ⟨hd, ?_⟩
  intro x hx
  unfold d2Within
  rw [fderivWithin_congr' hd hx, fderivWithin_eq_fderiv (uniqueDiffOn_closure hΩ x hx)
    ((hf'.sub hg').differentiable (by simp) x)]
  exact fderiv_fun_sub (hf'.differentiable (by simp) x) (hg'.differentiable (by simp) x)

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
  classical
  let K := ao_workSet A
  let F := ao_patched_kernel A a
  let η : ℝ := ε / (4 * ((A.count : ℝ) + 1))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηcount : (A.count : ℝ) * η ≤ ε / 4 := by
    have he : η * (4 * ((A.count : ℝ) + 1)) = ε := by
      dsimp only [η]
      exact div_mul_cancel₀ _ (by positivity : 4 * ((A.count : ℝ) + 1) ≠ 0)
    nlinarith only [he, hη]
  have hS := compact_closure hΩ
  have hBex (i : Fin A.count) := ao_input_weight_bound hΩ A i
  choose B hB0 hB using hBex
  let ζ (i : Fin A.count) := η / (B i + 1)
  have hζ (i : Fin A.count) : 0 < ζ i := div_pos hη (by linarith only [hB0 i])
  have hζB (i : Fin A.count) : ζ i * B i ≤ η := by
    have he : ζ i * (B i + 1) = η := by
      dsimp only [ζ]
      exact div_mul_cancel₀ _ (by linarith only [hB0 i] : B i + 1 ≠ 0)
    nlinarith only [he, hζ i]
  have hnear (i : Fin A.count) :
      ∀ᶠ s in 𝓝 t, ∀ x ∈ closure Ω, ∀ f : Scalar n, ContinuousOn f (closure Ω) →
        ‖ao_jetIntegral (K i) (chartCoordinateInput (A.chart i) (A.cutoff i) f)
              (F i) s x -
          ao_jetIntegral (K i) (chartCoordinateInput (A.chart i) (A.cutoff i) f)
              (F i) t x‖ ≤ η * supNorm Ω f ∧
        ‖ao_jetIntegral (K i) (chartCoordinateInput (A.chart i) (A.cutoff i) f)
              (ao_spacePartial (F i)) s x -
          ao_jetIntegral (K i) (chartCoordinateInput (A.chart i) (A.cutoff i) f)
              (ao_spacePartial (F i)) t x‖ ≤ η * supNorm Ω f ∧
        ‖ao_jetIntegral (K i) (chartCoordinateInput (A.chart i) (A.cutoff i) f)
              (ao_spacePartial (ao_spacePartial (F i))) s x -
          ao_jetIntegral (K i) (chartCoordinateInput (A.chart i) (A.cutoff i) f)
              (ao_spacePartial (ao_spacePartial (F i))) t x‖ ≤ η * supNorm Ω f ∧
        ‖ao_jetIntegral (K i) (chartCoordinateInput (A.chart i) (A.cutoff i) f)
              (ao_timePartial (F i)) s x -
          ao_jetIntegral (K i) (chartCoordinateInput (A.chart i) (A.cutoff i) f)
              (ao_timePartial (F i)) t x‖ ≤ η * supNorm Ω f := by
    have hc := ao_patched_kernel_smooth A a i
    have hc1 := ao_spacePartial_smooth hc
    have hc2 := ao_spacePartial_smooth hc1
    have hct := ao_timePartial_smooth hc
    have hK := ao_workSet_compact A i
    have h0 := ao_jetIntegral_uniform hK hS hc.continuousOn ht (hζ i)
    have h1 := ao_jetIntegral_uniform hK hS hc1.continuousOn ht (hζ i)
    have h2 := ao_jetIntegral_uniform hK hS hc2.continuousOn ht (hζ i)
    have h3 := ao_jetIntegral_uniform hK hS hct.continuousOn ht (hζ i)
    filter_upwards [h0, h1, h2, h3] with s hs0 hs1 hs2 hs3
    intro x hx f hf
    let w := chartCoordinateInput (A.chart i) (A.cutoff i) f
    let D := B i * supNorm Ω f
    obtain ⟨hval, hweight⟩ := hB i f hf
    have hw := ao_workInput_cont A i hf
    have hD : 0 ≤ D := mul_nonneg (hB0 i) hval
    have hb : ζ i * D ≤ η * supNorm Ω f := by
      dsimp only [D]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hζB i) hval
    exact ⟨(hs0 x hx w D hw hD hweight).trans hb,
      (hs1 x hx w D hw hD hweight).trans hb,
      (hs2 x hx w D hw hD hweight).trans hb,
      (hs3 x hx w D hw hD hweight).trans hb⟩
  have hall := Filter.eventually_all.mpr hnear
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨ρ, hρ, ?_⟩
  intro s hs hst f hf
  have hsball : s ∈ Metric.ball t ρ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hst
  have hlocal := hball hsball
  have hval : 0 ≤ supNorm Ω f := by
    unfold supNorm normValues
    exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
  obtain ⟨h0, h1, h2, h3⟩ := ao_jet_representations A a hf
  obtain ⟨hss, hss'⟩ := ao_slice_smooth hn hΩ A a hf hs
  obtain ⟨htt, htt'⟩ := ao_slice_smooth hn hΩ A a hf ht
  obtain ⟨hd1, hd2⟩ := ao_within_sub_jets hΩ hss htt hss' htt'
  let C := ε / 4 * supNorm Ω f
  have hC : 0 ≤ C := mul_nonneg (by linarith only [hε]) hval
  have hfinal : (Fintype.card (Fin A.count) : ℝ) * (η * supNorm Ω f) ≤ C := by
    rw [Fintype.card_fin, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hηcount hval
  have hv (x : E n) (hx : x ∈ closure Ω) :
      ‖approxOp A a s f x - approxOp A a t f x‖ ≤ C := by
    rw [h0 s x, h0 t x]
    exact (ao_sum_diff_le (fun i => (hlocal i x hx f hf).1)).trans hfinal
  have hgrad (x : E n) (hx : x ∈ closure Ω) :
      ‖dWithin Ω (fun y => approxOp A a s f y - approxOp A a t f y) x‖ ≤ C := by
    rw [hd1 hx]
    change ‖fderiv ℝ (approxOp A a s f) x - fderiv ℝ (approxOp A a t f) x‖ ≤ C
    rw [h1 s hs x, h1 t ht x]
    exact (ao_sum_diff_le (fun i => (hlocal i x hx f hf).2.1)).trans hfinal
  have hhess (x : E n) (hx : x ∈ closure Ω) :
      ‖d2Within Ω (fun y => approxOp A a s f y - approxOp A a t f y) x‖ ≤ C := by
    rw [hd2 hx]
    change ‖fderiv ℝ (fderiv ℝ (approxOp A a s f)) x -
      fderiv ℝ (fderiv ℝ (approxOp A a t f)) x‖ ≤ C
    rw [h2 s hs x, h2 t ht x]
    exact (ao_sum_diff_le (fun i => (hlocal i x hx f hf).2.2.1)).trans hfinal
  have htime (x : E n) (hx : x ∈ closure Ω) :
      ‖timeApproxOp A a s f x - timeApproxOp A a t f x‖ ≤ C := by
    rw [h3 s hs x, h3 t ht x]
    exact (ao_sum_diff_le (fun i => (hlocal i x hx f hf).2.2.2)).trans hfinal
  have hv' := ao_sup_le hC hv
  have hg' := ao_sup_le hC hgrad
  have hh' := ao_sup_le hC hhess
  have ht' := ao_sup_le hC htime
  unfold c2Norm c1Norm
  dsimp only [C] at hv' hg' hh' ht'
  linarith only [hv', hg', hh', ht']

end

end ShenWork.HigherDim.Existence
