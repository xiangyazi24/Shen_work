import Chemotaxis.HigherDim.Existence.MildClass

/-!
# Weighted trajectories as a closed graph in a genuine Banach product

This file contains N04--N05. The ambient product uses the maximum norm.
Its first component is the continuous value path, and its second component
is the bounded continuous path of square-root-time weighted derivative traces.
-/

open Set Filter Topology
open scoped ContDiff

namespace Chemotaxis.HigherDim.Existence

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n} {τ : ℝ}

/-- Bounded continuous derivative traces on the closure. -/
abbrev KDerivative (Ω : Set (E n)) :=
  BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] ℝ)

/-- The Banach product containing a value path and a weighted derivative path. -/
abbrev WeightedRaw (Ω : Set (E n)) (τ : ℝ) :=
  BoundedContinuousFunction (↥(Icc (0 : ℝ) τ)) (KFun Ω) ×
    BoundedContinuousFunction (↥(Ioc (0 : ℝ) τ)) (KDerivative Ω)

/-- The derivative graph relation between the two product components. -/
def WeightedCompatible (Ω : Set (E n)) (τ : ℝ) (p : WeightedRaw Ω τ) : Prop :=
  ∀ t : ↥(Ioc (0 : ℝ) τ), ∀ x : ↥(closure Ω),
    HasFDerivWithinAt
      (ambient Ω (p.1 ⟨(t : ℝ), le_of_lt t.property.1, t.property.2⟩))
      ((Real.sqrt (t : ℝ))⁻¹ • p.2 t x) (closure Ω) x

/-- The actual weighted trajectory space, with its inherited product metric. -/
abbrev WeightedSpace (Ω : Set (E n)) (τ : ℝ) :=
  {p : WeightedRaw Ω τ // WeightedCompatible Ω τ p}

/-- Evaluate a weighted trajectory inside its closed time interval; use zero outside. -/
noncomputable def weightedEval (w : WeightedSpace Ω τ) (t : ℝ) : KFun Ω := by
  classical
  exact if ht : t ∈ Icc (0 : ℝ) τ then w.val.1 ⟨t, ht⟩ else 0

/-- The embedding of positive times into the closed time interval. -/
private def wp_closedTime (t : ↥(Ioc (0 : ℝ) τ)) : ↥(Icc (0 : ℝ) τ) :=
  ⟨t, t.2.1.le, t.2.2⟩

/-- Evaluation on the actual closed interval. -/
private lemma wp_eval (w : WeightedSpace Ω τ) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    weightedEval w t = w.val.1 ⟨t, ht⟩ := by
  classical
  rw [weightedEval, dif_pos ht]

/-- The unweighted derivative component at a strictly positive time. -/
private def wp_trace (p : WeightedRaw Ω τ) (t : ↥(Ioc (0 : ℝ) τ)) : KDerivative Ω :=
  (Real.sqrt (t : ℝ))⁻¹ • p.2 t

/-- A graph element has the prescribed unweighted derivative on the closure. -/
private lemma wp_has (w : WeightedSpace Ω τ) (t : ↥(Ioc (0 : ℝ) τ)) :
    ∀ x : ↥(closure Ω), HasFDerivWithinAt (ambient Ω (weightedEval w t))
      (wp_trace w.val t x) (closure Ω) x := by
  intro x
  have ht : (t : ℝ) ∈ Icc 0 τ := ⟨t.property.1.le, t.property.2⟩
  rw [wp_eval w ht]
  exact w.property t x

/-- A continuous derivative trace determines the concrete within derivative. -/
private lemma wp_deriv_eq (hΩ : IsSmoothBoundedDomain Ω φ)
    {f : KFun Ω} {J : KDerivative Ω}
    (hf : ∀ x : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω f) (J x) (closure Ω) x)
    (x : ↥(closure Ω)) :
    dWithin Ω (ambient Ω f) x = J x :=
  (hf x).fderivWithin (uniqueDiffOn_closure hΩ x x.property)

/-- The concrete supremum of a represented trace is its bounded-function norm. -/
private lemma wp_trace_norm {g : E n → (E n →L[ℝ] ℝ)} (J : KDerivative Ω)
    (he : ∀ x : ↥(closure Ω), g x = J x) :
    ValuesBounded Ω g ∧ supNorm Ω g = ‖J‖ := by
  have hb : ∀ r ∈ normValues Ω g, r ≤ ‖J‖ := by
    intro r hr
    change r ∈ insert 0 {v | ∃ x ∈ closure Ω, v = ‖g x‖} at hr
    rcases Set.mem_insert_iff.mp hr with h | h
    · rw [h]
      exact norm_nonneg _
    · obtain ⟨x, hx, rfl⟩ := h
      have hx' := he ⟨x, hx⟩
      change g x = J ⟨x, hx⟩ at hx'
      rw [hx']
      exact BoundedContinuousFunction.norm_coe_le_norm J _
  have hbd : ValuesBounded Ω g := ⟨‖J‖, hb⟩
  have h0 : 0 ≤ supNorm Ω g := le_csSup hbd (Set.mem_insert 0 _)
  refine ⟨hbd, le_antisymm (csSup_le ⟨0, Set.mem_insert 0 _⟩ hb) ?_⟩
  apply (BoundedContinuousFunction.norm_le h0).2
  intro x
  rw [← he x]
  exact le_csSup hbd (Set.mem_insert_of_mem 0 ⟨x, x.property, rfl⟩)

/-- The C¹ regularity criterion for an actual continuous derivative trace. -/
private lemma wp_slice_regular (hΩ : IsSmoothBoundedDomain Ω φ)
    {f : KFun Ω} {J : KDerivative Ω}
    (hf : ∀ x : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω f) (J x) (closure Ω) x) :
    C1Regular Ω (ambient Ω f) := by
  have hd : DifferentiableOn ℝ (ambient Ω f) (closure Ω) := by
    intro x hx
    exact (hf ⟨x, hx⟩).differentiableWithinAt
  have hc : ContinuousOn (dWithin Ω (ambient Ω f)) (closure Ω) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun x : ↥(closure Ω) => dWithin Ω (ambient Ω f) x)
    have he : (fun x : ↥(closure Ω) => dWithin Ω (ambient Ω f) x) =
        fun x => J x := funext (wp_deriv_eq hΩ hf)
    rw [he]
    exact J.continuous
  apply c1Regular_of_contDiffOn hΩ
  have h := contDiffOn_succ_of_fderivWithin (n := 0) hd (by simp)
    (contDiffOn_zero.mpr hc)
  simpa using h

/-- The zero ambient representative preserves subtraction. -/
private lemma wp_ambient_sub (f g : KFun Ω) :
    ambient Ω (f - g) = ambient Ω f - ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · simp [ambient, hx]
  · simp [ambient, hx]

/-- The difference of two represented traces represents the derivative of the difference. -/
private lemma wp_sub_has {f g : KFun Ω} {J K : KDerivative Ω}
    (hf : ∀ x : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω f) (J x) (closure Ω) x)
    (hg : ∀ x : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω g) (K x) (closure Ω) x) :
    ∀ x : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω (f - g)) ((J - K) x) (closure Ω) x := by
  intro x
  rw [wp_ambient_sub]
  exact (hf x).sub (hg x)

/-- The exact norm of a represented within derivative. -/
private lemma wp_slice_norm (hΩ : IsSmoothBoundedDomain Ω φ)
    {f : KFun Ω} {J : KDerivative Ω}
    (hf : ∀ x : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω f) (J x) (closure Ω) x) :
    supNorm Ω (dWithin Ω (ambient Ω f)) = ‖J‖ :=
  (wp_trace_norm J (wp_deriv_eq hΩ hf)).2

/-- The concrete C¹ distance is the sum of the value and trace norm differences. -/
private lemma wp_c1_distance (hΩ : IsSmoothBoundedDomain Ω φ)
    {f g : KFun Ω} {J K : KDerivative Ω}
    (hf : ∀ x : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω f) (J x) (closure Ω) x)
    (hg : ∀ x : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω g) (K x) (closure Ω) x) :
    c1Norm Ω (ambient Ω (f - g)) = ‖f - g‖ + ‖J - K‖ := by
  unfold c1Norm
  rw [(supNorm_ambient Ω (f - g)).2, wp_slice_norm hΩ (wp_sub_has hf hg)]

/-- Package the within derivative of a C¹ slice as a bounded continuous trace. -/
private def wp_firstTrace (hΩ : IsSmoothBoundedDomain Ω φ) (f : KFun Ω)
    (hf : C1Regular Ω (ambient Ω f)) : KDerivative Ω :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ↥(closure Ω) => dWithin Ω (ambient Ω f) x)
    (continuousOn_iff_continuous_domRestrict.mp
      (hf.1.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl))
    (supNorm Ω (dWithin Ω (ambient Ω f)))
    (fun x => le_csSup hf.2.2 (Set.mem_insert_of_mem 0 ⟨x, x.property, rfl⟩))

/-- The packaged first trace has the required derivative relation. -/
private lemma wp_firstTrace_has (hΩ : IsSmoothBoundedDomain Ω φ) (f : KFun Ω)
    (hf : C1Regular Ω (ambient Ω f)) :
    ∀ x : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω f) (wp_firstTrace hΩ f hf x) (closure Ω) x := by
  intro x
  change HasFDerivWithinAt (ambient Ω f) (dWithin Ω (ambient Ω f) x) (closure Ω) x
  exact (hf.1.differentiableOn_one x x.property).hasFDerivWithinAt

/-- Positive-time unweighting is continuous in the bounded trace norm. -/
private lemma wp_trace_continuous (p : WeightedRaw Ω τ) :
    Continuous (wp_trace p) := by
  have hs : Continuous (fun t : ↥(Ioc (0 : ℝ) τ) => (Real.sqrt (t : ℝ))⁻¹) :=
    (Real.continuous_sqrt.comp continuous_subtype_val).inv₀
      (fun t => (Real.sqrt_pos.2 t.2.1).ne')
  exact hs.smul p.2.continuous

/-- At positive time the square-root factor cancels the inverse scalar in the trace norm. -/
private lemma wp_cancel_weight {t : ℝ} (ht : 0 < t) (J : KDerivative Ω) :
    Real.sqrt t * ‖(Real.sqrt t)⁻¹ • J‖ = ‖J‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt t)⁻¹),
    ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 ht).ne', one_mul]

/-- At a fixed time evaluation is continuous as a function of the graph element. -/
private lemma wp_eval_continuous (t : ℝ) :
    Continuous (fun w : WeightedSpace Ω τ => weightedEval w t) := by
  classical
  by_cases ht : t ∈ Icc 0 τ
  · have he : (fun w : WeightedSpace Ω τ => weightedEval w t) =
        fun w => w.val.1 ⟨t, ht⟩ := funext (fun w => wp_eval w ht)
    rw [he]
    exact (BoundedContinuousFunction.lipschitz_eval_const
      (⟨t, ht⟩ : ↥(Icc (0 : ℝ) τ))).continuous.comp
      (continuous_fst.comp continuous_subtype_val)
  · have he : (fun w : WeightedSpace Ω τ => weightedEval w t) =
        fun _ => (0 : KFun Ω) := by
      funext w
      simp [weightedEval, ht]
    rw [he]
    exact continuous_const

/-- A continuous C¹ trajectory with a finite weighted bound has a graph representative. -/
private lemma wp_pack (hΩ : IsSmoothBoundedDomain Ω φ) (U : ℝ → KFun Ω)
    (hU : ContinuousOn U (Icc 0 τ))
    (hreg : C1TimeContinuous Ω (Ioc 0 τ) U) {A : ℝ} (_hA : 0 ≤ A)
    (hbound : ∀ t ∈ Ioc 0 τ,
      Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (U t))) ≤ A) :
    ∃ w : WeightedSpace Ω τ, ∀ t ∈ Icc 0 τ, weightedEval w t = U t := by
  let : CompactSpace (↥(Icc (0 : ℝ) τ)) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let V : BoundedContinuousFunction (↥(Icc (0 : ℝ) τ)) (KFun Ω) :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t => U t, continuousOn_iff_continuous_domRestrict.mp hU⟩
  let J : ↥(Ioc (0 : ℝ) τ) → KDerivative Ω := fun t =>
    wp_firstTrace hΩ (U t) (hreg.1 t t.2)
  have hJ (t : ↥(Ioc (0 : ℝ) τ)) :
      ∀ x : ↥(closure Ω), HasFDerivWithinAt (ambient Ω (U t))
        (J t x) (closure Ω) x :=
    wp_firstTrace_has hΩ (U t) (hreg.1 t t.2)
  have hJdist (s t : ↥(Ioc (0 : ℝ) τ)) :
      dist (J s) (J t) ≤ c1Norm Ω (ambient Ω (U s - U t)) := by
    rw [dist_eq_norm, wp_c1_distance hΩ (hJ s) (hJ t)]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hJc : Continuous J := by
    rw [continuous_iff_continuousAt]
    intro t
    change Tendsto J (𝓝 t) (𝓝 (J t))
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hlim : Tendsto (fun s : ↥(Ioc (0 : ℝ) τ) =>
        c1Norm Ω (ambient Ω (U s - U t))) (𝓝 t) (𝓝 0) :=
      (tendsto_nhdsWithin_iff_subtype t.2 _ _).mp (hreg.2 t t.2)
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (Eventually.of_forall fun s => hJdist s t) hlim
  let G : ↥(Ioc (0 : ℝ) τ) → KDerivative Ω := fun t => Real.sqrt (t : ℝ) • J t
  have hGc : Continuous G := (Real.continuous_sqrt.comp continuous_subtype_val).smul hJc
  have hGn (t : ↥(Ioc (0 : ℝ) τ)) : ‖G t‖ ≤ A := by
    change ‖Real.sqrt (t : ℝ) • J t‖ ≤ A
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← wp_slice_norm hΩ (hJ t)]
    exact hbound t t.2
  let p : WeightedRaw Ω τ :=
    (V, BoundedContinuousFunction.ofNormedAddCommGroup G hGc A hGn)
  have hp : WeightedCompatible Ω τ p := by
    intro t x
    change HasFDerivWithinAt (ambient Ω (U t))
      ((Real.sqrt (t : ℝ))⁻¹ • (Real.sqrt (t : ℝ) • J t x)) (closure Ω) x
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 t.2.1).ne', one_smul]
    exact hJ t x
  refine ⟨⟨p, hp⟩, ?_⟩
  intro t ht
  rw [wp_eval _ ht]
  rfl

/-- The inverse square-root heat profile cancels the trajectory weight. -/
private lemma wp_sqrt_rpow {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * t ^ (-(1 / 2 : ℝ)) = 1 := by
  rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow,
    mul_inv_cancel₀ (Real.sqrt_pos.2 ht).ne']

/-- Nonnegative heat operators preserving constants preserve a closed value band. -/
private lemma wp_heat_band (H : NeumannHeat Ω φ) {t δ M : ℝ} (ht : 0 ≤ t)
    {f : KFun Ω} (hf : InValueBand δ M f) :
    InValueBand δ M (H.op t f) := by
  intro x
  have hlo : ∀ y, 0 ≤ (f - δ • (1 : KFun Ω)) y := by
    intro y
    change 0 ≤ f y - δ * 1
    linarith only [(hf y).1]
  have hhi : ∀ y, 0 ≤ (M • (1 : KFun Ω) - f) y := by
    intro y
    change 0 ≤ M * 1 - f y
    linarith only [(hf y).2]
  have hl := H.spec.positive t ht _ hlo x
  have hr := H.spec.positive t ht _ hhi x
  rw [map_sub, map_smul, H.spec.constant t ht] at hl hr
  change 0 ≤ H.op t f x - δ * 1 at hl
  change 0 ≤ M * 1 - H.op t f x at hr
  exact ⟨by linarith only [hl], by linarith only [hr]⟩

/-- N04: the compatible derivative graph is closed in the Banach product. -/
theorem weighted_graph_closed (hΩ : IsSmoothBoundedDomain Ω φ) (τ : ℝ) :
    IsClosed {p : WeightedRaw Ω τ | WeightedCompatible Ω τ p} := by
  apply isSeqClosed_iff_isClosed.mp
  intro p q hp hlim
  change WeightedCompatible Ω τ q
  intro t x
  let v : ℕ → KFun Ω := fun j => (p j).1 (wp_closedTime t)
  let J : ℕ → KDerivative Ω := fun j => wp_trace (p j) t
  let V : KFun Ω := q.1 (wp_closedTime t)
  let K : KDerivative Ω := wp_trace q t
  have hder (j : ℕ) :
      ∀ y : ↥(closure Ω), HasFDerivWithinAt (ambient Ω (v j))
        (J j y) (closure Ω) y := by
    have hj : WeightedCompatible Ω τ (p j) := hp j
    exact hj t
  have hreg (j : ℕ) : C1Regular Ω (ambient Ω (v j)) :=
    wp_slice_regular hΩ (hder j)
  have hcv : Continuous (fun r : WeightedRaw Ω τ => r.1 (wp_closedTime t)) :=
    (BoundedContinuousFunction.lipschitz_eval_const (wp_closedTime t)).continuous.comp
      continuous_fst
  have hcJ : Continuous (fun r : WeightedRaw Ω τ => wp_trace r t) := by
    change Continuous (fun r : WeightedRaw Ω τ => (Real.sqrt (t : ℝ))⁻¹ • r.2 t)
    exact Continuous.const_smul (M := ℝ)
      ((BoundedContinuousFunction.lipschitz_eval_const t).continuous.comp continuous_snd) _
  have hv : Tendsto v atTop (𝓝 V) := (hcv.tendsto q).comp hlim
  have hJ : Tendsto J atTop (𝓝 K) := (hcJ.tendsto q).comp hlim
  have hC : CauchyFor (fun u z => c1Norm Ω (ambient Ω (u - z))) v := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv (ε / 4) (by positivity)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hJ (ε / 4) (by positivity)
    refine ⟨max N M, ?_⟩
    intro i hi j hj
    have hvi := hN i ((le_max_left N M).trans hi)
    have hvj := hN j ((le_max_left N M).trans hj)
    have hJi := hM i ((le_max_right N M).trans hi)
    have hJj := hM j ((le_max_right N M).trans hj)
    have hvij := dist_triangle (v i) V (v j)
    have hJij := dist_triangle (J i) K (J j)
    rw [dist_comm V (v j)] at hvij
    rw [dist_comm K (J j)] at hJij
    change c1Norm Ω (ambient Ω (v i - v j)) < ε
    rw [wp_c1_distance hΩ (hder i) (hder j)]
    simp only [← dist_eq_norm]
    linarith only [hvi, hvj, hJi, hJj, hvij, hJij]
  obtain ⟨g, hg, hconv⟩ := c1_complete hΩ hreg hC
  have hvg : Tendsto v atTop (𝓝 g) :=
    c1_convergence_implies_uniform hΩ hreg hg hconv
  have hgV : g = V := tendsto_nhds_unique hvg hv
  let Jg := wp_firstTrace hΩ g hg
  have hJg : ∀ y : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω g) (Jg y) (closure Ω) y :=
    wp_firstTrace_has hΩ g hg
  have hlimJ : Tendsto J atTop (𝓝 Jg) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    refine ⟨N, ?_⟩
    intro j hj
    have hh := hN j hj
    change c1Norm Ω (ambient Ω (v j - g)) < ε at hh
    rw [wp_c1_distance hΩ (hder j) hJg] at hh
    rw [dist_eq_norm]
    linarith only [hh, norm_nonneg (v j - g)]
  have hJK : Jg = K := tendsto_nhds_unique hlimJ hJ
  change HasFDerivWithinAt (ambient Ω V) (K x) (closure Ω) x
  rw [← hgV, ← hJK]
  exact hJg x

/-- N04: completeness is a theorem about the inherited metric, not a fabricated norm. -/
theorem weighted_complete (hΩ : IsSmoothBoundedDomain Ω φ) (τ : ℝ) :
    CompleteSpace (WeightedSpace Ω τ) := by
  exact (weighted_graph_closed hΩ τ).isComplete.completeSpace_coe

/-- Weighted graph elements give continuous value paths and continuous first jets. -/
theorem weighted_regular (hΩ : IsSmoothBoundedDomain Ω φ)
    (w : WeightedSpace Ω τ) :
    ContinuousOn (weightedEval w) (Icc 0 τ) ∧
      C1TimeContinuous Ω (Ioc 0 τ) (weightedEval w) := by
  have hv0 : ContinuousOn (weightedEval w) (Icc 0 τ) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun t : ↥(Icc (0 : ℝ) τ) => weightedEval w t)
    have he : (fun t : ↥(Icc (0 : ℝ) τ) => weightedEval w t) =
        fun t => w.val.1 t := funext (fun t => wp_eval w t.property)
    rw [he]
    exact w.val.1.continuous
  refine ⟨hv0, ?_, ?_⟩
  · intro t ht
    exact wp_slice_regular hΩ (wp_has w ⟨t, ht⟩)
  · intro t ht
    let t' : ↥(Ioc (0 : ℝ) τ) := ⟨t, ht⟩
    have hv : Continuous (fun s : ↥(Ioc (0 : ℝ) τ) => weightedEval w s) :=
      (hv0.mono (fun _ hs => ⟨hs.1.le, hs.2⟩)).domRestrict
    have hJ := wp_trace_continuous w.val
    apply (tendsto_nhdsWithin_iff_subtype ht _ _).mpr
    change Tendsto (fun s : ↥(Ioc (0 : ℝ) τ) =>
      c1Norm Ω (ambient Ω (weightedEval w s - weightedEval w t')))
      (𝓝 t') (𝓝 0)
    have he : (fun s : ↥(Ioc (0 : ℝ) τ) =>
        c1Norm Ω (ambient Ω (weightedEval w s - weightedEval w t'))) =
        fun s : ↥(Ioc (0 : ℝ) τ) => ‖weightedEval w s - weightedEval w t'‖ +
          ‖wp_trace w.val s - wp_trace w.val t'‖ :=
      funext fun s => wp_c1_distance hΩ (wp_has w s) (wp_has w t')
    rw [he]
    have hc : Continuous (fun s : ↥(Ioc (0 : ℝ) τ) =>
        ‖weightedEval w s - weightedEval w t'‖ +
          ‖wp_trace w.val s - wp_trace w.val t'‖) :=
      (hv.sub continuous_const).norm.add (hJ.sub continuous_const).norm
    simpa only [sub_self, norm_zero, add_zero] using hc.tendsto t'

/-- The product distance controls both differences used in the weighted fixed point. -/
theorem weighted_distance_estimates (hΩ : IsSmoothBoundedDomain Ω φ)
    (w z : WeightedSpace Ω τ) :
    (∀ t ∈ Icc 0 τ, ‖weightedEval w t - weightedEval z t‖ ≤ dist w z) ∧
    (∀ t ∈ Ioc 0 τ,
      Real.sqrt t *
        supNorm Ω (dWithin Ω (ambient Ω (weightedEval w t - weightedEval z t))) ≤
          dist w z) := by
  constructor
  · intro t ht
    rw [wp_eval w ht, wp_eval z ht, ← dist_eq_norm]
    change dist (w.val.1 ⟨t, ht⟩) (z.val.1 ⟨t, ht⟩) ≤ dist w.val z.val
    rw [Prod.dist_eq]
    exact (BoundedContinuousFunction.dist_coe_le_dist
      (⟨t, ht⟩ : ↥(Icc (0 : ℝ) τ))).trans
      (le_max_left _ _)
  · intro t ht
    let s : ↥(Ioc (0 : ℝ) τ) := ⟨t, ht⟩
    have he := wp_slice_norm hΩ (wp_sub_has (wp_has w s) (wp_has z s))
    change supNorm Ω (dWithin Ω (ambient Ω (weightedEval w t - weightedEval z t))) =
      ‖wp_trace w.val s - wp_trace z.val s‖ at he
    rw [he]
    simp only [wp_trace, ← smul_sub]
    rw [wp_cancel_weight ht.1]
    change ‖w.val.2 s - z.val.2 s‖ ≤ dist w.val z.val
    rw [← dist_eq_norm, Prod.dist_eq]
    exact (BoundedContinuousFunction.dist_coe_le_dist s).trans (le_max_right _ _)

/-- Each weighted graph element has the required bounded weighted first derivative. -/
theorem weighted_derivative_bound (hΩ : IsSmoothBoundedDomain Ω φ)
    (w : WeightedSpace Ω τ) :
    ∀ t ∈ Ioc 0 τ,
      Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (weightedEval w t))) ≤
        ‖w.val.2‖ := by
  intro t ht
  let s : ↥(Ioc (0 : ℝ) τ) := ⟨t, ht⟩
  have he := wp_slice_norm hΩ (wp_has w s)
  change supNorm Ω (dWithin Ω (ambient Ω (weightedEval w t))) =
    ‖wp_trace w.val s‖ at he
  rw [he]
  change Real.sqrt t * ‖(Real.sqrt t)⁻¹ • w.val.2 s‖ ≤ ‖w.val.2‖
  rw [wp_cancel_weight ht.1]
  exact BoundedContinuousFunction.norm_coe_le_norm w.val.2 s

/-- A chosen heat gradient constant, with its exact quantifier order. -/
def HeatGradientBound (H : NeumannHeat Ω φ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ f : KFun Ω,
    supNorm Ω (dWithin Ω (ambient Ω (H.op t f))) ≤
      C * t ^ (-(1 / 2 : ℝ)) * ‖f‖

/-- A heat gradient constant exists independently of any initial datum. -/
theorem exists_heat_gradient_constant (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) :
    ∃ C : ℝ, HeatGradientBound H C := by
  obtain ⟨C, hC, hest⟩ := heat_basic_estimates hn hΩ H
  refine ⟨C, hC.le, ?_⟩
  intro t ht f
  have hv : 0 ≤ supNorm Ω (ambient Ω (H.op t f)) := by
    rw [(supNorm_ambient Ω (H.op t f)).2]
    exact norm_nonneg _
  exact (le_add_of_nonneg_left hv).trans (hest t ht f).1

/-- The equality that specifies a heat orbit as a weighted trajectory. -/
def IsHeatCenter (H : NeumannHeat Ω φ) (f : KFun Ω)
    (c : WeightedSpace Ω τ) : Prop :=
  ∀ t ∈ Icc 0 τ, weightedEval c t = H.op t f

/-- Heat orbits have actual representatives in the complete weighted space. -/
theorem exists_heat_center (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    (_hτ : 0 < τ) (hτ1 : τ ≤ 1) (f : KFun Ω) :
    ∃ c : WeightedSpace Ω τ, IsHeatCenter H f c := by
  have hU : ContinuousOn (fun t => H.op t f) (Icc 0 τ) :=
    (H.spec.continuous f).mono (fun _ ht => ht.1)
  have hsub : Ioc (0 : ℝ) τ ⊆ Ioi 0 := fun _ ht => ht.1
  have hreg : C1TimeContinuous Ω (Ioc 0 τ) (fun t => H.op t f) := by
    refine ⟨fun t ht => (c2_controls_c1 hΩ ((H.spec.classical f).1 t ht.1)).1, ?_⟩
    intro t ht
    have hlim := ((H.spec.classical f).2 t ht.1).mono_left (nhdsWithin_mono t hsub)
    have hdiff (s : ℝ) (hs : s ∈ Ioc 0 τ) :
        C2Regular Ω (ambient Ω (H.op s f - H.op t f)) := by
      apply c2Regular_of_contDiffOn hΩ
      rw [wp_ambient_sub]
      exact ((H.spec.classical f).1 s hs.1).1.sub ((H.spec.classical f).1 t ht.1).1
    apply squeeze_zero' ?_ ?_ hlim
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hr := (c2_controls_c1 hΩ (hdiff s hs)).1
      exact (le_csSup hr.2.1 (Set.mem_insert 0 _)).trans (c1_controls_values hr)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (c2_controls_c1 hΩ (hdiff s hs)).2
  obtain ⟨CH, hCH⟩ := exists_heat_gradient_constant hn hΩ H
  apply wp_pack hΩ (fun t => H.op t f) hU hreg (A := CH * ‖f‖)
    (mul_nonneg hCH.1 (norm_nonneg _))
  intro t ht
  calc
    _ ≤ Real.sqrt t * (CH * t ^ (-(1 / 2 : ℝ)) * ‖f‖) :=
      mul_le_mul_of_nonneg_left (hCH.2 t ⟨ht.1, ht.2.trans hτ1⟩ f)
        (Real.sqrt_nonneg _)
    _ = CH * (Real.sqrt t * t ^ (-(1 / 2 : ℝ))) * ‖f‖ := by ring
    _ = CH * ‖f‖ := by rw [wp_sqrt_rpow ht.1, mul_one]

/-- The closed affine ball with the prescribed initial value. -/
def positiveBall (c : WeightedSpace Ω τ) (f : KFun Ω) (δ : ℝ) :
    Set (WeightedSpace Ω τ) :=
  {w | weightedEval w 0 = f ∧ dist w c ≤ δ / 2}

/-- The metric subtype on which the nonlinear contraction acts. -/
abbrev PositiveBall (c : WeightedSpace Ω τ) (f : KFun Ω) (δ : ℝ) :=
  ↥(positiveBall c f δ)

/-- N05: the positive ball is closed in the weighted space. -/
theorem positive_ball_closed (c : WeightedSpace Ω τ) (f : KFun Ω) (δ : ℝ) :
    IsClosed (positiveBall c f δ) := by
  change IsClosed ({w : WeightedSpace Ω τ | weightedEval w 0 = f} ∩
    {w : WeightedSpace Ω τ | dist w c ≤ δ / 2})
  exact (isClosed_eq (wp_eval_continuous 0) continuous_const).inter
    (isClosed_le (continuous_id.dist continuous_const) continuous_const)

/-- N05: the positive ball is complete in the inherited metric. -/
theorem positive_ball_complete (hΩ : IsSmoothBoundedDomain Ω φ)
    (c : WeightedSpace Ω τ) (f : KFun Ω) (δ : ℝ) :
    CompleteSpace (PositiveBall c f δ) := by
  let : CompleteSpace (WeightedSpace Ω τ) := weighted_complete hΩ τ
  exact (positive_ball_closed c f δ).isComplete.completeSpace_coe

/-- N05: the heat center belongs to the ball, so it is nonempty. -/
theorem positive_ball_nonempty (H : NeumannHeat Ω φ)
    {f : KFun Ω} {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (hτ : 0 < τ) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (PositiveBall c f δ) := by
  refine ⟨⟨c, ?_⟩⟩
  change weightedEval c 0 = f ∧ dist c c ≤ δ / 2
  refine ⟨?_, ?_⟩
  · rw [hc 0 ⟨le_rfl, hτ.le⟩, H.spec.zero]
    rfl
  · rw [dist_self]
    exact (half_pos hδ).le

/-- N05: every ball element has the common positive band and weighted gradient budget. -/
theorem positive_ball_bounds
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {CH δ M : ℝ} (hCH : HeatGradientBound H CH)
    (hδ : 0 < δ) (hδM : δ ≤ M) (_hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w : PositiveBall c f δ) :
    (∀ t ∈ Icc 0 τ, InValueBand (δ / 2) (2 * M) (weightedEval w.val t)) ∧
    (∀ t ∈ Ioc 0 τ,
      Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (weightedEval w.val t))) ≤
        CH * M + δ / 2) := by
  have hdist : dist w.val c ≤ δ / 2 := w.property.2
  have hM : 0 ≤ M := hδ.le.trans hδM
  have hfM : ‖f‖ ≤ M := by
    apply (BoundedContinuousFunction.norm_le hM).2
    intro x
    rw [Real.norm_of_nonneg (hδ.le.trans (hf x).1)]
    exact (hf x).2
  obtain ⟨hval, hgrad⟩ := weighted_distance_estimates hΩ w.val c
  constructor
  · intro t ht x
    have hv := (hval t ht).trans hdist
    rw [hc t ht] at hv
    have hpt := (BoundedContinuousFunction.norm_coe_le_norm
      (weightedEval w.val t - H.op t f) x).trans hv
    change ‖weightedEval w.val t x - H.op t f x‖ ≤ δ / 2 at hpt
    rw [Real.norm_eq_abs, abs_le] at hpt
    have hb := wp_heat_band H ht.1 hf x
    exact ⟨by linarith only [hpt.1, hb.1],
      by linarith only [hpt.2, hb.2, hδM, hM]⟩
  · intro t ht
    let s : ↥(Ioc (0 : ℝ) τ) := ⟨t, ht⟩
    have hW := wp_slice_norm hΩ (wp_has w.val s)
    have hC := wp_slice_norm hΩ (wp_has c s)
    have hD := wp_slice_norm hΩ (wp_sub_has (wp_has w.val s) (wp_has c s))
    change supNorm Ω (dWithin Ω (ambient Ω (weightedEval w.val t))) =
      ‖wp_trace w.val.val s‖ at hW
    change supNorm Ω (dWithin Ω (ambient Ω (weightedEval c t))) =
      ‖wp_trace c.val s‖ at hC
    change supNorm Ω
      (dWithin Ω (ambient Ω (weightedEval w.val t - weightedEval c t))) =
        ‖wp_trace w.val.val s - wp_trace c.val s‖ at hD
    have hdiff := (hgrad t ht).trans hdist
    rw [hD] at hdiff
    have hheat : Real.sqrt t * ‖wp_trace c.val s‖ ≤ CH * M := by
      rw [← hC, hc t ⟨ht.1.le, ht.2⟩]
      calc
        _ ≤ Real.sqrt t * (CH * t ^ (-(1 / 2 : ℝ)) * ‖f‖) :=
          mul_le_mul_of_nonneg_left (hCH.2 t ⟨ht.1, ht.2.trans hτ1⟩ f)
            (Real.sqrt_nonneg _)
        _ = CH * ‖f‖ := by
          calc
            _ = CH * (Real.sqrt t * t ^ (-(1 / 2 : ℝ))) * ‖f‖ := by ring
            _ = _ := by rw [wp_sqrt_rpow ht.1, mul_one]
        _ ≤ CH * M := mul_le_mul_of_nonneg_left hfM hCH.1
    rw [hW]
    calc
      _ ≤ Real.sqrt t * (‖wp_trace w.val.val s - wp_trace c.val s‖ +
          ‖wp_trace c.val s‖) :=
        mul_le_mul_of_nonneg_left
          (by
            calc
              ‖wp_trace w.val.val s‖ =
                  ‖(wp_trace w.val.val s - wp_trace c.val s) + wp_trace c.val s‖ := by
                rw [sub_add_cancel]
              _ ≤ _ := norm_add_le _ _) (Real.sqrt_nonneg _)
      _ = Real.sqrt t * ‖wp_trace w.val.val s - wp_trace c.val s‖ +
          Real.sqrt t * ‖wp_trace c.val s‖ := by ring
      _ ≤ CH * M + δ / 2 := by linarith only [hdiff, hheat]

end

end Chemotaxis.HigherDim.Existence
