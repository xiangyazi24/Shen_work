import Chemotaxis.HigherDim.Existence.ParametrixCorrection
import Chemotaxis.HigherDim.Existence.HeatComparison
import Chemotaxis.HigherDim.Existence.HeatOperatorGraph

/-! Second part of `Chemotaxis.HigherDim.Existence.HeatOperator`; the first part is
`Chemotaxis.HigherDim.Existence.HeatOperatorGraph`. -/

open MeasureTheory Set Filter Topology Laplacian
open scoped BigOperators

noncomputable section

namespace Chemotaxis.HigherDim.Existence

variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}

attribute [local instance 2000] ho_jets_normedGroup ho_jets_seminormedGroup ho_jets_normedSpace
  ho_jets_t2 ho_graph_addGroup ho_graph_module ho_graph_normedGroup ho_graph_seminormedGroup
  ho_graph_normedSpace ho_graph_continuousAdd ho_graph_continuousSMul ho_graph_normSMul
  ho_graph_continuousENorm

/-- The concrete supremum controls every value on the closure. -/
private lemma ho_point_le {Y : Type*} [NormedAddCommGroup Y]
    {g : E n → Y} (hg : ValuesBounded Ω g) {x : E n} (hx : x ∈ closure Ω) :
    ‖g x‖ ≤ supNorm Ω g :=
  le_csSup hg (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩)

/-- The norm of a bundled trace is its concrete supremum. -/
private lemma ho_trace_norm {Y : Type*} [NormedAddCommGroup Y]
    {g : E n → Y} (hg : ValuesBounded Ω g)
    (a : BoundedContinuousFunction (↥(closure Ω)) Y)
    (he : ∀ x : ↥(closure Ω), a x = g x) :
    supNorm Ω g = ‖a‖ := by
  apply le_antisymm
  · apply csSup_le ⟨0, Set.mem_insert 0 _⟩
    intro r hr
    rcases Set.mem_insert_iff.mp hr with h | ⟨x, hx, h⟩
    · rw [h]
      exact norm_nonneg _
    · rw [h, ← he ⟨x, hx⟩]
      exact BoundedContinuousFunction.norm_coe_le_norm a _
  · apply (BoundedContinuousFunction.norm_le (ho_sup_nonneg g)).2
    intro x
    rw [he x]
    exact ho_point_le hg x.2

/-- The three component norms sum to the concrete second-order norm. -/
private lemma ho_graph_norm_sum {a : ho_Jets Ω} (ha : ho_good φ a) :
    c2Norm Ω (ambient Ω a.1) = ‖a.1‖ + ‖a.2.1‖ + ‖a.2.2‖ := by
  unfold c2Norm c1Norm
  rw [(supNorm_ambient Ω a.1).2,
    ho_trace_norm ha.1.2.2.1 a.2.1 ha.2.2.1,
    ho_trace_norm ha.1.2.2.2 a.2.2 ha.2.2.2]

/-- The product norm is dominated by the second-order norm. -/
private lemma ho_graph_norm_le {a : ho_Jets Ω} (ha : ho_good φ a) :
    ‖a‖ ≤ c2Norm Ω (ambient Ω a.1) := by
  rw [ho_graph_norm_sum ha]
  rw [Prod.norm_def, Prod.norm_def]
  apply max_le
  · linarith only [norm_nonneg a.2.1, norm_nonneg a.2.2]
  · apply max_le
    · linarith only [norm_nonneg a.1, norm_nonneg a.2.2]
    · linarith only [norm_nonneg a.1, norm_nonneg a.2.1]

/-- The second-order norm is at most three times the product norm. -/
private lemma ho_graph_c2_le {a : ho_Jets Ω} (ha : ho_good φ a) :
    c2Norm Ω (ambient Ω a.1) ≤ 3 * ‖a‖ := by
  rw [ho_graph_norm_sum ha]
  have h1 : ‖a.1‖ ≤ ‖a‖ := norm_fst_le a
  have hrest : ‖a.2‖ ≤ ‖a‖ := norm_snd_le a
  have h2 : ‖a.2.1‖ ≤ ‖a‖ := (norm_fst_le a.2).trans hrest
  have h3 : ‖a.2.2‖ ≤ ‖a‖ := (norm_snd_le a.2).trans hrest
  linarith only [h1, h2, h3]

/-- Bundle a continuous bounded derivative trace. -/
private def ho_pack_trace {Y : Type*} [NormedAddCommGroup Y]
    (g : E n → Y) (hc : ContinuousOn g (closure Ω)) (hb : ValuesBounded Ω g) :
    BoundedContinuousFunction (↥(closure Ω)) Y :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => g x)
    (continuousOn_iff_continuous_domRestrict.mp hc) (supNorm Ω g)
    (fun x => ho_point_le hb x.2)

/-- Lift a classical Neumann function to its compatible jet triple. -/
private def ho_pack (hΩ : IsSmoothBoundedDomain Ω φ) (u : KFun Ω)
    (hu : C2Regular Ω (ambient Ω u)) (hb : NeumannBC Ω φ (ambient Ω u)) :
    ho_graph hΩ := by
  have h1 : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω u)) (closure Ω) :=
    hu.1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  have h2 : ContinuousOn (d2Within Ω (ambient Ω u)) (closure Ω) :=
    h1.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl
  refine ⟨(u, ho_pack_trace _ h1.continuousOn hu.2.2.1,
    ho_pack_trace _ h2 hu.2.2.2), ?_⟩
  exact ⟨hu, hb, fun _ => rfl, fun _ => rfl⟩

/-- The compatible triples form a closed subspace, by concrete jet completeness. -/
private lemma ho_graph_closed (hΩ : IsSmoothBoundedDomain Ω φ) :
    IsClosed (ho_graph hΩ : Set (ho_Jets Ω)) := by
  apply IsSeqClosed.isClosed
  intro u a hu ht
  let S := ho_graph hΩ
  have hC : CauchyFor (fun f g => c2Norm Ω (ambient Ω (f - g)))
      (fun j => (u j).1) := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε / 7) (by positivity)
    refine ⟨N, ?_⟩
    intro i hi j hj
    have hdiff : ho_good φ (u i - u j) := S.sub_mem (hu i) (hu j)
    have h := ho_graph_c2_le hdiff
    change c2Norm Ω (ambient Ω ((u i).1 - (u j).1)) ≤ 3 * ‖u i - u j‖ at h
    rw [← dist_eq_norm] at h
    have hd := dist_triangle (u i) a (u j)
    rw [dist_comm a (u j)] at hd
    linarith only [h, hd, hN i hi, hN j hj, hε]
  have hgood (j : ℕ) : ho_good φ (u j) := hu j
  obtain ⟨g, hg, hlim⟩ := c2_complete hΩ (fun j => (hgood j).1) hC
  have hlim1 : ConvergesFor (fun f g => c1Norm Ω (ambient Ω (f - g)))
      (fun j => (u j).1) g := by
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨N, fun j hj => ?_⟩
    have h : c1Norm Ω (ambient Ω ((u j).1 - g)) ≤
        c2Norm Ω (ambient Ω ((u j).1 - g)) :=
      le_add_of_nonneg_right (ho_sup_nonneg _)
    exact h.trans_lt (hN j hj)
  have hbc := neumann_closed_c1 hΩ
    (fun j => (c2_controls_c1 hΩ (hgood j).1).1)
    (c2_controls_c1 hΩ hg).1 (fun j => (hgood j).2.1) hlim1
  let G := ho_pack hΩ g hg hbc
  have hG : ho_good φ (G : ho_Jets Ω) := G.property
  have hGv : (G : ho_Jets Ω).1 = g := rfl
  have ht' : Tendsto u atTop (𝓝 (G : ho_Jets Ω)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨N, fun j hj => ?_⟩
    have hd : ho_good φ (u j - (G : ho_Jets Ω)) :=
      S.sub_mem (hu j) G.property
    have h := ho_graph_norm_le hd
    change ‖u j - (G : ho_Jets Ω)‖ ≤
      c2Norm Ω (ambient Ω ((u j).1 - (G : ho_Jets Ω).1)) at h
    rw [hGv] at h
    rw [dist_eq_norm]
    exact h.trans_lt (hN j hj)
  have he : a = (G : ho_Jets Ω) := tendsto_nhds_unique ht ht'
  rw [he]
  exact G.property

/-- Projection of a compatible jet triple to its values. -/
private def ho_value (hΩ : IsSmoothBoundedDomain Ω φ) :
    ho_graph hΩ →L[ℝ] KFun Ω :=
  (ContinuousLinearMap.fst ℝ (KFun Ω) (ho_First Ω × ho_Second Ω)).comp
    (ho_graph hΩ).subtypeL

/-- The value projection is injective on compatible jet triples. -/
private lemma ho_value_injective (hΩ : IsSmoothBoundedDomain Ω φ) :
    Function.Injective (ho_value hΩ) := by
  intro a b hab
  have ha : ho_good φ (a : ho_Jets Ω) := a.property
  have hb : ho_good φ (b : ho_Jets Ω) := b.property
  change (a : ho_Jets Ω).1 = (b : ho_Jets Ω).1 at hab
  apply Subtype.ext
  apply Prod.ext hab
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    intro x
    rw [ha.2.2.1 x, hb.2.2.1 x, hab]
  · apply BoundedContinuousFunction.ext
    intro x
    rw [ha.2.2.2 x, hb.2.2.2 x, hab]

/-- Product-norm control of the value difference in the stronger norm. -/
private lemma ho_lift_norm_le (hΩ : IsSmoothBoundedDomain Ω φ) (a : ho_graph hΩ) :
    ‖a‖ ≤ c2Norm Ω (ambient Ω (ho_value hΩ a)) :=
  ho_graph_norm_le (a := (a : ho_Jets Ω)) a.property

/-- Control in the concrete second-order norm by the Banach jet norm. -/
private lemma ho_lift_c2_le (hΩ : IsSmoothBoundedDomain Ω φ) (a : ho_graph hΩ) :
    c2Norm Ω (ambient Ω (ho_value hΩ a)) ≤ 3 * ‖a‖ :=
  ho_graph_c2_le (a := (a : ho_Jets Ω)) a.property

/-- The approximate family lifted to the Neumann jet subspace at positive times. -/
private def ho_Zjet (hΩ : IsSmoothBoundedDomain Ω φ) (D : ParametrixData Ω φ)
    (r : ℝ) (f : KFun Ω) : ho_graph hΩ :=
  if hr : 0 < r then
    ho_pack hΩ (D.Z r f) ((D.bounds.Z_classical f).1 r hr) (D.bounds.Z_neumann r hr f)
  else 0

/-- The lifted approximate operator has its original value projection. -/
private lemma ho_Zjet_value (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) {r : ℝ} (hr : 0 < r) (f : KFun Ω) :
    ho_value hΩ (ho_Zjet hΩ D r f) = D.Z r f := by
  (rw [ho_Zjet, dif_pos hr]; rfl)

/-- The approximate jet operator is bounded on every compact positive-time interval. -/
private lemma ho_Zjet_difference (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) {r : ℝ} (hr : r ∈ Ioc 0 D.T) (f g : KFun Ω) :
    ‖ho_Zjet hΩ D r f - ho_Zjet hΩ D r g‖ ≤ D.CZ * r ^ (-1 : ℝ) * ‖f - g‖ := by
  have h := ho_lift_norm_le hΩ (ho_Zjet hΩ D r f - ho_Zjet hΩ D r g)
  rw [(ho_value hΩ).map_sub, ho_Zjet_value hΩ D hr.1, ho_Zjet_value hΩ D hr.1,
    ← (D.Z r).map_sub f g] at h
  have hb := D.bounds.Z_second r hr (f - g)
  exact h.trans ((le_add_of_nonneg_right (norm_nonneg _)).trans hb)

/-- Fixed-input continuity in the jet space follows from the given C² continuity. -/
private lemma ho_Zjet_continuous (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) (f : KFun Ω) :
    ContinuousOn (fun r => ho_Zjet hΩ D r f) (Ioi 0) := by
  intro r hr
  change Tendsto (fun s => ho_Zjet hΩ D s f) (𝓝[Ioi 0] r)
    (𝓝 (ho_Zjet hΩ D r f))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (g := fun s => c2Norm Ω (ambient Ω (D.Z s f - D.Z r f)))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have h := ho_lift_norm_le hΩ (ho_Zjet hΩ D s f - ho_Zjet hΩ D r f)
    simpa only [(ho_value hΩ).map_sub, ho_Zjet_value hΩ D hs,
      ho_Zjet_value hΩ D hr] using h
  · exact (D.bounds.Z_classical f).2 r hr

/-- Time and input may vary simultaneously away from zero. -/
private lemma ho_Zjet_moving {X : Type*} [TopologicalSpace X]
    (hΩ : IsSmoothBoundedDomain Ω φ) (D : ParametrixData Ω φ)
    {S : Set X} {a : X} {r : X → ℝ} {u : X → KFun Ω}
    (hr : ContinuousWithinAt r S a) (hu : ContinuousWithinAt u S a)
    (ha : r a ∈ Ioc 0 D.T) (hm : ∀ᶠ v in 𝓝[S] a, r v ∈ Ioc 0 D.T) :
    ContinuousWithinAt (fun v => ho_Zjet hΩ D (r v) (u v)) S a := by
  have hc : ContinuousAt (fun s => ho_Zjet hΩ D s (u a)) (r a) :=
    ((ho_Zjet_continuous hΩ D (u a)) (r a) ha.1).continuousAt (Ioi_mem_nhds ha.1)
  have hfix : Tendsto (fun v => ho_Zjet hΩ D (r v) (u a))
      (𝓝[S] a) (𝓝 (ho_Zjet hΩ D (r a) (u a))) := hc.tendsto.comp hr
  have hsmall : Tendsto (fun v => ‖u v - u a‖) (𝓝[S] a) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hu
  have hcoef : ContinuousWithinAt (fun v => D.CZ * r v ^ (-1 : ℝ)) S a :=
    continuousWithinAt_const.mul (hr.rpow_const (Or.inl ha.1.ne'))
  have hb : Tendsto (fun v => D.CZ * r v ^ (-1 : ℝ) * ‖u v - u a‖)
      (𝓝[S] a) (𝓝 0) := by
    simpa only [mul_zero] using hcoef.tendsto.mul hsmall
  have hdiff : Tendsto
      (fun v => ho_Zjet hΩ D (r v) (u v) - ho_Zjet hΩ D (r v) (u a))
      (𝓝[S] a) (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    simp only [sub_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [hm] with v hv
      exact ho_Zjet_difference hΩ D hv (u v) (u a)
    · exact hb
  have hsum := hdiff.add hfix
  rw [zero_add] at hsum
  have hsimpa := hsum
  simp only [sub_add_cancel] at hsimpa ⊢; exact hsimpa

/-- The lift commutes with real scaling of the input. -/
private lemma ho_Zjet_smul (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) {r : ℝ} (hr : 0 < r) (c : ℝ) (f : KFun Ω) :
    ho_Zjet hΩ D r (c • f) = c • ho_Zjet hΩ D r f := by
  apply ho_value_injective hΩ
  rw [map_smul, ho_Zjet_value hΩ D hr, ho_Zjet_value hΩ D hr, map_smul]

/-- The mixed beta bound holds in the full jet space for unit inputs. -/
private lemma ho_jet_unit_bound (hΩ : IsSmoothBoundedDomain Ω φ) (D : ParametrixData Ω φ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ r ∈ Ioc 0 (correctionTime D.T D.CR),
      ∀ s ∈ Ioc 0 (correctionTime D.T D.CR), ∀ f : KFun Ω, ‖f‖ ≤ 1 →
        ‖ho_Zjet hΩ D r (volterraQ D.R s f)‖ ≤
          M * (r ^ (-(3 / 4 : ℝ)) * s ^ (-(3 / 4 : ℝ))) := by
  obtain ⟨_, hτT, _⟩ := correctionTime_spec D.bounds.time_pos D.bounds.CR_nonneg
  obtain ⟨C, hC, hZ⟩ := D.bounds.Z_holder (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨K, hK, hQ⟩ := volterraQ_holder D (θ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨C * K, mul_nonneg hC hK, ?_⟩
  intro r hr s hs f hf
  obtain ⟨hfin, hQb⟩ := hQ s hs
  have h := ho_lift_norm_le hΩ (ho_Zjet hΩ D r (volterraQ D.R s f))
  rw [ho_Zjet_value hΩ D hr.1] at h
  have hz := hZ r ⟨hr.1, hr.2.trans hτT⟩ (volterraQ D.R s f) (hfin.1 f)
  have he₁ : -1 + (1 / 2 : ℝ) / 2 = -(3 / 4 : ℝ) := by norm_num
  have he₂ : -(1 + (1 / 2 : ℝ)) / 2 = -(3 / 4 : ℝ) := by norm_num
  rw [he₁] at hz
  rw [he₂] at hQb
  calc
    _ ≤ c2Norm Ω (ambient Ω (D.Z r (volterraQ D.R s f))) := h
    _ ≤ c2Norm Ω (ambient Ω (D.Z r (volterraQ D.R s f))) +
        ‖D.Zd r (volterraQ D.R s f)‖ := le_add_of_nonneg_right (norm_nonneg _)
    _ ≤ C * r ^ (-(3 / 4 : ℝ)) *
        holderNorm Ω (1 / 2) (ambient Ω (volterraQ D.R s f)) := hz
    _ ≤ C * r ^ (-(3 / 4 : ℝ)) * (K * s ^ (-(3 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left ((ho_holder_unit hfin hf).trans hQb)
        (mul_nonneg hC (Real.rpow_nonneg hr.1.le _))
    _ = _ := by ring

/-- Scaling the input gives a mixed beta bound for arbitrary fixed data. -/
private lemma ho_jet_bound (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) (f : KFun Ω) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ r ∈ Ioc 0 (correctionTime D.T D.CR),
      ∀ s ∈ Ioc 0 (correctionTime D.T D.CR),
        ‖ho_Zjet hΩ D r (volterraQ D.R s f)‖ ≤
          M * (r ^ (-(3 / 4 : ℝ)) * s ^ (-(3 / 4 : ℝ))) := by
  obtain ⟨M, hM, hm⟩ := ho_jet_unit_bound hΩ D
  let c := ‖f‖ + 1
  have hc : 0 < c := by dsimp only [c]; positivity
  let g := c⁻¹ • f
  have hg : ‖g‖ ≤ 1 := by
    dsimp only [g]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), ← div_eq_inv_mul]
    exact (div_le_one hc).2 (by dsimp only [c]; linarith)
  have hfg : c • g = f := by
    dsimp only [g]
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  refine ⟨c * M, mul_nonneg hc.le hM, ?_⟩
  intro r hr s hs
  have he : ho_Zjet hΩ D r (volterraQ D.R s f) =
      c • ho_Zjet hΩ D r (volterraQ D.R s g) := by
    rw [← ho_Zjet_smul hΩ D hr.1, ← map_smul, hfg]
  rw [he, norm_smul, Real.norm_of_nonneg hc.le]
  exact (mul_le_mul_of_nonneg_left (hm r hr s hs g hg) hc.le).trans_eq (by ring)

/-- Both time arguments of the correction belong to the construction interval. -/
private lemma ho_jet_times (D : ParametrixData Ω φ)
    {t : ℝ} (ht : t ∈ Ioc 0 (correctionTime D.T D.CR))
    {s : ℝ} (hs : s ∈ Ioo 0 t) :
    t - s ∈ Ioc 0 (correctionTime D.T D.CR) ∧
      s ∈ Ioc 0 (correctionTime D.T D.CR) :=
  ⟨⟨sub_pos.mpr hs.2, (sub_le_self t hs.1.le).trans ht.2⟩,
    ⟨hs.1, hs.2.le.trans ht.2⟩⟩

/-- Continuity of the lifted correction integrand along either time parameter. -/
private lemma ho_jet_integrand_cont {X : Type*} [TopologicalSpace X]
    (hΩ : IsSmoothBoundedDomain Ω φ) (D : ParametrixData Ω φ) (f : KFun Ω)
    {S : Set X} {r s : X → ℝ} (hr : ContinuousOn r S) (hs : ContinuousOn s S)
    (hm : ∀ x ∈ S, r x ∈ Ioc 0 (correctionTime D.T D.CR) ∧
      s x ∈ Ioc 0 (correctionTime D.T D.CR)) :
    ContinuousOn (fun x => ho_Zjet hΩ D (r x) (volterraQ D.R (s x) f)) S := by
  obtain ⟨_, _, hQ, _⟩ := ho_Q_data D
  obtain ⟨_, hτT, _⟩ := correctionTime_spec D.bounds.time_pos D.bounds.CR_nonneg
  have hQc : ContinuousOn (fun x => volterraQ D.R (s x) f) S :=
    (hQ.comp' hs (fun x hx => (hm x hx).2)).clm_apply continuousOn_const
  intro a ha
  apply ho_Zjet_moving hΩ D (hr a ha) (hQc a ha)
  · exact ⟨(hm a ha).1.1, (hm a ha).1.2.trans hτT⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact ⟨(hm x hx).1.1, (hm x hx).1.2.trans hτT⟩

/-- The correction integrand is Bochner integrable in the compatible jet space. -/
private lemma ho_jet_integrable (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) (f : KFun Ω) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) :
    IntegrableOn (fun s => ho_Zjet hΩ D (t - s) (volterraQ D.R s f)) (Ioo 0 t) := by
  obtain ⟨M, _, hm⟩ := ho_jet_bound hΩ D f
  have hc : ContinuousOn (fun s => ho_Zjet hΩ D (t - s) (volterraQ D.R s f))
      (Ioo 0 t) :=
    ho_jet_integrand_cont hΩ D f (continuous_const.sub continuous_id).continuousOn
      continuousOn_id (fun _ hs => ho_jet_times D ht hs)
  have hi := (singularBeta_scaling (p := 3 / 4) (q := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht.1).1.const_mul M
  let : SecondCountableTopologyEither ℝ (ho_graph hΩ) :=
    ⟨Or.inl (inferInstance : SecondCountableTopology ℝ)⟩
  exact hi.mono' (hc.aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
      hm _ (ho_jet_times D ht hs).1 _ (ho_jet_times D ht hs).2)

/-- The correction obtained by integrating all three compatible traces at once. -/
private def ho_convJet (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) (t : ℝ) (f : KFun Ω) : ho_graph hΩ :=
  ∫ s in Ioo 0 t, ho_Zjet hΩ D (t - s) (volterraQ D.R s f)

/-- The original operator-valued correction has a norm-integrable integrand. -/
private lemma ho_ZQ_integrable (D : ParametrixData Ω φ) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) :
    IntegrableOn (fun s => (D.Z (t - s)).comp (volterraQ D.R s)) (Ioo 0 t) := by
  let τ := correctionTime D.T D.CR
  obtain ⟨hτ, hτT, _⟩ := correctionTime_spec D.bounds.time_pos D.bounds.CR_nonneg
  obtain ⟨B, hB, hQc, hQb⟩ := ho_Q_data D
  have hZb (u : ℝ) (hu : u ∈ Ioc 0 τ) : ‖D.Z u‖ ≤ D.CZ * u ^ (-(0 : ℝ)) := by
    simpa only [neg_zero, Real.rpow_zero, mul_one] using
      D.bounds.Z_bound u ⟨hu.1, hu.2.trans hτT⟩
  exact (opConvolution_integrable_bound (p := 0) (q := 1 / 2)
    hτ D.bounds.CZ_nonneg hB (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (D.bounds.Z_continuous.mono (fun _ hu => hu.1)) hQc hZb hQb t ht).1

/-- Projection of the integrated jets gives exactly the prescribed value correction. -/
private lemma ho_convJet_value (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) (f : KFun Ω) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) :
    ho_value hΩ (ho_convJet hΩ D t f) = opConvolution D.Z (volterraQ D.R) t f := by
  let : CompleteSpace (ho_graph hΩ) := (ho_graph_closed hΩ).completeSpace_coe
  let L : (KFun Ω →L[ℝ] KFun Ω) →L[ℝ] KFun Ω :=
    ContinuousLinearMap.apply ℝ (KFun Ω) f
  calc
    _ = ∫ s in Ioo 0 t, ho_value hΩ (ho_Zjet hΩ D (t - s) (volterraQ D.R s f)) :=
      ((ho_value hΩ).integral_comp_comm (ho_jet_integrable hΩ D f ht)).symm
    _ = ∫ s in Ioo 0 t, L ((D.Z (t - s)).comp (volterraQ D.R s)) := by
      apply integral_congr_ae
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
      exact ho_Zjet_value hΩ D (sub_pos.mpr hs.2) _
    _ = _ := L.integral_comp_comm (ho_ZQ_integrable D ht)

/-- The trace of a second jet, as a continuous linear scalar evaluation. -/
private def ho_traceLap (x : ↥(closure Ω)) : ho_Jets Ω →L[ℝ] ℝ :=
  ∑ i : Fin n,
    ((ContinuousLinearMap.apply ℝ ℝ (basisVector i)).comp
      (ContinuousLinearMap.apply ℝ (E n →L[ℝ] ℝ) (basisVector i))).comp
      ((BoundedContinuousFunction.evalCLM ℝ x).comp
        ((ContinuousLinearMap.snd ℝ (ho_First Ω) (ho_Second Ω)).comp
          (ContinuousLinearMap.snd ℝ (KFun Ω) (ho_First Ω × ho_Second Ω))))

/-- The Laplacian projection restricted to compatible Neumann jets. -/
private def ho_lapEval (hΩ : IsSmoothBoundedDomain Ω φ) (x : ↥(closure Ω)) :
    ho_graph hΩ →L[ℝ] ℝ :=
  (ho_traceLap x).comp (ho_graph hΩ).subtypeL

/-- The Laplacian projection agrees with the audited within-Laplacian. -/
private lemma ho_lapEval_eq (hΩ : IsSmoothBoundedDomain Ω φ)
    (x : ↥(closure Ω)) (a : ho_graph hΩ) :
    ho_lapEval hΩ x a = heatLaplacian Ω (ambient Ω (ho_value hΩ a)) x := by
  have ha : ho_good φ (a : ho_Jets Ω) := a.property
  have hval : ho_value hΩ a = (a : ho_Jets Ω).1 := rfl
  rw [hval]
  unfold ho_lapEval ho_traceLap heatLaplacian
  simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply,
    ContinuousLinearMap.apply_apply, Submodule.subtypeL_apply]
  change (∑ i : Fin n, ((a : ho_Jets Ω).2.2 x) (basisVector i) (basisVector i)) = _
  (rw [ha.2.2.2 x]; rfl)

/-- The actual approximate residual is the difference between the time derivative
and the Laplacian projection. -/
private lemma ho_Zjet_lap (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) (x : ↥(closure Ω)) {r : ℝ}
    (hr : 0 < r) (f : KFun Ω) :
    ho_lapEval hΩ x (ho_Zjet hΩ D r f) = D.Zd r f x - D.R r f x := by
  rw [ho_lapEval_eq, ho_Zjet_value hΩ D hr]
  have h := D.bounds.residual r hr f x.1 x.2
  rw [ambient_apply _ x.2, ambient_apply _ x.2] at h
  linarith only [h]

/-- The residual convolution is integrable by the Volterra construction. -/
private lemma ho_RQ_data (D : ParametrixData Ω φ) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) :
    IntegrableOn (fun s => (D.R (t - s)).comp (volterraQ D.R s)) (Ioo 0 t) ∧
      volterraQ D.R t = -D.R t - opConvolution D.R (volterraQ D.R) t := by
  obtain ⟨hτ, hτT, hsmall⟩ := correctionTime_spec D.bounds.time_pos D.bounds.CR_nonneg
  have h := volterraQ_spec hτ D.bounds.CR_nonneg
    (D.bounds.R_continuous.mono (fun _ hs => hs.1))
    (fun s hs => D.bounds.R_bound s ⟨hs.1, hs.2.trans hτT⟩) hsmall
  exact (h.2 t ht).2

/-- Integrating the approximate residual identity computes the Laplacian
of the compatible correction. -/
private lemma ho_convJet_lap (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) (f : KFun Ω) (x : ↥(closure Ω)) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) :
    ho_lapEval hΩ x (ho_convJet hΩ D t f) =
      opConvolution D.Zd (volterraQ D.R) t f x -
        opConvolution D.R (volterraQ D.R) t f x := by
  let : CompleteSpace (ho_graph hΩ) := (ho_graph_closed hΩ).completeSpace_coe
  let L : (KFun Ω →L[ℝ] KFun Ω) →L[ℝ] ℝ :=
    (BoundedContinuousFunction.evalCLM ℝ x).comp
      (ContinuousLinearMap.apply ℝ (KFun Ω) f)
  have hiZ := (correction_second_derivative_integrable D (θ := 1 / 2)
    (by norm_num) (by norm_num) t ht).2
  have hiR := (ho_RQ_data D ht).1
  calc
    _ = ∫ s in Ioo 0 t, ho_lapEval hΩ x
        (ho_Zjet hΩ D (t - s) (volterraQ D.R s f)) :=
      ((ho_lapEval hΩ x).integral_comp_comm (ho_jet_integrable hΩ D f ht)).symm
    _ = ∫ s in Ioo 0 t, L ((D.Zd (t - s)).comp (volterraQ D.R s)) -
        L ((D.R (t - s)).comp (volterraQ D.R s)) := by
      apply integral_congr_ae
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
      exact ho_Zjet_lap hΩ D x (sub_pos.mpr hs.2) _
    _ = _ := by
      (rw [integral_sub (L.integrable_comp hiZ) (L.integrable_comp hiR),
        L.integral_comp_comm hiZ, L.integral_comp_comm hiR]; rfl)

/-- Time rescaling puts both singular factors on the fixed unit interval. -/
private lemma ho_rescaled_times (D : ParametrixData Ω φ)
    {t s : ℝ} (ht : t ∈ Ioc 0 (correctionTime D.T D.CR))
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    t - t * s ∈ Ioc 0 (correctionTime D.T D.CR) ∧
      t * s ∈ Ioc 0 (correctionTime D.T D.CR) := by
  apply ho_jet_times D ht
  exact ⟨mul_pos ht.1 hs.1, by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hs.2 ht.1⟩

/-- The rescaled jet integrand has a fixed integrable majorant. -/
private lemma ho_rescaled_jet_bound (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) (f : KFun Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
      ∀ s ∈ Ioo (0 : ℝ) 1,
        ‖t ^ (3 / 2 : ℝ) • ho_Zjet hΩ D (t - t * s) (volterraQ D.R (t * s) f)‖ ≤
          M * ((1 - s) ^ (-(3 / 4 : ℝ)) * s ^ (-(3 / 4 : ℝ))) := by
  obtain ⟨M, hM, hm⟩ := ho_jet_bound hΩ D f
  refine ⟨M, hM, ?_⟩
  intro t ht s hs
  have h := ho_rescaled_times D ht hs
  have he : t - t * s = t * (1 - s) := by ring
  have he' : t ^ (3 / 2 : ℝ) * t ^ (-(3 / 4 : ℝ)) *
      t ^ (-(3 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add ht.1, ← Real.rpow_add ht.1]
    have hp : (3 / 2 : ℝ) + -(3 / 4 : ℝ) + -(3 / 4 : ℝ) = 0 := by norm_num
    rw [hp, Real.rpow_zero]
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  calc
    _ ≤ t ^ (3 / 2 : ℝ) * (M * ((t - t * s) ^ (-(3 / 4 : ℝ)) *
        (t * s) ^ (-(3 / 4 : ℝ)))) :=
      mul_le_mul_of_nonneg_left (hm _ h.1 _ h.2) (Real.rpow_nonneg ht.1.le _)
    _ = _ := by
      rw [he, Real.mul_rpow ht.1.le (sub_nonneg.mpr hs.2.le),
        Real.mul_rpow ht.1.le hs.1.le]
      calc
        _ = (t ^ (3 / 2 : ℝ) * t ^ (-(3 / 4 : ℝ)) *
            t ^ (-(3 / 4 : ℝ))) *
              (M * ((1 - s) ^ (-(3 / 4 : ℝ)) * s ^ (-(3 / 4 : ℝ)))) := by ring
        _ = _ := by rw [he', one_mul]

/-- Rescale a vector-valued integral on a positive time interval to the unit interval. -/
private lemma ho_integral_rescale {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] (g : ℝ → Y) {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioo 0 t, g s) =
      t ^ (-(1 / 2 : ℝ)) • (∫ s in Ioo (0 : ℝ) 1, t ^ (3 / 2 : ℝ) • g (t * s)) := by
  have he : (∫ s in Ioo 0 t, g s) = t • (∫ s in Ioo (0 : ℝ) 1, g (t * s)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simpa only [mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) g t).symm
  rw [he, integral_smul, smul_smul, ← Real.rpow_add ht]
  have hpow : -(1 / 2 : ℝ) + 3 / 2 = 1 := by norm_num
  rw [hpow, Real.rpow_one]

/-- Dominated convergence gives positive-time continuity of the integrated jets. -/
private lemma ho_convJet_continuous (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) (f : KFun Ω) :
    ContinuousOn (fun t => ho_convJet hΩ D t f) (Ioc 0 (correctionTime D.T D.CR)) := by
  let τ := correctionTime D.T D.CR
  let : CompleteSpace (ho_graph hΩ) := (ho_graph_closed hΩ).completeSpace_coe
  let F (t s : ℝ) := t ^ (3 / 2 : ℝ) •
    ho_Zjet hΩ D (t - t * s) (volterraQ D.R (t * s) f)
  obtain ⟨M, _, hm⟩ := ho_rescaled_jet_bound hΩ D f
  have hc (t : ℝ) (ht : t ∈ Ioc 0 τ) : ContinuousOn (F t) (Ioo 0 1) := by
    refine ContinuousOn.const_smul (M := ℝ) ?_ _
    exact ho_jet_integrand_cont hΩ D f (by fun_prop) (by fun_prop)
      (fun _ hs => ho_rescaled_times D ht hs)
  have htc (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ContinuousOn (fun t => F t s) (Ioc 0 τ) := by
    apply (Real.continuous_rpow_const (by norm_num : 0 ≤ (3 / 2 : ℝ))).continuousOn.smul
    exact ho_jet_integrand_cont hΩ D f (by fun_prop) (by fun_prop)
      (fun _ ht => ho_rescaled_times D ht hs)
  have hi := (singularBeta_scaling (p := 3 / 4) (q := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one).1.const_mul M
  let : SecondCountableTopologyEither ℝ (ho_graph hΩ) :=
    ⟨Or.inl (inferInstance : SecondCountableTopology ℝ)⟩
  have hcont : ContinuousOn (fun t => ∫ s in Ioo (0 : ℝ) 1, F t s) (Ioc 0 τ) :=
    continuousOn_of_dominated
      (fun t ht => (hc t ht).aestronglyMeasurable measurableSet_Ioo)
      (fun t ht => ae_restrict_of_forall_mem measurableSet_Ioo (hm t ht))
      hi (ae_restrict_of_forall_mem measurableSet_Ioo htc)
  have hp : ContinuousOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc 0 τ) :=
    continuous_id.continuousOn.rpow_const (fun _ ht => Or.inl ht.1.ne')
  apply (hp.smul hcont).congr
  intro t ht
  let g : ℝ → ho_graph hΩ := fun s => ho_Zjet hΩ D (t - s) (volterraQ D.R s f)
  change (∫ s in Ioo 0 t, g s) =
    t ^ (-(1 / 2 : ℝ)) • (∫ s in Ioo (0 : ℝ) 1, t ^ (3 / 2 : ℝ) • g (t * s))
  exact ho_integral_rescale g ht.1

/-- Lift the entire corrected value family to the compatible Neumann jets. -/
private def ho_heatJet (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) (t : ℝ) (f : KFun Ω) : ho_graph hΩ :=
  ho_Zjet hΩ D t f + ho_convJet hΩ D t f

/-- The compatible heat jet has the desired value component. -/
private lemma ho_heatJet_value (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) (f : KFun Ω) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) :
    ho_value hΩ (ho_heatJet hΩ D t f) = correctedHeat D t f := by
  rw [ho_heatJet, map_add, ho_Zjet_value hΩ D ht.1, ho_convJet_value hΩ D f ht,
    correctedHeat, if_neg ht.1.ne', _root_.add_apply]

/-- The corrected heat jets are continuous at all positive construction times. -/
private lemma ho_heatJet_continuous (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) (f : KFun Ω) :
    ContinuousOn (fun t => ho_heatJet hΩ D t f) (Ioc 0 (correctionTime D.T D.CR)) :=
  ((ho_Zjet_continuous hΩ D f).mono (fun _ ht => ht.1)).add
    (ho_convJet_continuous hΩ D f)

/-- Continuity of the lifted heat family gives the audited concrete C² predicate. -/
private lemma ho_heatJet_classical (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) (f : KFun Ω) :
    C2TimeContinuous Ω (Ioc 0 (correctionTime D.T D.CR))
      (fun t => correctedHeat D t f) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    change C2Regular Ω (ambient Ω (correctedHeat D t f))
    rw [← ho_heatJet_value hΩ D f ht]
    have h : ho_good φ ((ho_heatJet hΩ D t f : ho_graph hΩ) : ho_Jets Ω) :=
      (ho_heatJet hΩ D t f).property
    exact h.1
  · intro t ht
    have hlim : Tendsto (fun s => ‖ho_heatJet hΩ D s f - ho_heatJet hΩ D t f‖)
        (𝓝[Ioc 0 (correctionTime D.T D.CR)] t) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (ho_heatJet_continuous hΩ D f t ht)
    refine squeeze_zero' (g := fun s => 3 * ‖ho_heatJet hΩ D s f - ho_heatJet hΩ D t f‖)
      (Eventually.of_forall fun _ => ho_c2_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have h := ho_lift_c2_le hΩ (ho_heatJet hΩ D s f - ho_heatJet hΩ D t f)
      simpa only [(ho_value hΩ).map_sub, ho_heatJet_value hΩ D f hs,
        ho_heatJet_value hΩ D f ht] using h
    · have hc : Tendsto (fun _ : ℝ => (3 : ℝ))
          (𝓝[Ioc 0 (correctionTime D.T D.CR)] t) (𝓝 3) := tendsto_const_nhds
      simpa only [mul_zero] using hc.mul hlim

/-- P13: the corrected family is classical at positive times and has the
stated actual derivative, including a one-sided derivative at the local endpoint. -/
theorem correctedHeat_classical
    (_hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) :
    (∀ f, C2TimeContinuous Ω (Ioc 0 (correctionTime D.T D.CR))
      (fun t => correctedHeat D t f)) ∧
    ContinuousOn (correctedHeatDerivative D) (Ioc 0 (correctionTime D.T D.CR)) ∧
    ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
      HasDerivWithinAt (correctedHeat D) (correctedHeatDerivative D t)
        (Icc 0 (correctionTime D.T D.CR)) t := by
  let τ := correctionTime D.T D.CR
  refine ⟨fun f => ho_heatJet_classical hΩ D f, ?_, ?_⟩
  · obtain ⟨_, _, hQ, _⟩ := ho_Q_data D
    exact ((D.bounds.Zd_continuous.mono (fun _ ht => ht.1)).add hQ).add
      (ho_mixed_continuous D)
  · intro t ht
    have hZ : HasDerivWithinAt D.Z (D.Zd t) (Icc 0 τ) t :=
      (D.bounds.Z_hasDeriv t ht.1).hasDerivWithinAt
    have hd : HasDerivWithinAt
        (fun s => D.Z s + opConvolution D.Z (volterraQ D.R) s)
        (correctedHeatDerivative D t) (Icc 0 τ) t := by
      have hsimpa := hZ.add (correction_hasDerivWithinAt D t ht)
      simp only [correctedHeatDerivative, add_assoc] at hsimpa ⊢; exact hsimpa
    apply hd.congr_of_eventuallyEq
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht.1)] with s hs
      rw [correctedHeat, if_neg hs.ne']
    · rw [correctedHeat, if_neg ht.1.ne']

/-- P13: cancellation of the actual residual gives the heat equation and
the homogeneous Neumann condition. -/
theorem correctedHeat_equation
    (_hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) :
    ∀ t ∈ Ioc 0 (correctionTime D.T D.CR), ∀ f,
      NeumannBC Ω φ (ambient Ω (correctedHeat D t f)) ∧
      ∀ x ∈ closure Ω,
        ambient Ω (correctedHeatDerivative D t f) x =
          heatLaplacian Ω (ambient Ω (correctedHeat D t f)) x := by
  intro t ht f
  have hval := ho_heatJet_value hΩ D f ht
  have h : ho_good φ ((ho_heatJet hΩ D t f : ho_graph hΩ) : ho_Jets Ω) :=
    (ho_heatJet hΩ D t f).property
  refine ⟨?_, ?_⟩
  · rw [← hval]
    exact h.2.1
  · intro x hx
    let y : ↥(closure Ω) := ⟨x, hx⟩
    have hlap : ho_lapEval hΩ y (ho_heatJet hΩ D t f) =
        heatLaplacian Ω (ambient Ω (correctedHeat D t f)) x := by
      rw [ho_lapEval_eq, hval]
    have hsum := ho_Zjet_lap hΩ D y ht.1 f
    have hconv := ho_convJet_lap hΩ D f y ht
    have hQ := congrArg (fun A : KFun Ω →L[ℝ] KFun Ω => A f y)
      (ho_RQ_data D ht).2
    have hQ' : volterraQ D.R t f y = -D.R t f y - opConvolution D.R (volterraQ D.R) t f y := by
      simpa only [_root_.sub_apply, _root_.neg_apply,
        BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_neg,
        Pi.sub_apply, Pi.neg_apply] using hQ
    rw [← hlap, ho_heatJet, map_add, hsum, hconv, ambient_apply _ hx,
      correctedHeatDerivative, _root_.add_apply, _root_.add_apply]
    change D.Zd t f y + volterraQ D.R t f y + opConvolution D.Zd (volterraQ D.R) t f y =
      (D.Zd t f y - D.R t f y) +
        (opConvolution D.Zd (volterraQ D.R) t f y -
          opConvolution D.R (volterraQ D.R) t f y)
    linarith only [hQ']

/-- P13: the correction vanishes at zero, so the initial trace is strong. -/
theorem correctedHeat_initial
    (D : ParametrixData Ω φ) :
    ∀ f, Tendsto (fun t => correctedHeat D t f) (𝓝[>] 0) (𝓝 f) := by
  intro f
  let τ := correctionTime D.T D.CR
  obtain ⟨hτ, hτT, _⟩ := correctionTime_spec D.bounds.time_pos D.bounds.CR_nonneg
  obtain ⟨B, hB, hQc, hQb⟩ := ho_Q_data D
  have hZ : ∀ t ∈ Ioc 0 τ, ‖D.Z t‖ ≤ D.CZ * t ^ (-(0 : ℝ)) := by
    intro t ht
    simpa only [neg_zero, Real.rpow_zero, mul_one] using
      D.bounds.Z_bound t ⟨ht.1, ht.2.trans hτT⟩
  have hconv := opConvolution_tendsto_zero
    (A := D.Z) (B := volterraQ D.R) (T := τ) (p := 0) (q := 1 / 2)
    hτ D.bounds.CZ_nonneg hB (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (D.bounds.Z_continuous.mono (fun _ ht => ht.1)) hQc hZ hQb
  let L : (KFun Ω →L[ℝ] KFun Ω) →L[ℝ] KFun Ω :=
    ContinuousLinearMap.apply ℝ (KFun Ω) f
  have hlim : Tendsto (fun t => opConvolution D.Z (volterraQ D.R) t f)
      (𝓝[>] 0) (𝓝 0) := by
    have hsimpa := (L.continuous.continuousAt.tendsto.comp hconv)
    simp only [Function.comp_def, map_zero] at hsimpa ⊢; exact hsimpa
  have hsum := (D.bounds.Z_initial f).add hlim
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  rw [correctedHeat, if_neg ht0.ne', _root_.add_apply]

/-- Evaluation of a value-space path is jointly continuous on the closure. -/
private lemma ho_joint_continuous {I : Set ℝ} {U : ℝ → KFun Ω}
    (hU : ContinuousOn U I) :
    ContinuousOn (fun q : ℝ × E n => ambient Ω (U q.1) q.2)
      (I ×ˢ closure Ω) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let X := ↥(I ×ˢ closure Ω)
  have ht : Continuous (fun q : X => (⟨q.val.1, q.property.1⟩ : ↥I)) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hx : Continuous (fun q : X => (⟨q.val.2, q.property.2⟩ : ↥(closure Ω))) :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have htime : Continuous (fun q : X => U q.val.1) := hU.domRestrict.comp ht
  change Continuous (fun q : X => ambient Ω (U q.val.1) q.val.2)
  have he : (fun q : X => ambient Ω (U q.val.1) q.val.2) =
      (fun q : X => U q.val.1 ⟨q.val.2, q.property.2⟩) :=
    funext fun q => ambient_apply (U q.val.1) q.property.2
  rw [he]
  exact htime.eval hx

/-- Bounded linear evaluation transports a Banach-space time derivative. -/
private lemma ho_eval_deriv {U : ℝ → KFun Ω} {v : KFun Ω} {t : ℝ}
    (h : HasDerivAt U v t) {x : E n} (hx : x ∈ closure Ω) :
    HasDerivAt (fun s => ambient Ω (U s) x) (ambient Ω v x) t := by
  let L : KFun Ω →L[ℝ] ℝ :=
    BoundedContinuousFunction.evalCLM ℝ (⟨x, hx⟩ : ↥(closure Ω))
  have hd : HasDerivAt (fun s => L (U s)) (L v) t :=
    L.hasFDerivAt.comp_hasDerivAt t h
  have he : (fun s => ambient Ω (U s) x) = fun s => L (U s) :=
    funext fun s => ambient_apply (U s) hx
  rw [he, ambient_apply v hx]
  exact hd

/-- The value-space heat data give the classical comparison hypotheses.
All spatial equalities used here are on the closure or its interior. -/
private theorem ho_comparison_data (hΩ : IsSmoothBoundedDomain Ω φ)
    {T : ℝ} {U V : ℝ → KFun Ω}
    (hc : ContinuousOn U (Icc 0 T))
    (hr : ∀ t ∈ Ioo 0 T, C2Regular Ω (ambient Ω (U t)))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt U (V t) t)
    (hv : ContinuousOn V (Ioo 0 T))
    (he : ∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω,
      ambient Ω (V t) x = heatLaplacian Ω (ambient Ω (U t)) x) :
    HeatPathRegular Ω T (fun t => ambient Ω (U t)) ∧
      ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        deriv (fun s => ambient Ω (U s) x) t =
          Δ (ambient Ω (U t)) x := by
  refine ⟨⟨ho_joint_continuous hc, fun t ht => (hr t ht).1, ?_, ?_⟩, ?_⟩
  · intro t ht x hx
    exact (ho_eval_deriv (hd t ht) hx).differentiableAt
  · refine (ho_joint_continuous hv).congr ?_
    intro q hq
    exact (ho_eval_deriv (hd q.1 hq.1) hq.2).deriv
  · intro t ht x hx
    rw [(ho_eval_deriv (hd t ht) (subset_closure hx)).deriv,
      he t ht x (subset_closure hx)]
    change lapWithin Ω (ambient Ω (U t)) x = _
    exact lapWithin_eq_laplacian hΩ (hr t ht) hx

/-- The explicit initial value of the corrected family. -/
private lemma ho_corrected_zero (D : ParametrixData Ω φ) :
    correctedHeat D 0 = ContinuousLinearMap.id ℝ (KFun Ω) := by
  simp [correctedHeat]

/-- Strong continuity includes the initial corner and the local endpoint. -/
private lemma ho_corrected_continuous (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (D : ParametrixData Ω φ) (f : KFun Ω) :
    ContinuousOn (fun t => correctedHeat D t f) (Icc 0 (correctionTime D.T D.CR)) := by
  let τ := correctionTime D.T D.CR
  intro t ht
  rcases eq_or_lt_of_le ht.1 with he | hp
  · subst t
    apply _root_.continuousWithinAt_sdiff_self.mp
    have hsub : Icc (0 : ℝ) τ \ {0} ⊆ Ioi 0 := by
      intro s hs
      exact lt_of_le_of_ne hs.1.1 (Ne.symm (fun h => hs.2 (Set.mem_singleton_iff.mpr h)))
    change Tendsto (fun s => correctedHeat D s f) (𝓝[Icc 0 τ \ {0}] 0)
      (𝓝 (correctedHeat D 0 f))
    rw [ho_corrected_zero, ContinuousLinearMap.id_apply]
    exact (correctedHeat_initial D f).mono_left (nhdsWithin_mono _ hsub)
  · have hd := (correctedHeat_classical hn hΩ D).2.2 t ⟨hp, ht.2⟩
    let L := ContinuousLinearMap.apply ℝ (KFun Ω) f
    exact L.continuous.continuousAt.comp_continuousWithinAt hd.continuousWithinAt

/-- At strictly interior times the local family has a two-sided derivative. -/
private lemma ho_corrected_deriv (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (D : ParametrixData Ω φ)
    {t : ℝ} (ht : t ∈ Ioo 0 (correctionTime D.T D.CR)) (f : KFun Ω) :
    HasDerivAt (fun s => correctedHeat D s f) (correctedHeatDerivative D t f) t := by
  have hd := (correctedHeat_classical hn hΩ D).2.2 t ⟨ht.1, ht.2.le⟩
  let L := ContinuousLinearMap.apply ℝ (KFun Ω) f
  have h := L.hasFDerivAt.comp_hasDerivAt t (hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  exact h

/-- Comparison data for the corrected family on a time slab shifted by a
nonnegative time, without using its semigroup law. -/
private theorem ho_corrected_shift (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (D : ParametrixData Ω φ) (f : KFun Ω)
    {r T : ℝ} (hr : 0 ≤ r) (_hT : 0 ≤ T) (hrT : r + T ≤ correctionTime D.T D.CR) :
    HeatPathRegular Ω T (fun t => ambient Ω (correctedHeat D (t + r) f)) ∧
      (∀ t ∈ Ioo 0 T, NeumannBC Ω φ (ambient Ω (correctedHeat D (t + r) f))) ∧
      ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        deriv (fun s => ambient Ω (correctedHeat D (s + r) f) x) t =
          Δ (ambient Ω (correctedHeat D (t + r) f)) x := by
  let τ := correctionTime D.T D.CR
  have hsub (t : ℝ) (ht : t ∈ Icc 0 T) : t + r ∈ Icc 0 τ :=
    ⟨add_nonneg ht.1 hr, (add_le_add ht.2 (le_refl r)).trans (by simpa [add_comm] using hrT)⟩
  have hsub' (t : ℝ) (ht : t ∈ Ioo 0 T) : t + r ∈ Ioo 0 τ :=
    ⟨add_pos_of_pos_of_nonneg ht.1 hr, by
      have hh : T + r ≤ τ := by simpa only [add_comm T r] using hrT
      exact (add_lt_add_of_lt_of_le ht.2 (le_refl r)).trans_le hh⟩
  have hc : ContinuousOn (fun t => correctedHeat D (t + r) f) (Icc 0 T) :=
    (ho_corrected_continuous hn hΩ D f).comp'
      (continuous_id.add continuous_const).continuousOn hsub
  have hv : ContinuousOn (fun t => correctedHeatDerivative D (t + r) f) (Ioo 0 T) :=
    ((correctedHeat_classical hn hΩ D).2.1.comp'
      (continuous_id.add continuous_const).continuousOn
      (fun t ht => ⟨(hsub' t ht).1, (hsub' t ht).2.le⟩)).clm_apply continuousOn_const
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s => correctedHeat D (s + r) f)
        (correctedHeatDerivative D (t + r) f) t := by
    have hlin : HasDerivAt (fun s : ℝ => s + r) 1 t :=
      (hasDerivAt_id' t).add_const r
    simpa only [Function.comp_def, one_smul] using
      (ho_corrected_deriv hn hΩ D (hsub' t ht) f).scomp t hlin
  have hreg (t : ℝ) (ht : t ∈ Ioo 0 T) :
      C2Regular Ω (ambient Ω (correctedHeat D (t + r) f)) :=
    ((correctedHeat_classical hn hΩ D).1 f).1 (t + r)
      ⟨(hsub' t ht).1, (hsub' t ht).2.le⟩
  have he (t : ℝ) (ht : t ∈ Ioo 0 T) :=
    correctedHeat_equation hn hΩ D (t + r) ⟨(hsub' t ht).1, (hsub' t ht).2.le⟩ f
  obtain ⟨hp, hpde⟩ := ho_comparison_data hΩ hc hreg hd hv (fun t ht => (he t ht).2)
  exact ⟨hp, fun t ht => (he t ht).1, hpde⟩

/-- A spatially and temporally constant function is a classical heat path. -/
private lemma ho_constant_path (T M : ℝ) :
    HeatPathRegular Ω T (fun _ _ => M) ∧
      (∀ t ∈ Ioo 0 T, NeumannBC Ω φ (fun _ => M)) ∧
      ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        deriv (fun _ : ℝ => M) t = Δ (fun _ : E n => M) x := by
  refine ⟨⟨continuousOn_const, fun _ _ => contDiffOn_const,
    fun t _ _ _ => (hasDerivAt_const t M).differentiableAt, ?_⟩, ?_, ?_⟩
  · simpa only [deriv_const] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ × E n => (0 : ℝ))
        (Ioo 0 T ×ˢ closure Ω))
  · intro t ht x hx
    simp [fderivWithin_const_apply]
  · intro t ht x hx
    simp

/-- H01: comparison gives order preservation, constants, and contraction. -/
theorem correctedHeat_order
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) :
    ∀ t ∈ Icc 0 (correctionTime D.T D.CR),
      (∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ correctedHeat D t f x) ∧
      correctedHeat D t (1 : KFun Ω) = 1 ∧
      ∀ f, ‖correctedHeat D t f‖ ≤ ‖f‖ := by
  intro t ht
  let τ := correctionTime D.T D.CR
  obtain ⟨hτ, _, _⟩ := correctionTime_spec D.bounds.time_pos D.bounds.CR_nonneg
  have hslab (f : KFun Ω) :
      HeatPathRegular Ω τ (fun s => ambient Ω (correctedHeat D s f)) ∧
        (∀ s ∈ Ioo 0 τ, NeumannBC Ω φ (ambient Ω (correctedHeat D s f))) ∧
        ∀ s ∈ Ioo 0 τ, ∀ x ∈ Ω,
          deriv (fun r => ambient Ω (correctedHeat D r f) x) s =
            Δ (ambient Ω (correctedHeat D s f)) x := by
    simpa only [add_zero, zero_add] using
      ho_corrected_shift hn hΩ D f (r := 0) (T := τ) le_rfl hτ.le
        (by simpa only [zero_add] using (le_rfl : τ ≤ τ))
  have hlo (f : KFun Ω) (M : ℝ) (hf : ∀ x, M ≤ f x) :
      ∀ x, M ≤ correctedHeat D t f x := by
    obtain ⟨hu, hubc, hupde⟩ := hslab f
    obtain ⟨hv, hvbc, hvpde⟩ := ho_constant_path (Ω := Ω) (φ := φ) τ M
    have hinit : ∀ x ∈ closure Ω, M ≤ ambient Ω (correctedHeat D 0 f) x := by
      intro x hx
      rw [ho_corrected_zero, ContinuousLinearMap.id_apply, ambient_apply f hx]
      exact hf ⟨x, hx⟩
    intro x
    have h := heat_order hΩ hτ.le hv hu hinit hvbc hubc hvpde hupde t ht x.1 x.2
    change M ≤ ambient Ω (correctedHeat D t f) x.1 at h
    rw [ambient_apply _ x.2] at h
    exact h
  have hhi (f : KFun Ω) (M : ℝ) (hf : ∀ x, f x ≤ M) :
      ∀ x, correctedHeat D t f x ≤ M := by
    obtain ⟨hu, hubc, hupde⟩ := hslab f
    obtain ⟨hv, hvbc, hvpde⟩ := ho_constant_path (Ω := Ω) (φ := φ) τ M
    have hinit : ∀ x ∈ closure Ω, ambient Ω (correctedHeat D 0 f) x ≤ M := by
      intro x hx
      rw [ho_corrected_zero, ContinuousLinearMap.id_apply, ambient_apply f hx]
      exact hf ⟨x, hx⟩
    intro x
    have h := heat_order hΩ hτ.le hu hv hinit hubc hvbc hupde hvpde t ht x.1 x.2
    change ambient Ω (correctedHeat D t f) x.1 ≤ M at h
    rw [ambient_apply _ x.2] at h
    exact h
  refine ⟨fun f hf => hlo f 0 hf, ?_, ?_⟩
  · apply BoundedContinuousFunction.ext
    intro x
    exact le_antisymm (hhi 1 1 (fun _ => le_rfl) x) (hlo 1 1 (fun _ => le_rfl) x)
  · intro f
    apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).2
    intro x
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hlo f (-‖f‖) (BoundedContinuousFunction.neg_norm_le_apply f) x,
      hhi f ‖f‖ (BoundedContinuousFunction.apply_le_norm f) x⟩

/-- H01: classical heat uniqueness gives the local semigroup law. -/
theorem correctedHeat_add
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) :
    ∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ correctionTime D.T D.CR →
      correctedHeat D (s + t) =
        (correctedHeat D s).comp (correctedHeat D t) := by
  intro s t hs ht hst
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨hu, hubc, hupde⟩ := ho_corrected_shift hn hΩ D f ht hs
    (by simpa only [add_comm t s] using hst)
  have hsτ : 0 + s ≤ correctionTime D.T D.CR := by
    rw [zero_add]
    linarith only [ht, hst]
  obtain ⟨hv, hvbc, hvpde⟩ :=
    ho_corrected_shift hn hΩ D (correctedHeat D t f) (r := 0) (T := s) le_rfl hs hsτ
  have hinit : ∀ x ∈ closure Ω, ambient Ω (correctedHeat D (0 + t) f) x =
      ambient Ω (correctedHeat D (0 + 0) (correctedHeat D t f)) x := by
    intro x hx
    simp only [zero_add, ho_corrected_zero, ContinuousLinearMap.id_apply]
  have he := heat_unique hΩ hs hu hv hinit hubc hvbc hupde hvpde s ⟨hs, le_rfl⟩
  apply BoundedContinuousFunction.ext
  intro x
  have h := he x.1 x.2
  change ambient Ω (correctedHeat D (s + t) f) x.1 =
    ambient Ω (correctedHeat D (s + 0) (correctedHeat D t f)) x.1 at h
  simpa only [add_zero, ambient_apply _ x.2, ContinuousLinearMap.comp_apply] using h

/-- Finite composition powers, with no reliance on an operator-ring convention. -/
def opIterate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →L[ℝ] X) : ℕ → X →L[ℝ] X
  | 0 => ContinuousLinearMap.id ℝ X
  | k + 1 => A.comp (opIterate A k)

/-- Extension of a local semigroup by complete steps and one residual step. -/
def extendedHeat (τ : ℝ)
    (S : ℝ → KFun Ω →L[ℝ] KFun Ω) (t : ℝ) :
    KFun Ω →L[ℝ] KFun Ω :=
  if 0 ≤ t then
    (S (t - (Nat.floor (t / τ) : ℝ) * τ)).comp
      (opIterate (S τ) (Nat.floor (t / τ)))
  else ContinuousLinearMap.id ℝ (KFun Ω)

/-- An explicit global derivative, obtained by splitting off a strictly
positive local time. -/
def extendedHeatDerivative (τ : ℝ)
    (S Sd : ℝ → KFun Ω →L[ℝ] KFun Ω) (t : ℝ) :
    KFun Ω →L[ℝ] KFun Ω :=
  if 0 < t then
    let r := min (t / 2) (τ / 2)
    (Sd r).comp (extendedHeat τ S (t - r))
  else 0

/-- The floor decomposition has a nonnegative residual strictly below one step. -/
private lemma ho_floor_bounds (τ t : ℝ) (hτ : 0 < τ) (ht : 0 ≤ t) :
    0 ≤ t - (Nat.floor (t / τ) : ℝ) * τ ∧
      t - (Nat.floor (t / τ) : ℝ) * τ < τ := by
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg ht hτ.le)))
  · have h := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (t / τ))
    linarith only [h]

/-- A floor block with a strictly subcritical residual is the defining block. -/
private lemma ho_extended_block_lt (τ : ℝ) (hτ : 0 < τ)
    (S : ℝ → KFun Ω →L[ℝ] KFun Ω) (k : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (hrτ : r < τ) :
    extendedHeat τ S ((k : ℝ) * τ + r) =
      (S r).comp (opIterate (S τ) k) := by
  have hnon : 0 ≤ (k : ℝ) * τ + r :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg k) hτ.le) hr
  have hf : Nat.floor (((k : ℝ) * τ + r) / τ) = k := by
    apply (Nat.floor_eq_iff (div_nonneg hnon hτ.le)).mpr
    constructor
    · exact (le_div_iff₀ hτ).mpr (le_add_of_nonneg_right hr)
    · apply (div_lt_iff₀ hτ).mpr
      linarith only [hrτ]
  have he : (k : ℝ) * τ + r - (k : ℝ) * τ = r := by ring
  simp only [extendedHeat, if_pos hnon, hf, he]

/-- The same block formula holds at the endpoint by carrying a full step. -/
private lemma ho_extended_block (τ : ℝ) (hτ : 0 < τ)
    (S : ℝ → KFun Ω →L[ℝ] KFun Ω)
    (hz : S 0 = ContinuousLinearMap.id ℝ (KFun Ω))
    (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (hrτ : r ≤ τ) :
    extendedHeat τ S ((k : ℝ) * τ + r) =
      (S r).comp (opIterate (S τ) k) := by
  rcases eq_or_lt_of_le hrτ with he | hlt
  · subst r
    have he : (k : ℝ) * τ + τ = ((k + 1 : ℕ) : ℝ) * τ + 0 := by
      push_cast
      ring
    calc
      _ = extendedHeat τ S (((k + 1 : ℕ) : ℝ) * τ + 0) :=
        congrArg (extendedHeat τ S) he
      _ = (S 0).comp (opIterate (S τ) (k + 1)) :=
        ho_extended_block_lt τ hτ S (k + 1) le_rfl hτ
      _ = _ := by simp only [hz, ContinuousLinearMap.id_comp, opIterate]
  · exact ho_extended_block_lt τ hτ S k hr hlt

/-- Appending one local step respects the floor extension, including the carry. -/
private lemma ho_extended_small_add (τ : ℝ) (hτ : 0 < τ)
    (S : ℝ → KFun Ω →L[ℝ] KFun Ω)
    (hz : S 0 = ContinuousLinearMap.id ℝ (KFun Ω))
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ τ →
      S (s + t) = (S s).comp (S t))
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (huτ : u ≤ τ) :
    extendedHeat τ S (u + t) = (S u).comp (extendedHeat τ S t) := by
  let k := Nat.floor (t / τ)
  let r := t - (k : ℝ) * τ
  have hr : 0 ≤ r ∧ r < τ := ho_floor_bounds τ t hτ ht
  have hbase : extendedHeat τ S t = (S r).comp (opIterate (S τ) k) := by
    simp only [extendedHeat, if_pos ht, k, r]
  by_cases hsum : u + r ≤ τ
  · have he : u + t = (k : ℝ) * τ + (u + r) := by
      dsimp only [r]
      ring
    calc
      _ = extendedHeat τ S ((k : ℝ) * τ + (u + r)) :=
        congrArg (extendedHeat τ S) he
      _ = (S (u + r)).comp (opIterate (S τ) k) :=
        ho_extended_block τ hτ S hz k (add_nonneg hu hr.1) hsum
      _ = _ := by rw [hadd u r hu hr.1 hsum, hbase, ContinuousLinearMap.comp_assoc]
  · let v := u + r - τ
    have hv : 0 ≤ v := sub_nonneg.mpr (le_of_not_ge hsum)
    have hvτ : v ≤ τ := by
      dsimp only [v]
      linarith only [huτ, hr.2]
    have hvr : v + (τ - r) = u := by
      dsimp only [v]
      ring
    have hSu : S u = (S v).comp (S (τ - r)) := by
      have he := hadd v (τ - r) hv (sub_nonneg.mpr hr.2.le) (hvr.trans_le huτ)
      rwa [hvr] at he
    have hSr : (S (τ - r)).comp (S r) = S τ := by
      have he := hadd (τ - r) r (sub_nonneg.mpr hr.2.le) hr.1
        (by rw [sub_add_cancel])
      rw [sub_add_cancel] at he
      exact he.symm
    have he : u + t = ((k + 1 : ℕ) : ℝ) * τ + v := by
      push_cast
      dsimp only [v, r]
      ring
    calc
      _ = extendedHeat τ S (((k + 1 : ℕ) : ℝ) * τ + v) :=
        congrArg (extendedHeat τ S) he
      _ = (S v).comp (opIterate (S τ) (k + 1)) :=
        ho_extended_block τ hτ S hz (k + 1) hv hvτ
      _ = _ := by
        rw [hbase, hSu, opIterate]
        apply ContinuousLinearMap.ext
        intro f
        simp only [ContinuousLinearMap.comp_apply]
        exact congrArg (S v)
          (congrArg (fun A : KFun Ω →L[ℝ] KFun Ω => A (opIterate (S τ) k f)) hSr).symm

/-- Iterating complete blocks and then appending the residual gives the global law. -/
private lemma ho_extended_add (τ : ℝ) (hτ : 0 < τ)
    (S : ℝ → KFun Ω →L[ℝ] KFun Ω)
    (hz : S 0 = ContinuousLinearMap.id ℝ (KFun Ω))
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ τ →
      S (s + t) = (S s).comp (S t))
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    extendedHeat τ S (s + t) = (extendedHeat τ S s).comp (extendedHeat τ S t) := by
  have hp (k : ℕ) : extendedHeat τ S ((k : ℝ) * τ + t) =
      (opIterate (S τ) k).comp (extendedHeat τ S t) := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_add, opIterate,
        ContinuousLinearMap.id_comp]
    | succ k ih =>
      have he : ((k + 1 : ℕ) : ℝ) * τ + t = τ + ((k : ℝ) * τ + t) := by
        push_cast
        ring
      calc
        _ = extendedHeat τ S (τ + ((k : ℝ) * τ + t)) :=
          congrArg (extendedHeat τ S) he
        _ = (S τ).comp (extendedHeat τ S ((k : ℝ) * τ + t)) :=
          ho_extended_small_add τ hτ S hz hadd (by positivity) hτ.le le_rfl
        _ = _ := by rw [ih]; simp only [opIterate, ContinuousLinearMap.comp_assoc]
  let k := Nat.floor (s / τ)
  let r := s - (k : ℝ) * τ
  have hr : 0 ≤ r ∧ r < τ := ho_floor_bounds τ s hτ hs
  have hbase : extendedHeat τ S s = (S r).comp (opIterate (S τ) k) := by
    simp only [extendedHeat, if_pos hs, k, r]
  have he : s + t = r + ((k : ℝ) * τ + t) := by
    dsimp only [r]
    ring
  calc
    _ = extendedHeat τ S (r + ((k : ℝ) * τ + t)) :=
      congrArg (extendedHeat τ S) he
    _ = (S r).comp (extendedHeat τ S ((k : ℝ) * τ + t)) :=
      ho_extended_small_add τ hτ S hz hadd (by positivity) hr.1 hr.2.le
    _ = _ := by rw [hp k, hbase, ContinuousLinearMap.comp_assoc]

/-- H02: subdivision does not change the extended operator. -/
theorem extendedHeat_subdivision
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ)
    {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t)
    (hstep : t / (k : ℝ) ≤ correctionTime D.T D.CR) :
    extendedHeat (correctionTime D.T D.CR) (correctedHeat D) t =
      opIterate (correctedHeat D (t / (k : ℝ))) k := by
  let τ := correctionTime D.T D.CR
  let S := correctedHeat D
  obtain ⟨hτ, _, _⟩ := correctionTime_spec D.bounds.time_pos D.bounds.CR_nonneg
  have hz : S 0 = ContinuousLinearMap.id ℝ (KFun Ω) := ho_corrected_zero D
  have hadd : ∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ τ →
      S (s + t) = (S s).comp (S t) := correctedHeat_add hn hΩ D
  let d : ℝ := t / (k : ℝ)
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hd : 0 ≤ d := div_nonneg ht hkR.le
  have hdτ : d ≤ τ := hstep
  have hp (m : ℕ) : extendedHeat τ S ((m : ℝ) * d) = opIterate (S d) m := by
    induction m with
    | zero =>
      simpa only [Nat.cast_zero, zero_mul, zero_add, hz, opIterate,
        ContinuousLinearMap.id_comp] using
        ho_extended_block τ hτ S hz 0 (r := 0) le_rfl hτ.le
    | succ m ih =>
      have he : ((m + 1 : ℕ) : ℝ) * d = d + (m : ℝ) * d := by
        push_cast
        ring
      calc
        _ = extendedHeat τ S (d + (m : ℝ) * d) :=
          congrArg (extendedHeat τ S) he
        _ = (S d).comp (extendedHeat τ S ((m : ℝ) * d)) :=
          ho_extended_small_add τ hτ S hz hadd (by positivity) hd hdτ
        _ = _ := by rw [ih]; rfl
  have he : (k : ℝ) * d = t := by
    dsimp only [d]
    field_simp [hkR.ne']
  simpa only [he] using hp k

-- Assembling the full global heat interface requires extra elaboration budget.
/-- H02: the explicit global construction satisfies the complete heat interface. -/
theorem extendedHeat_spec
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) :
    IsNeumannHeat Ω φ
      (extendedHeat (correctionTime D.T D.CR) (correctedHeat D))
      (extendedHeatDerivative (correctionTime D.T D.CR)
        (correctedHeat D) (correctedHeatDerivative D)) := by
  let τ := correctionTime D.T D.CR
  let S := correctedHeat D
  let Sd := correctedHeatDerivative D
  let E₀ := extendedHeat τ S
  let Ed := extendedHeatDerivative τ S Sd
  obtain ⟨hτ, _, _⟩ := correctionTime_spec D.bounds.time_pos D.bounds.CR_nonneg
  have hz : S 0 = ContinuousLinearMap.id ℝ (KFun Ω) := ho_corrected_zero D
  have hsadd : ∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ τ →
      S (s + t) = (S s).comp (S t) := correctedHeat_add hn hΩ D
  have hlocal (t : ℝ) (ht : t ∈ Icc 0 τ) : E₀ t = S t := by
    simpa only [Nat.cast_zero, zero_mul, zero_add, opIterate,
      ContinuousLinearMap.comp_id] using ho_extended_block τ hτ S hz 0 ht.1 ht.2
  have hzero : E₀ 0 = ContinuousLinearMap.id ℝ (KFun Ω) :=
    (hlocal 0 ⟨le_rfl, hτ.le⟩).trans hz
  have hadd : ∀ s t, 0 ≤ s → 0 ≤ t → E₀ (s + t) = (E₀ s).comp (E₀ t) :=
    ho_extended_add τ hτ S hz hsadd
  have hrepr (a v : ℝ) (ha : 0 ≤ a) (hv : v - a ∈ Ioo 0 τ) :
      E₀ v = (S (v - a)).comp (E₀ a) := by
    simpa only [sub_add_cancel] using
      ho_extended_small_add τ hτ S hz hsadd ha hv.1.le hv.2.le
  have hnear (a t : ℝ) (hu : t - a ∈ Ioo 0 τ) : Ioo a (a + τ) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith only [hu.1]) (by linarith only [hu.2])
  have hlag (a v : ℝ) (hv : v ∈ Ioo a (a + τ)) : v - a ∈ Ioo 0 τ :=
    ⟨sub_pos.mpr hv.1, by linarith only [hv.2]⟩
  have hsplit (t : ℝ) (ht : 0 < t) :
      0 ≤ t - min (t / 2) (τ / 2) ∧
        t - (t - min (t / 2) (τ / 2)) ∈ Ioo 0 τ := by
    have hr : 0 < min (t / 2) (τ / 2) :=
      lt_min (by linarith only [ht]) (by linarith only [hτ])
    have hrt := min_le_left (t / 2) (τ / 2)
    have hrτ := min_le_right (t / 2) (τ / 2)
    refine ⟨by linarith only [hrt, ht], ?_⟩
    rw [sub_sub_cancel]
    exact ⟨hr, by linarith only [hrτ, hτ]⟩
  have hder (a t : ℝ) (ha : 0 ≤ a) (hu : t - a ∈ Ioo 0 τ) :
      HasDerivAt E₀ ((Sd (t - a)).comp (E₀ a)) t := by
    have hd : HasDerivAt S (Sd (t - a)) (t - a) :=
      ((correctedHeat_classical hn hΩ D).2.2 (t - a) ⟨hu.1, hu.2.le⟩).hasDerivAt
        (Icc_mem_nhds hu.1 hu.2)
    have hl : HasDerivAt (fun v : ℝ => v - a) 1 t :=
      (hasDerivAt_id' t).sub_const a
    have hshift : HasDerivAt (fun v : ℝ => S (v - a)) (Sd (t - a)) t := by
      simpa only [Function.comp_def, one_smul] using hd.scomp t hl
    have hc : HasDerivAt (fun v : ℝ => (S (v - a)).comp (E₀ a))
        ((Sd (t - a)).comp (E₀ a)) t := by
      simpa using hshift.clm_comp (hasDerivAt_const t (E₀ a))
    apply hc.congr_of_eventuallyEq
    filter_upwards [hnear a t hu] with v hv
    exact hrepr a v ha (hlag a v hv)
  have hderGlobal (t : ℝ) (ht : 0 < t) : HasDerivAt E₀ (Ed t) t := by
    obtain ⟨ha, hu⟩ := hsplit t ht
    change HasDerivAt E₀ (extendedHeatDerivative τ S Sd t) t
    rw [extendedHeatDerivative, if_pos ht]
    simpa only [sub_sub_cancel] using hder (t - min (t / 2) (τ / 2)) t ha hu
  have hdt (a t : ℝ) (ha : 0 ≤ a) (hu : t - a ∈ Ioo 0 τ) :
      Ed t = (Sd (t - a)).comp (E₀ a) :=
    (hderGlobal t (by linarith only [ha, hu.1])).unique (hder a t ha hu)
  have hpower (k : ℕ) :
      (∀ f : KFun Ω, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ opIterate (S τ) k f x) ∧
        opIterate (S τ) k (1 : KFun Ω) = 1 ∧
        ∀ f : KFun Ω, ‖opIterate (S τ) k f‖ ≤ ‖f‖ := by
    induction k with
    | zero =>
      exact ⟨fun _ hf => hf, rfl, fun _ => le_rfl⟩
    | succ k ih =>
      obtain ⟨hp, hc, hb⟩ := ih
      obtain ⟨hp', hc', hb'⟩ := correctedHeat_order hn hΩ D τ ⟨hτ.le, le_rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro f hf
        change ∀ x, 0 ≤ S τ (opIterate (S τ) k f) x
        exact hp' _ (hp f hf)
      · change S τ (opIterate (S τ) k 1) = 1
        rw [hc]
        exact hc'
      · intro f
        change ‖S τ (opIterate (S τ) k f)‖ ≤ ‖f‖
        exact (hb' _).trans (hb f)
  have horder (t : ℝ) (ht : 0 ≤ t) :
      (∀ f : KFun Ω, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ E₀ t f x) ∧
        E₀ t (1 : KFun Ω) = 1 ∧ ∀ f : KFun Ω, ‖E₀ t f‖ ≤ ‖f‖ := by
    let k := Nat.floor (t / τ)
    let r := t - (k : ℝ) * τ
    have hr : 0 ≤ r ∧ r < τ := ho_floor_bounds τ t hτ ht
    have he : E₀ t = (S r).comp (opIterate (S τ) k) := by
      simp only [E₀, extendedHeat, if_pos ht, k, r]
    obtain ⟨hp, hc, hb⟩ := hpower k
    obtain ⟨hp', hc', hb'⟩ := correctedHeat_order hn hΩ D r ⟨hr.1, hr.2.le⟩
    rw [he]
    refine ⟨?_, ?_, ?_⟩
    · intro f hf
      change ∀ x, 0 ≤ S r (opIterate (S τ) k f) x
      exact hp' _ (hp f hf)
    · change S r (opIterate (S τ) k 1) = 1
      rw [hc]
      exact hc'
    · intro f
      change ‖S r (opIterate (S τ) k f)‖ ≤ ‖f‖
      exact (hb' _).trans (hb f)
  change IsNeumannHeat Ω φ E₀ Ed
  refine
    { zero := hzero
      add := hadd
      continuous := ?_
      norm_continuous := ?_
      dt_continuous := ?_
      hasDeriv := hderGlobal
      classical := ?_
      equation := ?_
      neumann := ?_
      positive := fun t ht => (horder t ht).1
      constant := fun t ht => (horder t ht).2.1
      contractive := fun t ht => (horder t ht).2.2 }
  · intro f t ht
    change 0 ≤ t at ht
    rcases eq_or_lt_of_le ht with he | hp
    · subst t
      have hmem : Icc (0 : ℝ) τ ∈ 𝓝[Ici 0] 0 := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hτ)] with v hv hv'
        exact ⟨hv, hv'.le⟩
      have hc : ContinuousWithinAt (fun v => S v f) (Ici 0) 0 :=
        ((ho_corrected_continuous hn hΩ D f) 0
          ⟨le_rfl, hτ.le⟩).mono_of_mem_nhdsWithin hmem
      apply hc.congr_of_eventuallyEq
      · filter_upwards [hmem] with v hv
        exact congrArg (fun A : KFun Ω →L[ℝ] KFun Ω => A f) (hlocal v hv)
      · exact congrArg (fun A : KFun Ω →L[ℝ] KFun Ω => A f)
          (hlocal 0 ⟨le_rfl, hτ.le⟩)
    · exact ((hderGlobal t hp).continuousAt.clm_apply continuousAt_const).continuousWithinAt
  · intro t ht
    exact (hderGlobal t ht).continuousAt.continuousWithinAt
  · intro t ht
    let a := t - min (t / 2) (τ / 2)
    obtain ⟨ha, hu⟩ := hsplit t ht
    have hc : ContinuousAt Sd (t - a) :=
      ((correctedHeat_classical hn hΩ D).2.1 (t - a) ⟨hu.1, hu.2.le⟩).continuousAt
        (Ioc_mem_nhds hu.1 hu.2)
    have hs : ContinuousAt (fun v : ℝ => v - a) t :=
      (continuous_id.sub continuous_const).continuousAt
    have hshift : ContinuousAt (fun v : ℝ => Sd (v - a)) t :=
      hc.comp_of_eq hs rfl
    have hcomp : ContinuousAt (fun v : ℝ => (Sd (v - a)).comp (E₀ a)) t :=
      hshift.clm_comp (continuousAt_const : ContinuousAt (fun _ : ℝ => E₀ a) t)
    refine hcomp.continuousWithinAt.congr_of_eventuallyEq ?_ (hdt a t ha hu)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hnear a t hu)] with v hv
    exact hdt a v ha (hlag a v hv)
  · intro f
    constructor
    · intro t ht
      let a := t - min (t / 2) (τ / 2)
      obtain ⟨ha, hu⟩ := hsplit t ht
      change C2Regular Ω (ambient Ω (E₀ t f))
      rw [hrepr a t ha hu, ContinuousLinearMap.comp_apply]
      exact ((correctedHeat_classical hn hΩ D).1 (E₀ a f)).1 (t - a)
        ⟨hu.1, hu.2.le⟩
    · intro t ht
      let a := t - min (t / 2) (τ / 2)
      obtain ⟨ha, hu⟩ := hsplit t ht
      have hc : Tendsto
          (fun v => c2Norm Ω (ambient Ω (S v (E₀ a f) - S (t - a) (E₀ a f))))
          (𝓝[Ioc 0 τ] (t - a)) (𝓝 0) :=
        ((correctedHeat_classical hn hΩ D).1 (E₀ a f)).2 (t - a) ⟨hu.1, hu.2.le⟩
      rw [nhdsWithin_eq_nhds.2 (Ioc_mem_nhds hu.1 hu.2)] at hc
      have hs : Tendsto (fun v : ℝ => v - a) (𝓝[Ioi 0] t) (𝓝 (t - a)) :=
        (continuous_id.sub continuous_const).continuousWithinAt
      refine (hc.comp hs).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hnear a t hu)] with v hv
      change c2Norm Ω (ambient Ω (S (v - a) (E₀ a f) - S (t - a) (E₀ a f))) =
        c2Norm Ω (ambient Ω (E₀ v f - E₀ t f))
      simp only [hrepr a v ha (hlag a v hv), hrepr a t ha hu,
        ContinuousLinearMap.comp_apply]
  · intro t ht f x hx
    let a := t - min (t / 2) (τ / 2)
    obtain ⟨ha, hu⟩ := hsplit t ht
    simpa only [hdt a t ha hu, hrepr a t ha hu, ContinuousLinearMap.comp_apply] using
      (correctedHeat_equation hn hΩ D (t - a) ⟨hu.1, hu.2.le⟩ (E₀ a f)).2 x hx
  · intro t ht f
    let a := t - min (t / 2) (τ / 2)
    obtain ⟨ha, hu⟩ := hsplit t ht
    rw [hrepr a t ha hu, ContinuousLinearMap.comp_apply]
    exact (correctedHeat_equation hn hΩ D (t - a) ⟨hu.1, hu.2.le⟩ (E₀ a f)).1

/-- The Neumann heat family built from the concrete parametrix data. -/
def heatFromParametrix
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) : NeumannHeat Ω φ where
  op := extendedHeat (correctionTime D.T D.CR) (correctedHeat D)
  dt := extendedHeatDerivative (correctionTime D.T D.CR)
    (correctedHeat D) (correctedHeatDerivative D)
  spec := extendedHeat_spec hn hΩ D

/-- Existence follows from the approximate kernel and the explicit correction. -/
theorem exists_neumannHeat
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) :
    Nonempty (NeumannHeat Ω φ) := by
  obtain ⟨D⟩ := exists_parametrix_data hn hΩ
  exact ⟨heatFromParametrix hn hΩ D⟩

/-- Heat comparison identifies any two families satisfying this interface. -/
theorem neumannHeat_unique
    (_hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H J : NeumannHeat Ω φ) :
    (∀ t, 0 ≤ t → H.op t = J.op t) ∧
      ∀ t, 0 < t → H.dt t = J.dt t := by
  have hpath (G : NeumannHeat Ω φ) (f : KFun Ω) (T : ℝ) :
      HeatPathRegular Ω T (fun t => ambient Ω (G.op t f)) ∧
        (∀ t ∈ Ioo 0 T, NeumannBC Ω φ (ambient Ω (G.op t f))) ∧
        ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
          deriv (fun s => ambient Ω (G.op s f) x) t =
            Δ (ambient Ω (G.op t f)) x := by
    have hc : ContinuousOn (fun t => G.op t f) (Icc 0 T) :=
      (G.spec.continuous f).mono (fun _ ht => ht.1)
    have hd (t : ℝ) (ht : t ∈ Ioo 0 T) :
        HasDerivAt (fun s => G.op s f) (G.dt t f) t := by
      let L := ContinuousLinearMap.apply ℝ (KFun Ω) f
      exact L.hasFDerivAt.comp_hasDerivAt t (G.spec.hasDeriv t ht.1)
    have hdc : ContinuousOn G.dt (Ioo 0 T) :=
      G.spec.dt_continuous.mono (fun _ ht => ht.1)
    have hv : ContinuousOn (fun t => G.dt t f) (Ioo 0 T) :=
      hdc.clm_apply continuousOn_const
    obtain ⟨hp, he⟩ := ho_comparison_data hΩ hc
      (fun t ht => (G.spec.classical f).1 t ht.1) hd hv
      (fun t ht => G.spec.equation t ht.1 f)
    exact ⟨hp, fun t ht => G.spec.neumann t ht.1 f, he⟩
  have hop (t : ℝ) (ht : 0 ≤ t) : H.op t = J.op t := by
    apply ContinuousLinearMap.ext
    intro f
    obtain ⟨hu, hubc, hupde⟩ := hpath H f t
    obtain ⟨hv, hvbc, hvpde⟩ := hpath J f t
    have hinit : ∀ x ∈ closure Ω, ambient Ω (H.op 0 f) x = ambient Ω (J.op 0 f) x := by
      intro x hx
      rw [H.spec.zero, J.spec.zero]
    have he := heat_unique hΩ ht hu hv hinit hubc hvbc hupde hvpde t ⟨ht, le_rfl⟩
    apply BoundedContinuousFunction.ext
    intro x
    have h := he x.1 x.2
    rw [ambient_apply _ x.2, ambient_apply _ x.2] at h
    exact h
  refine ⟨hop, ?_⟩
  intro t ht
  have he : H.op =ᶠ[𝓝 t] J.op := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hop s hs.le
  exact (H.spec.hasDeriv t ht).unique ((J.spec.hasDeriv t ht).congr_of_eventuallyEq he)

end Chemotaxis.HigherDim.Existence
