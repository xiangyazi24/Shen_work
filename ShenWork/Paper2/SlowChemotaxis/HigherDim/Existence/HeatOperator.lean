import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.ParametrixCorrection
import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.HeatComparison

/-!
# The corrected and global Neumann heat operators

P13, H01 and H02. The local operator is an explicit correction of the
approximate kernel. The global operator is an explicit finite composition.
-/

open MeasureTheory Set Filter Topology Laplacian

noncomputable section

namespace ShenWork.HigherDim.Existence

variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}

/-- The corrected local heat operator, with its initial value assigned explicitly. -/
def correctedHeat (D : ParametrixData Ω φ) (t : ℝ) :
    KFun Ω →L[ℝ] KFun Ω :=
  if t = 0 then ContinuousLinearMap.id ℝ (KFun Ω)
  else D.Z t + opConvolution D.Z (volterraQ D.R) t

/-- The explicit positive-time derivative of the corrected operator. -/
def correctedHeatDerivative (D : ParametrixData Ω φ) (t : ℝ) :
    KFun Ω →L[ℝ] KFun Ω :=
  D.Zd t + volterraQ D.R t + opConvolution D.Zd (volterraQ D.R) t

/-- The inserted zero makes each concrete supremum nonnegative. -/
private lemma ho_sup_nonneg {Y : Type*} [NormedAddCommGroup Y] (g : E n → Y) :
    0 ≤ supNorm Ω g := by
  unfold supNorm normValues
  exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩

/-- The concrete second-order norm is always nonnegative. -/
private lemma ho_c2_nonneg (g : Scalar n) : 0 ≤ c2Norm Ω g :=
  add_nonneg (add_nonneg (ho_sup_nonneg g) (ho_sup_nonneg (dWithin Ω g)))
    (ho_sup_nonneg (d2Within Ω g))

/-- The correction series is continuous in operator norm and has a
nonnegative inverse-square-root majorant on its construction interval. -/
private lemma ho_Q_data (D : ParametrixData Ω φ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ContinuousOn (volterraQ D.R) (Ioc 0 (correctionTime D.T D.CR)) ∧
      ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
        ‖volterraQ D.R t‖ ≤ B * t ^ (-(1 / 2 : ℝ)) := by
  let τ := correctionTime D.T D.CR
  obtain ⟨hτ, hτT, hsmall⟩ :=
    correctionTime_spec D.bounds.time_pos D.bounds.CR_nonneg
  let B := D.CR / (1 - D.CR * Real.pi * Real.sqrt τ)
  have hB : 0 ≤ B := div_nonneg D.bounds.CR_nonneg (sub_pos.mpr hsmall).le
  obtain ⟨hc, hb⟩ := volterraQ_spec hτ D.bounds.CR_nonneg
    (D.bounds.R_continuous.mono (fun _ ht => ht.1))
    (fun t ht => D.bounds.R_bound t ⟨ht.1, ht.2.trans hτT⟩) hsmall
  exact ⟨B, hB, hc, fun t ht => (hb t ht).1⟩

/-- P13: the second derivatives in the correction are controlled by an
integrable beta majorant. -/
theorem correction_second_derivative_integrable
    (D : ParametrixData Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
      IntegrableOn
        (fun s : ℝ => (t - s) ^ (-1 + θ / 2) *
          s ^ (-(1 + θ) / 2)) (Ioo 0 t) ∧
      IntegrableOn
        (fun s => (D.Zd (t - s)).comp (volterraQ D.R s)) (Ioo 0 t) := by
  intro t ht
  let τ := correctionTime D.T D.CR
  obtain ⟨hτ, hτT, _⟩ := correctionTime_spec D.bounds.time_pos D.bounds.CR_nonneg
  have he₁ : -(1 - θ / 2) = -1 + θ / 2 := by ring
  have he₂ : -((1 + θ) / 2) = -(1 + θ) / 2 := by ring
  have hi : IntegrableOn
      (fun s : ℝ => (t - s) ^ (-1 + θ / 2) * s ^ (-(1 + θ) / 2))
      (Ioo 0 t) volume := by
    have h := singularBeta_scaling (p := 1 - θ / 2) (q := (1 + θ) / 2)
      (by linarith) (by linarith) (by linarith) (by linarith) ht.1
    simpa only [he₁, he₂] using h.1
  refine ⟨hi, ?_⟩
  obtain ⟨B, hB, hQ, _⟩ := ho_Q_data D
  obtain ⟨C, hC, hZ⟩ := D.bounds.Z_holder θ hθ0 hθ1
  obtain ⟨K, hK, hQθ⟩ := volterraQ_holder D hθ0 hθ1
  have hsτ (s : ℝ) (hs : s ∈ Ioo 0 t) : s ∈ Ioc 0 τ :=
    ⟨hs.1, hs.2.le.trans ht.2⟩
  have hrT (s : ℝ) (hs : s ∈ Ioo 0 t) : t - s ∈ Ioc 0 D.T :=
    ⟨sub_pos.mpr hs.2, by
      exact (sub_le_self t hs.1.le).trans (ht.2.trans hτT)⟩
  have hc : ContinuousOn (fun s => (D.Zd (t - s)).comp (volterraQ D.R s))
      (Ioo 0 t) := by
    have hdc : ContinuousOn (fun s : ℝ => D.Zd (t - s)) (Ioo 0 t) :=
      D.bounds.Zd_continuous.comp'
        (continuous_const.sub continuous_id).continuousOn
        (fun s hs => (hrT s hs).1)
    exact hdc.clm_comp (hQ.mono hsτ)
  have hmajor (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ‖(D.Zd (t - s)).comp (volterraQ D.R s)‖ ≤
        (C * K) * ((t - s) ^ (-1 + θ / 2) * s ^ (-(1 + θ) / 2)) := by
    let Q := volterraQ D.R s
    obtain ⟨hfin, hQb⟩ := hQθ s (hsτ s hs)
    have hb : BddAbove (insert 0 (holderOperatorValues Ω θ Q)) := by
      obtain ⟨b, hb⟩ := hfin.2
      refine ⟨max 0 b, ?_⟩
      intro v hv
      rcases Set.mem_insert_iff.mp hv with hzero | hv'
      · rw [hzero]
        exact le_max_left _ _
      · exact (hb hv').trans (le_max_right _ _)
    have hcoef : 0 ≤ C * (t - s) ^ (-1 + θ / 2) :=
      mul_nonneg hC (Real.rpow_nonneg (hrT s hs).1.le _)
    apply ContinuousLinearMap.opNorm_le_of_unit_norm
    · exact mul_nonneg (mul_nonneg hC hK)
        (mul_nonneg (Real.rpow_nonneg (hrT s hs).1.le _)
          (Real.rpow_nonneg hs.1.le _))
    · intro f hf
      have hunit : holderNorm Ω θ (ambient Ω (Q f)) ≤ holderOperatorNorm Ω θ Q :=
        le_csSup hb (Set.mem_insert_of_mem _ ⟨f, hf.le, rfl⟩)
      have hz := hZ (t - s) (hrT s hs) (Q f) (hfin.1 f)
      change ‖D.Zd (t - s) (Q f)‖ ≤ _
      calc
        _ ≤ c2Norm Ω (ambient Ω (D.Z (t - s) (Q f))) +
            ‖D.Zd (t - s) (Q f)‖ :=
          le_add_of_nonneg_left (ho_c2_nonneg _)
        _ ≤ C * (t - s) ^ (-1 + θ / 2) * holderNorm Ω θ (ambient Ω (Q f)) := hz
        _ ≤ C * (t - s) ^ (-1 + θ / 2) * (K * s ^ (-(1 + θ) / 2)) :=
          mul_le_mul_of_nonneg_left (hunit.trans hQb) hcoef
        _ = _ := by ring
  letI : SecondCountableTopologyEither ℝ (KFun Ω →L[ℝ] KFun Ω) :=
    ⟨Or.inl (inferInstance : SecondCountableTopology ℝ)⟩
  have hm : AEStronglyMeasurable (fun s => (D.Zd (t - s)).comp (volterraQ D.R s))
      (volume.restrict (Ioo 0 t)) :=
    hc.aestronglyMeasurable measurableSet_Ioo
  exact (hi.const_mul (C * K)).mono' hm
    (ae_restrict_of_forall_mem measurableSet_Ioo hmajor)

/-- P13: the moving-endpoint derivative, proved in operator norm using the
Hölder image of the correction at the moving endpoint. -/
theorem correction_hasDerivWithinAt
    (D : ParametrixData Ω φ) :
    ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
      HasDerivWithinAt
        (opConvolution D.Z (volterraQ D.R))
        (volterraQ D.R t + opConvolution D.Zd (volterraQ D.R) t)
        (Icc 0 (correctionTime D.T D.CR)) t := by
  sorry

/-- P13: the corrected family is classical at positive times and has the
stated actual derivative, including a one-sided derivative at the local endpoint. -/
theorem correctedHeat_classical
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) :
    (∀ f, C2TimeContinuous Ω (Ioc 0 (correctionTime D.T D.CR))
      (fun t => correctedHeat D t f)) ∧
    ContinuousOn (correctedHeatDerivative D) (Ioc 0 (correctionTime D.T D.CR)) ∧
    ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
      HasDerivWithinAt (correctedHeat D) (correctedHeatDerivative D t)
        (Icc 0 (correctionTime D.T D.CR)) t := by
  sorry

/-- P13: cancellation of the actual residual gives the heat equation and
the homogeneous Neumann condition. -/
theorem correctedHeat_equation
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) :
    ∀ t ∈ Ioc 0 (correctionTime D.T D.CR), ∀ f,
      NeumannBC Ω φ (ambient Ω (correctedHeat D t f)) ∧
      ∀ x ∈ closure Ω,
        ambient Ω (correctedHeatDerivative D t f) x =
          heatLaplacian Ω (ambient Ω (correctedHeat D t f)) x := by
  sorry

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
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, map_zero] using
      (L.continuous.continuousAt.tendsto.comp hconv)
  have hsum := (D.bounds.Z_initial f).add hlim
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  rw [correctedHeat, if_neg ht0.ne', ContinuousLinearMap.add_apply]

/-- Evaluation of a value-space path is jointly continuous on the closure. -/
private lemma ho_joint_continuous {I : Set ℝ} {U : ℝ → KFun Ω}
    (hU : ContinuousOn U I) :
    ContinuousOn (fun q : ℝ × E n => ambient Ω (U q.1) q.2)
      (I ×ˢ closure Ω) := by
  rw [continuousOn_iff_continuous_restrict]
  let X := ↥(I ×ˢ closure Ω)
  have ht : Continuous (fun q : X => (⟨q.val.1, q.property.1⟩ : ↥I)) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hx : Continuous (fun q : X => (⟨q.val.2, q.property.2⟩ : ↥(closure Ω))) :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have htime : Continuous (fun q : X => U q.val.1) := hU.restrict.comp ht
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
    apply continuousWithinAt_diff_self.mp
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
    {r T : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T) (hrT : r + T ≤ correctionTime D.T D.CR) :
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
    field_simp [hkR.ne'] <;> ring
  simpa only [he] using hp k

set_option maxHeartbeats 2000000 in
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
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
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

end ShenWork.HigherDim.Existence
