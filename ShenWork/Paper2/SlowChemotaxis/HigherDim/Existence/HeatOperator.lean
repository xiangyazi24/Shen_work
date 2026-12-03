import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.ParametrixCorrection
import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.HeatComparison

/-!
# The corrected and global Neumann heat operators

P13, H01 and H02. The local operator is an explicit correction of the
approximate kernel. The global operator is an explicit finite composition.
-/

open MeasureTheory Set Filter Topology Laplacian
open scoped BigOperators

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

/-- The Hölder operator norm controls the image of every unit vector. -/
private lemma ho_holder_unit {θ : ℝ} {Q : KFun Ω →L[ℝ] KFun Ω}
    (hQ : HolderOperatorFinite Ω θ Q) {f : KFun Ω} (hf : ‖f‖ ≤ 1) :
    holderNorm Ω θ (ambient Ω (Q f)) ≤ holderOperatorNorm Ω θ Q := by
  obtain ⟨B, hB⟩ := hQ.2
  apply le_csSup (s := insert 0 (holderOperatorValues Ω θ Q))
  · refine ⟨max 0 B, ?_⟩
    intro z hz
    rcases Set.mem_insert_iff.mp hz with h | h
    · rw [h]
      exact le_max_left _ _
    · exact (hB h).trans (le_max_right _ _)
  · exact Set.mem_insert_of_mem _ ⟨f, hf, rfl⟩

/-- Two independently positive time arguments have an integrable mixed majorant.
The fixed Hölder exponent one half gives the two powers three quarters. -/
private lemma ho_mixed_bound (D : ParametrixData Ω φ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ r ∈ Ioc 0 (correctionTime D.T D.CR),
      ∀ s ∈ Ioc 0 (correctionTime D.T D.CR),
        ‖(D.Zd r).comp (volterraQ D.R s)‖ ≤
          M * (r ^ (-(3 / 4 : ℝ)) * s ^ (-(3 / 4 : ℝ))) := by
  obtain ⟨_, hτT, _⟩ := correctionTime_spec D.bounds.time_pos D.bounds.CR_nonneg
  obtain ⟨C, hC, hZ⟩ := D.bounds.Z_holder (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨K, hK, hQ⟩ := volterraQ_holder D (θ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨C * K, mul_nonneg hC hK, ?_⟩
  intro r hr s hs
  obtain ⟨hfinit, hQb⟩ := hQ s hs
  have he₁ : -1 + (1 / 2 : ℝ) / 2 = -(3 / 4 : ℝ) := by norm_num
  have he₂ : -(1 + (1 / 2 : ℝ)) / 2 = -(3 / 4 : ℝ) := by norm_num
  rw [he₂] at hQb
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
  · exact mul_nonneg (mul_nonneg hC hK)
      (mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg hs.1.le _))
  · intro f hf
    have hz := hZ r ⟨hr.1, hr.2.trans hτT⟩
      (volterraQ D.R s f) (hfinit.1 f)
    rw [he₁] at hz
    change ‖D.Zd r (volterraQ D.R s f)‖ ≤ _
    calc
      _ ≤ c2Norm Ω (ambient Ω (D.Z r (volterraQ D.R s f))) +
          ‖D.Zd r (volterraQ D.R s f)‖ :=
        le_add_of_nonneg_left (ho_c2_nonneg _)
      _ ≤ C * r ^ (-(3 / 4 : ℝ)) *
          holderNorm Ω (1 / 2) (ambient Ω (volterraQ D.R s f)) := hz
      _ ≤ C * r ^ (-(3 / 4 : ℝ)) * (K * s ^ (-(3 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          ((ho_holder_unit hfinit hf.le).trans hQb)
          (mul_nonneg hC (Real.rpow_nonneg hr.1.le _))
      _ = _ := by ring

/-- After composition with a fixed correction operator, the initial trace
is convergence in operator norm, not just strong convergence. -/
private lemma ho_composed_initial (D : ParametrixData Ω φ) {s : ℝ}
    (hs : s ∈ Ioc 0 (correctionTime D.T D.CR)) :
    Tendsto (fun r => (D.Z r).comp (volterraQ D.R s))
      (𝓝[>] 0) (𝓝 (volterraQ D.R s)) := by
  obtain ⟨C, hC, hZ⟩ :=
    D.bounds.Z_holder_initial (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨K, hK, hQ⟩ := volterraQ_holder D (θ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hfin, hQb⟩ := hQ s hs
  let B := K * s ^ (-(1 + (1 / 2 : ℝ)) / 2)
  have hB : 0 ≤ B := mul_nonneg hK (Real.rpow_nonneg hs.1.le _)
  have hbound (r : ℝ) (hr : r ∈ Ioc 0 D.T) :
      ‖(D.Z r).comp (volterraQ D.R s) - volterraQ D.R s‖ ≤
        C * r ^ (1 / 4 : ℝ) * B := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm
    · exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hr.1.le _)) hB
    · intro f hf
      change ‖D.Z r (volterraQ D.R s f) - volterraQ D.R s f‖ ≤ _
      have hz := hZ r hr (volterraQ D.R s f) (hfin.1 f)
      have he : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
      rw [he] at hz
      exact hz.trans (mul_le_mul_of_nonneg_left
        ((ho_holder_unit hfin hf.le).trans hQb)
        (mul_nonneg hC (Real.rpow_nonneg hr.1.le _)))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
  · filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0),
      nhdsWithin_le_nhds (Iio_mem_nhds D.bounds.time_pos)] with r hr hrT
    exact hbound r ⟨hr, hrT.le⟩
  · have hc : Continuous (fun r : ℝ => C * r ^ (1 / 4 : ℝ) * B) :=
      (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).mul
        continuous_const
    have hlim := (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    simpa only [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), mul_zero, zero_mul]
      using hlim

/-- The norm of the mixed convolution integrand has an integrable outer
inverse-square-root bound, including for arbitrarily small positive times. -/
private lemma ho_mixed_integral_bound (D : ParametrixData Ω φ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
        IntegrableOn (fun s => (D.Zd (t - s)).comp (volterraQ D.R s)) (Ioo 0 t) ∧
        (∫ s in Ioo 0 t, ‖(D.Zd (t - s)).comp (volterraQ D.R s)‖) ≤
          B * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨M, hM, hm⟩ := ho_mixed_bound D
  let b := singularBeta (3 / 4) (3 / 4)
  have hb : 0 ≤ b := by
    unfold b singularBeta
    exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioo
      (fun s hs => mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
        (Real.rpow_nonneg hs.1.le _)))
  refine ⟨M * b, mul_nonneg hM hb, ?_⟩
  intro t ht
  have hi := (correction_second_derivative_integrable D (θ := 1 / 2)
    (by norm_num) (by norm_num) t ht).2
  refine ⟨hi, ?_⟩
  have hβ := singularBeta_scaling (p := 3 / 4) (q := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht.1
  have hpow : 1 - (3 / 4 : ℝ) - 3 / 4 = -(1 / 2 : ℝ) := by norm_num
  calc
    _ ≤ ∫ s in Ioo 0 t, M * ((t - s) ^ (-(3 / 4 : ℝ)) *
        s ^ (-(3 / 4 : ℝ))) := by
      apply integral_mono_ae hi.norm (hβ.1.const_mul M)
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
      exact hm (t - s) ⟨sub_pos.mpr hs.2,
        (sub_le_self t hs.1.le).trans ht.2⟩ s ⟨hs.1, hs.2.le.trans ht.2⟩
    _ = _ := by rw [integral_const_mul, hβ.2, hpow]; dsimp only [b]; ring

/-- Rescaling to the fixed unit interval allows dominated convergence for the
mixed convolution, even though neither factor has a sufficient separate norm bound. -/
private lemma ho_mixed_continuous (D : ParametrixData Ω φ) :
    ContinuousOn (opConvolution D.Zd (volterraQ D.R))
      (Ioc 0 (correctionTime D.T D.CR)) := by
  let τ := correctionTime D.T D.CR
  obtain ⟨M, hM, hm⟩ := ho_mixed_bound D
  obtain ⟨_, _, hQc, _⟩ := ho_Q_data D
  let F (t s : ℝ) := t ^ (3 / 2 : ℝ) •
    (D.Zd (t - t * s)).comp (volterraQ D.R (t * s))
  have hmem (t : ℝ) (ht : t ∈ Ioc 0 τ) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      t - t * s ∈ Ioc 0 τ ∧ t * s ∈ Ioc 0 τ := by
    have hts : 0 < t * s := mul_pos ht.1 hs.1
    have hts' : t * s < t := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hs.2 ht.1
    exact ⟨⟨sub_pos.mpr hts', (sub_le_self t hts.le).trans ht.2⟩,
      ⟨hts, hts'.le.trans ht.2⟩⟩
  have hc (t : ℝ) (ht : t ∈ Ioc 0 τ) : ContinuousOn (F t) (Ioo 0 1) := by
    have h1 : ContinuousOn (fun s : ℝ => D.Zd (t - t * s)) (Ioo 0 1) :=
      D.bounds.Zd_continuous.comp' (by fun_prop) (fun s hs => (hmem t ht s hs).1.1)
    have h2 : ContinuousOn (fun s : ℝ => volterraQ D.R (t * s)) (Ioo 0 1) :=
      hQc.comp' (by fun_prop) (fun s hs => (hmem t ht s hs).2)
    exact continuousOn_const.smul (h1.clm_comp h2)
  have htc (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ContinuousOn (fun t => F t s) (Ioc 0 τ) := by
    have h1 : ContinuousOn (fun t : ℝ => D.Zd (t - t * s)) (Ioc 0 τ) :=
      D.bounds.Zd_continuous.comp' (by fun_prop) (fun t ht => (hmem t ht s hs).1.1)
    have h2 : ContinuousOn (fun t : ℝ => volterraQ D.R (t * s)) (Ioc 0 τ) :=
      hQc.comp' (by fun_prop) (fun t ht => (hmem t ht s hs).2)
    exact (Real.continuous_rpow_const (by norm_num : 0 ≤ (3 / 2 : ℝ))).continuousOn.smul
      (h1.clm_comp h2)
  have hdom (t : ℝ) (ht : t ∈ Ioc 0 τ) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ‖F t s‖ ≤ M * ((1 - s) ^ (-(3 / 4 : ℝ)) * s ^ (-(3 / 4 : ℝ))) := by
    have h := hmem t ht s hs
    have he : t - t * s = t * (1 - s) := by ring
    have he' : t ^ (3 / 2 : ℝ) * t ^ (-(3 / 4 : ℝ)) *
        t ^ (-(3 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add ht.1, ← Real.rpow_add ht.1]
      have hp : (3 / 2 : ℝ) + -(3 / 4 : ℝ) + -(3 / 4 : ℝ) = 0 := by norm_num
      rw [hp, Real.rpow_zero]
    dsimp only [F]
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
  have hi := (singularBeta_scaling (p := 3 / 4) (q := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one).1.const_mul M
  letI : SecondCountableTopologyEither ℝ (KFun Ω →L[ℝ] KFun Ω) :=
    ⟨Or.inl (inferInstance : SecondCountableTopology ℝ)⟩
  have hcont : ContinuousOn (fun t => ∫ s in Ioo (0 : ℝ) 1, F t s) (Ioc 0 τ) :=
    continuousOn_of_dominated
      (fun t ht => (hc t ht).aestronglyMeasurable measurableSet_Ioo)
      (fun t ht => ae_restrict_of_forall_mem measurableSet_Ioo (hdom t ht))
      hi (ae_restrict_of_forall_mem measurableSet_Ioo htc)
  have hp : ContinuousOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc 0 τ) :=
    continuous_id.continuousOn.rpow_const (fun _ ht => Or.inl ht.1.ne')
  apply (hp.smul hcont).congr
  intro t ht
  let g : ℝ → KFun Ω →L[ℝ] KFun Ω :=
    fun s => (D.Zd (t - s)).comp (volterraQ D.R s)
  have he : opConvolution D.Zd (volterraQ D.R) t =
      t • (∫ s in Ioo (0 : ℝ) 1, g (t * s)) := by
    change (∫ s in Ioo 0 t, g s) = _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simpa only [mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) g t).symm
  change opConvolution D.Zd (volterraQ D.R) t =
    t ^ (-(1 / 2 : ℝ)) • (∫ s in Ioo (0 : ℝ) 1, t ^ (3 / 2 : ℝ) • g (t * s))
  rw [he, integral_smul, smul_smul, ← Real.rpow_add ht.1]
  have hpow : -(1 / 2 : ℝ) + 3 / 2 = 1 := by norm_num
  rw [hpow, Real.rpow_one]

/-- The open time triangle for the moving-endpoint convolution. -/
private def ho_timeTriangle (t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo 0 t ∧ p.2 ∈ Ioo 0 p.1}

/-- The time triangle is open in the product topology. -/
private lemma ho_timeTriangle_isOpen (t : ℝ) : IsOpen (ho_timeTriangle t) := by
  change IsOpen ({p : ℝ × ℝ | p.1 ∈ Ioo 0 t} ∩
    ({p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.2 < p.1}))
  exact (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_fst))

/-- Extension of an integrand by zero outside the open time triangle. -/
private def ho_triangleIntegrand {V : Type*} [Zero V]
    (t : ℝ) (F : ℝ × ℝ → V) : ℝ × ℝ → V :=
  (ho_timeTriangle t).indicator F

/-- A section at a time inside the outer interval is an initial-interval indicator. -/
private lemma ho_triangle_row {V : Type*} [Zero V]
    (F : ℝ × ℝ → V) {t v : ℝ} (hv : v ∈ Ioo 0 t) :
    (fun s => ho_triangleIntegrand t F (v, s)) =
      (Ioo 0 v).indicator (fun s => F (v, s)) := by
  funext s
  have he : (v, s) ∈ ho_timeTriangle t ↔ s ∈ Ioo 0 v :=
    ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
  change (ho_timeTriangle t).indicator F (v, s) = _
  by_cases hs : s ∈ Ioo 0 v
  · rw [indicator_of_mem (he.mpr hs), indicator_of_mem hs]
  · rw [indicator_of_notMem (fun h => hs (he.mp h)), indicator_of_notMem hs]

/-- A section at a time outside the outer interval vanishes. -/
private lemma ho_triangle_row_zero {V : Type*} [Zero V]
    (F : ℝ × ℝ → V) {t v : ℝ} (hv : v ∉ Ioo 0 t) :
    (fun s => ho_triangleIntegrand t F (v, s)) = fun _ => 0 := by
  funext s
  exact indicator_of_notMem
    (fun h : (v, s) ∈ ho_timeTriangle t => hv h.1) F

/-- At a source time inside the interval, the other section is supported
between the source time and the outer endpoint. -/
private lemma ho_triangle_column {V : Type*} [Zero V]
    (F : ℝ × ℝ → V) {t s : ℝ} (hs : s ∈ Ioo 0 t) :
    (fun v => ho_triangleIntegrand t F (v, s)) =
      (Ioo s t).indicator (fun v => F (v, s)) := by
  funext v
  have he : (v, s) ∈ ho_timeTriangle t ↔ v ∈ Ioo s t := by
    constructor
    · intro h
      exact ⟨h.2.2, h.1.2⟩
    · intro h
      exact ⟨⟨hs.1.trans h.1, h.2⟩, ⟨hs.1, h.1⟩⟩
  change (ho_timeTriangle t).indicator F (v, s) = _
  by_cases hv : v ∈ Ioo s t
  · rw [indicator_of_mem (he.mpr hv), indicator_of_mem hv]
  · rw [indicator_of_notMem (fun h => hv (he.mp h)), indicator_of_notMem hv]

/-- No source time outside the outer interval contributes to the triangle. -/
private lemma ho_triangle_column_zero {V : Type*} [Zero V]
    (F : ℝ × ℝ → V) {t s : ℝ} (hs : s ∉ Ioo 0 t) :
    (fun v => ho_triangleIntegrand t F (v, s)) = fun _ => 0 := by
  funext v
  exact indicator_of_notMem
    (fun h : (v, s) ∈ ho_timeTriangle t => hs ⟨h.2.1, h.2.2.trans h.1.2⟩) F

/-- Taking the norm of a section commutes with its zero extension. -/
private lemma ho_triangle_row_norm {V : Type*} [NormedAddCommGroup V]
    (F : ℝ × ℝ → V) {t v : ℝ} (hv : v ∈ Ioo 0 t) :
    (fun s => ‖ho_triangleIntegrand t F (v, s)‖) =
      (Ioo 0 v).indicator (fun s => ‖F (v, s)‖) := by
  funext s
  have hh := congrFun (ho_triangle_row F hv) s
  rw [hh]
  by_cases hs : s ∈ Ioo 0 v
  · rw [indicator_of_mem hs, indicator_of_mem hs]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, norm_zero]

/-- A continuous integrand on the open triangle has a strongly measurable
zero extension, even when its target is not second countable. -/
private lemma ho_triangle_aestronglyMeasurable {V : Type*} [NormedAddCommGroup V]
    {t : ℝ} (F : ℝ × ℝ → V) (hF : ContinuousOn F (ho_timeTriangle t)) :
    AEStronglyMeasurable (ho_triangleIntegrand t F)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  letI : SecondCountableTopologyEither (ℝ × ℝ) V :=
    ⟨Or.inl (inferInstance : SecondCountableTopology (ℝ × ℝ))⟩
  have hU : MeasurableSet (ho_timeTriangle t) := (ho_timeTriangle_isOpen t).measurableSet
  change AEStronglyMeasurable ((ho_timeTriangle t).indicator F)
    ((volume : Measure ℝ).prod (volume : Measure ℝ))
  exact (aestronglyMeasurable_indicator_iff hU).2 (hF.aestronglyMeasurable hU)

/-- Row integrability and an integrable bound on the row norm integrals
give Bochner integrability on the entire time triangle. -/
private lemma ho_triangle_integrable {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {t : ℝ} (F : ℝ × ℝ → V) (g : ℝ → ℝ)
    (hF : ContinuousOn F (ho_timeTriangle t))
    (hg : IntegrableOn g (Ioo 0 t))
    (hrows : ∀ v ∈ Ioo 0 t,
      IntegrableOn (fun s => F (v, s)) (Ioo 0 v) ∧
      (∫ s in Ioo 0 v, ‖F (v, s)‖) ≤ g v) :
    Integrable (ho_triangleIntegrand t F)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  classical
  let μ : Measure ℝ := volume
  let J : ℝ × ℝ → V := ho_triangleIntegrand t F
  have hJm : AEStronglyMeasurable J (μ.prod μ) :=
    ho_triangle_aestronglyMeasurable F hF
  have hdomi : Integrable ((Ioo 0 t).indicator g) μ :=
    (integrable_indicator_iff measurableSet_Ioo).2 hg
  change Integrable J (μ.prod μ)
  apply (integrable_prod_iff hJm).2
  refine ⟨Eventually.of_forall ?_, ?_⟩
  · intro v
    change Integrable (fun s => ho_triangleIntegrand t F (v, s)) μ
    by_cases hv : v ∈ Ioo 0 t
    · rw [ho_triangle_row F hv]
      exact (integrable_indicator_iff measurableSet_Ioo).2 (hrows v hv).1
    · rw [ho_triangle_row_zero F hv]
      exact integrable_zero _ _ _
  · apply hdomi.mono' hJm.norm.integral_prod_right'
    apply Eventually.of_forall
    intro v
    change ‖(∫ s, ‖ho_triangleIntegrand t F (v, s)‖ ∂μ)‖ ≤
      (Ioo 0 t).indicator g v
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    by_cases hv : v ∈ Ioo 0 t
    · rw [indicator_of_mem hv, ho_triangle_row_norm F hv,
        integral_indicator measurableSet_Ioo]
      exact (hrows v hv).2
    · rw [indicator_of_notMem hv]
      have he : (fun s => ‖ho_triangleIntegrand t F (v, s)‖) =
          fun _ => (0 : ℝ) := by
        funext s
        rw [congrFun (ho_triangle_row_zero F hv) s, norm_zero]
      rw [he, integral_zero]

/-- Fubini on a Bochner-integrable time triangle, with the column integral
specified whenever that column is integrable. No pointwise integrability
of all columns is required. -/
private lemma ho_triangle_fubini {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {t : ℝ} (F : ℝ × ℝ → V) (H : ℝ → V)
    (hJi : Integrable (ho_triangleIntegrand t F)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    (hcolumn : ∀ s ∈ Ioo 0 t,
      IntegrableOn (fun v => F (v, s)) (Ioo s t) →
      ((∫ v in Ioo s t, F (v, s)) : V) = H s) :
    ((∫ v in Ioo 0 t, (∫ s in Ioo 0 v, F (v, s) : V)) : V) =
      ∫ s in Ioo 0 t, H s := by
  classical
  let μ : Measure ℝ := volume
  let J : ℝ × ℝ → V := ho_triangleIntegrand t F
  have hJ : Integrable J (μ.prod μ) := hJi
  have houter : (fun v => ((∫ s, J (v, s) ∂μ : V))) =
      (Ioo 0 t).indicator (fun v => ((∫ s in Ioo 0 v, F (v, s) : V))) := by
    funext v
    change (∫ s, ho_triangleIntegrand t F (v, s) ∂μ) = _
    by_cases hv : v ∈ Ioo 0 t
    · rw [ho_triangle_row F hv, integral_indicator measurableSet_Ioo, indicator_of_mem hv]
    · rw [ho_triangle_row_zero F hv, integral_zero, indicator_of_notMem hv]
  have hinner : (fun s => ((∫ v, J (v, s) ∂μ : V))) =ᵐ[μ]
      (Ioo 0 t).indicator H := by
    filter_upwards [hJ.prod_left_ae] with s hsi
    change Integrable (fun v => ho_triangleIntegrand t F (v, s)) μ at hsi
    change (∫ v, ho_triangleIntegrand t F (v, s) ∂μ) = _
    by_cases hs : s ∈ Ioo 0 t
    · rw [ho_triangle_column F hs] at hsi
      have hi : IntegrableOn (fun v => F (v, s)) (Ioo s t) :=
        (integrable_indicator_iff measurableSet_Ioo).1 hsi
      rw [ho_triangle_column F hs, integral_indicator measurableSet_Ioo, indicator_of_mem hs]
      exact hcolumn s hs hi
    · rw [ho_triangle_column_zero F hs, integral_zero, indicator_of_notMem hs]
  have hswap : ((∫ v, (∫ s, J (v, s) ∂μ) ∂μ) : V) =
      ∫ s, (∫ v, J (v, s) ∂μ) ∂μ :=
    (integral_prod J hJ).symm.trans (integral_prod_symm J hJ)
  rw [houter, integral_indicator measurableSet_Ioo, integral_congr_ae hinner,
    integral_indicator measurableSet_Ioo] at hswap
  exact hswap

/-- The inverse-square-root time singularity is integrable at zero. -/
private lemma ho_halfPower_integrable {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ))) (Ioo 0 t) := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).1
  exact ShenWork.PDE.rpow_neg_intervalIntegrable (by norm_num)

/-- The mixed kernel on the two independent time coordinates. -/
private def ho_correctionKernel (D : ParametrixData Ω φ) :
    ℝ × ℝ → (KFun Ω →L[ℝ] KFun Ω) :=
  fun p => (D.Zd (p.1 - p.2)).comp (volterraQ D.R p.2)

/-- Both time arguments of the mixed kernel lie in their continuity domains
on the open triangle. -/
private lemma ho_correctionKernel_continuous (D : ParametrixData Ω φ) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) :
    ContinuousOn (ho_correctionKernel D) (ho_timeTriangle t) := by
  obtain ⟨_, _, hQc, _⟩ := ho_Q_data D
  have h1 : ContinuousOn
      (fun p : ℝ × ℝ => (D.Zd (p.1 - p.2) : KFun Ω →L[ℝ] KFun Ω))
      (ho_timeTriangle t) :=
    D.bounds.Zd_continuous.comp' (continuous_fst.sub continuous_snd).continuousOn
      (fun p hp => sub_pos.mpr hp.2.2)
  have h2 : ContinuousOn
      (fun p : ℝ × ℝ => (volterraQ D.R p.2 : KFun Ω →L[ℝ] KFun Ω))
      (ho_timeTriangle t) :=
    hQc.comp' continuous_snd.continuousOn
      (fun p hp => ⟨hp.2.1, hp.2.2.le.trans (hp.1.2.le.trans ht.2)⟩)
  unfold ho_correctionKernel
  exact h1.clm_comp h2

/-- The mixed kernel is Bochner integrable on the time triangle by its
inverse-square-root outer majorant. -/
private lemma ho_correctionKernel_integrable (D : ParametrixData Ω φ) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) :
    Integrable (ho_triangleIntegrand t (ho_correctionKernel D))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  obtain ⟨M, _, hm⟩ := ho_mixed_integral_bound D
  apply ho_triangle_integrable (V := KFun Ω →L[ℝ] KFun Ω)
    (ho_correctionKernel D) (fun v => M * v ^ (-(1 / 2 : ℝ)))
    (ho_correctionKernel_continuous D ht) ((ho_halfPower_integrable ht.1).const_mul M)
  intro v hv
  exact hm v ⟨hv.1, hv.2.le.trans ht.2⟩

/-- Subtracting the left endpoint takes the right-hand filter to the
right-hand filter at zero. -/
private lemma ho_sub_tendsto_right (s : ℝ) :
    Tendsto (fun v : ℝ => v - s) (𝓝[>] s) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun v : ℝ => v - s) s :=
      continuous_id.continuousAt.sub continuousAt_const
    have hlim : Tendsto (fun v : ℝ => v - s) (𝓝[>] s) (𝓝 (s - s)) :=
      hc.continuousWithinAt
    simpa only [sub_self] using hlim
  · filter_upwards [self_mem_nhdsWithin] with v hv
    change s < v at hv
    change 0 < v - s
    exact sub_pos.mpr hv

/-- The derivative of an operator family translated in time and composed
on the right with a time-independent operator. -/
private lemma ho_comp_time_hasDerivAt {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Z : ℝ → (X →L[ℝ] X)) (A B : X →L[ℝ] X) {s v : ℝ}
    (hZ : HasDerivAt Z B (v - s)) :
    HasDerivAt (fun u : ℝ => ((Z (u - s)).comp A : X →L[ℝ] X))
      (B.comp A) v := by
  let L : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) :=
    (ContinuousLinearMap.compL ℝ X X X).flip A
  have ha : HasDerivAt (fun u : ℝ => u - s) 1 v :=
    (hasDerivAt_id' v).sub_const s
  have hb := hZ.scomp v ha
  have hc : HasDerivAt (fun u : ℝ => (Z (u - s) : X →L[ℝ] X)) B v := by
    simpa only [Function.comp_def, one_smul] using hb
  exact L.hasFDerivAt.comp_hasDerivAt v hc

/-- The fundamental theorem on an open time interval, using the composed
initial trace at its left endpoint and positive-time differentiability
at its right endpoint. -/
private lemma ho_comp_integral_eq_sub {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Z Zd : ℝ → (X →L[ℝ] X)) (A : X →L[ℝ] X) {s t : ℝ}
    (hst : s < t)
    (hZ : ∀ r : ℝ, 0 < r → HasDerivAt Z (Zd r) r)
    (hinit : Tendsto (fun r => (Z r).comp A) (𝓝[>] 0) (𝓝 A))
    (hi : IntegrableOn (fun v => (Zd (v - s)).comp A) (Ioo s t)) :
    ((∫ v in Ioo s t, (Zd (v - s)).comp A) : X →L[ℝ] X) =
      (Z (t - s)).comp A - A := by
  have hii : IntervalIntegrable
      (fun v : ℝ => ((Zd (v - s)).comp A : X →L[ℝ] X)) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).2 hi
  have hd (v : ℝ) (hv : v ∈ Ioo s t) :
      HasDerivAt (fun u : ℝ => ((Z (u - s)).comp A : X →L[ℝ] X))
        ((Zd (v - s)).comp A) v :=
    ho_comp_time_hasDerivAt Z A (Zd (v - s)) (hZ (v - s) (sub_pos.mpr hv.1))
  have hleft : Tendsto (fun v : ℝ => ((Z (v - s)).comp A : X →L[ℝ] X))
      (𝓝[>] s) (𝓝 A) :=
    hinit.comp (ho_sub_tendsto_right s)
  have hright : Tendsto (fun v : ℝ => ((Z (v - s)).comp A : X →L[ℝ] X))
      (𝓝[<] t) (𝓝 ((Z (t - s)).comp A)) :=
    (ho_comp_time_hasDerivAt Z A (Zd (t - s))
      (hZ (t - s) (sub_pos.mpr hst))).continuousAt.continuousWithinAt
  have he : ((∫ v in s..t, (Zd (v - s)).comp A) : X →L[ℝ] X) =
      (Z (t - s)).comp A - A :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hst hd hii hleft hright
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst.le]
  exact he

/-- Each integrable column of the mixed kernel has the endpoint difference
given by the approximate operator and its composed initial trace. -/
private lemma ho_correction_column_integral (D : ParametrixData Ω φ) {t s : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) (hs : s ∈ Ioo 0 t)
    (hi : IntegrableOn (fun v => ho_correctionKernel D (v, s)) (Ioo s t)) :
    ((∫ v in Ioo s t, ho_correctionKernel D (v, s)) : KFun Ω →L[ℝ] KFun Ω) =
      (D.Z (t - s)).comp (volterraQ D.R s) - volterraQ D.R s := by
  have hsτ : s ∈ Ioc 0 (correctionTime D.T D.CR) :=
    ⟨hs.1, hs.2.le.trans ht.2⟩
  change IntegrableOn
    (fun v : ℝ => (D.Zd (v - s)).comp (volterraQ D.R s)) (Ioo s t) at hi
  change ((∫ v in Ioo s t, (D.Zd (v - s)).comp (volterraQ D.R s)) :
    KFun Ω →L[ℝ] KFun Ω) = _
  exact ho_comp_integral_eq_sub (X := KFun Ω) D.Z D.Zd (volterraQ D.R s)
    hs.2 D.bounds.Z_hasDeriv (ho_composed_initial D hsτ) hi

/-- Swapping the triangle integral gives the integral of the column
endpoint difference. -/
private lemma ho_correction_triangle_swap (D : ParametrixData Ω φ) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) :
    ((∫ v in Ioo 0 t, opConvolution D.Zd (volterraQ D.R) v) :
      KFun Ω →L[ℝ] KFun Ω) =
      ∫ s in Ioo 0 t, (D.Z (t - s)).comp (volterraQ D.R s) - volterraQ D.R s := by
  change ((∫ v in Ioo 0 t, (∫ s in Ioo 0 v, ho_correctionKernel D (v, s) :
    KFun Ω →L[ℝ] KFun Ω)) : KFun Ω →L[ℝ] KFun Ω) = _
  exact ho_triangle_fubini (V := KFun Ω →L[ℝ] KFun Ω)
    (ho_correctionKernel D)
    (fun s => (D.Z (t - s)).comp (volterraQ D.R s) - volterraQ D.R s)
    (ho_correctionKernel_integrable D ht)
    (fun s hs hi => ho_correction_column_integral D ht hs hi)

/-- The un-differentiated operator convolution has an integrable source. -/
private lemma ho_correction_Z_integrable (D : ParametrixData Ω φ) {t : ℝ}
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

/-- The correction operator itself is integrable on the initial interval. -/
private lemma ho_correction_Q_integrable (D : ParametrixData Ω φ) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) :
    IntegrableOn (volterraQ D.R) (Ioo 0 t) := by
  obtain ⟨B, _, hQc, hQb⟩ := ho_Q_data D
  exact ((ho_halfPower_integrable ht.1).const_mul B).mono'
    ((hQc.mono (fun _ hs => ⟨hs.1, hs.2.le.trans ht.2⟩)).aestronglyMeasurable
      measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo
      (fun s hs => hQb s ⟨hs.1, hs.2.le.trans ht.2⟩))

/-- The mixed convolution is integrable as a function of its outer time. -/
private lemma ho_correction_mixed_integrable (D : ParametrixData Ω φ) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) :
    IntegrableOn (opConvolution D.Zd (volterraQ D.R)) (Ioo 0 t) := by
  obtain ⟨M, _, hm⟩ := ho_mixed_integral_bound D
  apply ((ho_halfPower_integrable ht.1).const_mul M).mono'
    (((ho_mixed_continuous D).mono
      (fun _ hv => ⟨hv.1, hv.2.le.trans ht.2⟩)).aestronglyMeasurable measurableSet_Ioo)
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun v hv => ?_
  change ‖((∫ s in Ioo 0 v, (D.Zd (v - s)).comp (volterraQ D.R s)) :
    KFun Ω →L[ℝ] KFun Ω)‖ ≤ M * v ^ (-(1 / 2 : ℝ))
  exact (norm_integral_le_integral_norm _).trans (hm v ⟨hv.1, hv.2.le.trans ht.2⟩).2

/-- An integral of a difference can be rearranged as an interval integral
of a sum when each of the three terms is Bochner integrable. -/
private lemma ho_integral_primitive_of_sub {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (P Q C : ℝ → V) {t : ℝ} (ht : 0 ≤ t)
    (hPi : IntegrableOn P (Ioo 0 t)) (hQi : IntegrableOn Q (Ioo 0 t))
    (hCi : IntegrableOn C (Ioo 0 t))
    (hswap : ((∫ v in Ioo 0 t, C v) : V) =
      ∫ s in Ioo 0 t, P s - Q s) :
    ((∫ s in Ioo 0 t, P s) : V) = ∫ v in (0 : ℝ)..t, Q v + C v := by
  rw [integral_sub hPi hQi] at hswap
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
    integral_add hQi hCi]
  exact (sub_eq_iff_eq_add.mp hswap.symm).trans (add_comm _ _)

/-- The moving-endpoint primitive identity follows by applying the fundamental
theorem to each source time and swapping the resulting triangular integral. -/
private lemma ho_correction_primitive (D : ParametrixData Ω φ) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) :
    opConvolution D.Z (volterraQ D.R) t =
      ∫ v in (0 : ℝ)..t, volterraQ D.R v + opConvolution D.Zd (volterraQ D.R) v := by
  let P : ℝ → (KFun Ω →L[ℝ] KFun Ω) :=
    fun s => (D.Z (t - s)).comp (volterraQ D.R s)
  let Q : ℝ → (KFun Ω →L[ℝ] KFun Ω) := volterraQ D.R
  let C : ℝ → (KFun Ω →L[ℝ] KFun Ω) := opConvolution D.Zd Q
  have hPi : IntegrableOn P (Ioo 0 t) := ho_correction_Z_integrable D ht
  have hQi : IntegrableOn Q (Ioo 0 t) := ho_correction_Q_integrable D ht
  have hCi : IntegrableOn C (Ioo 0 t) := ho_correction_mixed_integrable D ht
  have hswap : ((∫ v in Ioo 0 t, C v) : KFun Ω →L[ℝ] KFun Ω) =
      ∫ s in Ioo 0 t, P s - Q s :=
    ho_correction_triangle_swap D ht
  change ((∫ s in Ioo 0 t, P s) : KFun Ω →L[ℝ] KFun Ω) =
    ∫ v in (0 : ℝ)..t, Q v + C v
  exact ho_integral_primitive_of_sub (V := KFun Ω →L[ℝ] KFun Ω)
    P Q C ht.1.le hPi hQi hCi hswap

/-- P13: the moving-endpoint derivative, proved in operator norm using the
Hölder image of the correction at the moving endpoint. -/
theorem correction_hasDerivWithinAt
    (D : ParametrixData Ω φ) :
    ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
      HasDerivWithinAt
        (opConvolution D.Z (volterraQ D.R))
        (volterraQ D.R t + opConvolution D.Zd (volterraQ D.R) t)
        (Icc 0 (correctionTime D.T D.CR)) t := by
  intro t ht
  let τ := correctionTime D.T D.CR
  let Q := volterraQ D.R
  let G : ℝ → KFun Ω →L[ℝ] KFun Ω :=
    fun u => Q u + opConvolution D.Zd Q u
  obtain ⟨B, hB, hQc, hQb⟩ := ho_Q_data D
  obtain ⟨M, hM, hm⟩ := ho_mixed_integral_bound D
  have hGc : ContinuousOn G (Ioc 0 τ) := hQc.add (ho_mixed_continuous D)
  have hGi : IntegrableOn G (Ioo 0 t) := by
    have hpow : IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ))) (Ioo 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).1
        (ShenWork.PDE.rpow_neg_intervalIntegrable (by norm_num))
    apply (hpow.const_mul (B + M)).mono'
      ((hGc.mono (fun _ hv => ⟨hv.1, hv.2.le.trans ht.2⟩)).aestronglyMeasurable
        measurableSet_Ioo)
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun v hv => ?_
    have hvt : v ∈ Ioc 0 τ := ⟨hv.1, hv.2.le.trans ht.2⟩
    have hconv : ‖opConvolution D.Zd Q v‖ ≤ M * v ^ (-(1 / 2 : ℝ)) :=
      (norm_integral_le_integral_norm _).trans (hm v hvt).2
    calc
      ‖G v‖ ≤ ‖Q v‖ + ‖opConvolution D.Zd Q v‖ := norm_add_le _ _
      _ ≤ B * v ^ (-(1 / 2 : ℝ)) + M * v ^ (-(1 / 2 : ℝ)) :=
        add_le_add (hQb v hvt) hconv
      _ = _ := by ring
  have hI : IntervalIntegrable G volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).2 hGi
  have hev : Ioc (0 : ℝ) τ ∈ 𝓝[Icc 0 τ] t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ht.1)]
      with u hu hu0
    exact ⟨hu0, hu.2⟩
  have hc : ContinuousWithinAt G (Icc 0 τ) t := by
    apply (hGc t ht).mono_of_mem_nhdsWithin hev
  have hmeas : StronglyMeasurableAtFilter G (𝓝[Icc 0 τ] t) :=
    ⟨Ioc 0 τ, hev, hGc.aestronglyMeasurable measurableSet_Ioc⟩
  letI : Fact (t ∈ Icc 0 τ) := ⟨⟨ht.1.le, ht.2⟩⟩
  have hd : HasDerivWithinAt (fun u => ∫ v in (0 : ℝ)..u, G v) (G t) (Icc 0 τ) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hI hmeas hc
  apply hd.congr_of_eventuallyEq
  · filter_upwards [hev] with u hu
    exact ho_correction_primitive D hu
  · exact ho_correction_primitive D ht

/-- The first jet trace on the compact closure. -/
private abbrev ho_First (Ω : Set (E n)) :=
  BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] ℝ)

/-- The second jet trace on the compact closure. -/
private abbrev ho_Second (Ω : Set (E n)) :=
  BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] (E n →L[ℝ] ℝ))

/-- The ambient Banach space of value, first-jet and second-jet traces. -/
private abbrev ho_Jets (Ω : Set (E n)) := KFun Ω × ho_First Ω × ho_Second Ω

/-- Cache the existing product normed-group instance for the three jet traces. -/
local instance (priority := 2000) ho_jets_normedGroup (Ω : Set (E n)) :
    NormedAddCommGroup (ho_Jets Ω) :=
  Prod.normedAddCommGroup

/-- Cache the canonical seminormed product structure as well. -/
local instance (priority := 2000) ho_jets_seminormedGroup (Ω : Set (E n)) :
    SeminormedAddCommGroup (ho_Jets Ω) :=
  Prod.seminormedAddCommGroup

/-- Use the existing real product normed-space instance directly. -/
local instance (priority := 2000) ho_jets_normedSpace (Ω : Set (E n)) :
    NormedSpace ℝ (ho_Jets Ω) :=
  Prod.normedSpace

/-- Resolve metric separation before specializing to the concrete jet product. -/
private lemma ho_metric_t2 {X : Type*} [MetricSpace X] : T2Space X :=
  inferInstance

/-- Resolve continuity of addition on an abstract seminormed group. -/
private lemma ho_seminormed_continuousAdd {X : Type*} [SeminormedAddCommGroup X] :
    ContinuousAdd X :=
  inferInstance

/-- Resolve continuity of scalar multiplication on an abstract real normed space. -/
private lemma ho_normed_continuousSMul {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] : ContinuousSMul ℝ X :=
  inferInstance

/-- The jet product is Hausdorff for its existing metric topology. -/
local instance (priority := 2000) ho_jets_t2 (Ω : Set (E n)) :
    T2Space (ho_Jets Ω) :=
  @ho_metric_t2 (ho_Jets Ω) (ho_jets_normedGroup Ω).toMetricSpace

/-- The zero extension commutes with addition. -/
private lemma ho_ambient_add (u v : KFun Ω) :
    ambient Ω (u + v) = fun x => ambient Ω u x + ambient Ω v x := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]

/-- The zero extension commutes with scalar multiplication. -/
private lemma ho_ambient_smul (a : ℝ) (u : KFun Ω) :
    ambient Ω (a • u) = fun x => a • ambient Ω u x := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]

/-- The zero extension of zero is zero. -/
private lemma ho_ambient_zero : ambient Ω (0 : KFun Ω) = 0 := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]

/-- Compatible jet triples satisfying the homogeneous boundary condition. -/
private def ho_good (φ : Scalar n) (a : ho_Jets Ω) : Prop :=
  C2Regular Ω (ambient Ω a.1) ∧
    NeumannBC Ω φ (ambient Ω a.1) ∧
    (∀ x : ↥(closure Ω), a.2.1 x = dWithin Ω (ambient Ω a.1) x) ∧
    (∀ x : ↥(closure Ω), a.2.2 x = d2Within Ω (ambient Ω a.1) x)

/-- Compatible first jets are additive. -/
private lemma ho_first_add (hΩ : IsSmoothBoundedDomain Ω φ)
    {u v : KFun Ω} (hu : C2Regular Ω (ambient Ω u))
    (hv : C2Regular Ω (ambient Ω v)) :
    EqOn (dWithin Ω (ambient Ω (u + v)))
      (fun x => dWithin Ω (ambient Ω u) x + dWithin Ω (ambient Ω v) x)
      (closure Ω) := by
  intro x hx
  rw [ho_ambient_add]
  have hu' : ContDiffOn ℝ 1 (ambient Ω u) (closure Ω) := hu.1.of_le (by norm_num)
  have hv' : ContDiffOn ℝ 1 (ambient Ω v) (closure Ω) := hv.1.of_le (by norm_num)
  exact fderivWithin_fun_add (uniqueDiffOn_closure hΩ x hx)
    (hu'.differentiableOn_one x hx) (hv'.differentiableOn_one x hx)

/-- Compatible second jets are additive. -/
private lemma ho_second_add (hΩ : IsSmoothBoundedDomain Ω φ)
    {u v : KFun Ω} (hu : C2Regular Ω (ambient Ω u))
    (hv : C2Regular Ω (ambient Ω v)) :
    EqOn (d2Within Ω (ambient Ω (u + v)))
      (fun x => d2Within Ω (ambient Ω u) x + d2Within Ω (ambient Ω v) x)
      (closure Ω) := by
  intro x hx
  have hu' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω u)) (closure Ω) :=
    hu.1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  have hv' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω v)) (closure Ω) :=
    hv.1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  unfold d2Within
  rw [fderivWithin_congr' (𝕜 := ℝ) (ho_first_add hΩ hu hv) hx]
  exact fderivWithin_fun_add (uniqueDiffOn_closure hΩ x hx)
    (hu'.differentiableOn_one x hx) (hv'.differentiableOn_one x hx)

/-- Compatible first jets commute with scalar multiplication. -/
private lemma ho_first_smul (hΩ : IsSmoothBoundedDomain Ω φ)
    (a : ℝ) {u : KFun Ω} (hu : C2Regular Ω (ambient Ω u)) :
    EqOn (dWithin Ω (ambient Ω (a • u)))
      (fun x => a • dWithin Ω (ambient Ω u) x) (closure Ω) := by
  intro x hx
  rw [ho_ambient_smul]
  have hu' : ContDiffOn ℝ 1 (ambient Ω u) (closure Ω) := hu.1.of_le (by norm_num)
  exact fderivWithin_fun_const_smul (uniqueDiffOn_closure hΩ x hx)
    (hu'.differentiableOn_one x hx) a

/-- Compatible second jets commute with scalar multiplication. -/
private lemma ho_second_smul (hΩ : IsSmoothBoundedDomain Ω φ)
    (a : ℝ) {u : KFun Ω} (hu : C2Regular Ω (ambient Ω u)) :
    EqOn (d2Within Ω (ambient Ω (a • u)))
      (fun x => a • d2Within Ω (ambient Ω u) x) (closure Ω) := by
  intro x hx
  have hu' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω u)) (closure Ω) :=
    hu.1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  unfold d2Within
  rw [fderivWithin_congr' (𝕜 := ℝ) (ho_first_smul hΩ a hu) hx]
  exact fderivWithin_fun_const_smul (uniqueDiffOn_closure hΩ x hx)
    (hu'.differentiableOn_one x hx) a

/-- The zero triple has compatible jets and zero boundary derivative. -/
private lemma ho_good_zero (hΩ : IsSmoothBoundedDomain Ω φ) :
    ho_good φ (0 : ho_Jets Ω) := by
  have hr : C2Regular Ω (ambient Ω (0 : KFun Ω)) := by
    apply c2Regular_of_contDiffOn hΩ
    rw [ho_ambient_zero]
    exact contDiffOn_const
  have h1 : dWithin Ω (ambient Ω (0 : KFun Ω)) = 0 := by
    rw [ho_ambient_zero]
    change fderivWithin ℝ (0 : E n → ℝ) (closure Ω) = 0
    exact fderivWithin_zero
  have h2 : d2Within Ω (ambient Ω (0 : KFun Ω)) = 0 := by
    unfold d2Within
    rw [h1]
    change fderivWithin ℝ (0 : E n → (E n →L[ℝ] ℝ)) (closure Ω) = 0
    exact fderivWithin_zero
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro x hx
    change dWithin Ω (ambient Ω (0 : KFun Ω)) x (gradient φ x) = 0
    rw [h1]
    simp
  · intro x
    change (0 : ho_First Ω) x = dWithin Ω (ambient Ω (0 : KFun Ω)) x
    (rw [h1]; rfl)
  · intro x
    change (0 : ho_Second Ω) x = d2Within Ω (ambient Ω (0 : KFun Ω)) x
    (rw [h2]; rfl)

/-- Compatible triples with zero normal derivative are closed under addition. -/
private lemma ho_good_add (hΩ : IsSmoothBoundedDomain Ω φ)
    {a b : ho_Jets Ω} (ha : ho_good φ a) (hb : ho_good φ b) :
    ho_good φ (a + b) := by
  have h1 := ho_first_add hΩ ha.1 hb.1
  have h2 := ho_second_add hΩ ha.1 hb.1
  have hr : C2Regular Ω (ambient Ω (a.1 + b.1)) := by
    apply c2Regular_of_contDiffOn hΩ
    rw [ho_ambient_add]
    exact ha.1.1.add hb.1.1
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro x hx
    change dWithin Ω (ambient Ω (a.1 + b.1)) x (gradient φ x) = 0
    rw [h1 (frontier_subset_closure hx), ContinuousLinearMap.add_apply]
    have ha' : dWithin Ω (ambient Ω a.1) x (gradient φ x) = 0 := ha.2.1 x hx
    have hb' : dWithin Ω (ambient Ω b.1) x (gradient φ x) = 0 := hb.2.1 x hx
    rw [ha', hb', add_zero]
  · intro x
    change a.2.1 x + b.2.1 x = dWithin Ω (ambient Ω (a.1 + b.1)) x
    rw [ha.2.2.1 x, hb.2.2.1 x, h1 x.2]
  · intro x
    change a.2.2 x + b.2.2 x = d2Within Ω (ambient Ω (a.1 + b.1)) x
    rw [ha.2.2.2 x, hb.2.2.2 x, h2 x.2]

/-- Compatible triples with zero normal derivative are closed under scaling. -/
private lemma ho_good_smul (hΩ : IsSmoothBoundedDomain Ω φ)
    (c : ℝ) {a : ho_Jets Ω} (ha : ho_good φ a) : ho_good φ (c • a) := by
  have h1 := ho_first_smul hΩ c ha.1
  have h2 := ho_second_smul hΩ c ha.1
  have hr : C2Regular Ω (ambient Ω (c • a.1)) := by
    apply c2Regular_of_contDiffOn hΩ
    rw [ho_ambient_smul]
    exact ha.1.1.const_smul c
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro x hx
    change dWithin Ω (ambient Ω (c • a.1)) x (gradient φ x) = 0
    rw [h1 (frontier_subset_closure hx), ContinuousLinearMap.smul_apply]
    have hb : dWithin Ω (ambient Ω a.1) x (gradient φ x) = 0 := ha.2.1 x hx
    rw [hb, smul_zero]
  · intro x
    change c • a.2.1 x = dWithin Ω (ambient Ω (c • a.1)) x
    rw [ha.2.2.1 x, h1 x.2]
  · intro x
    change c • a.2.2 x = d2Within Ω (ambient Ω (c • a.1)) x
    rw [ha.2.2.2 x, h2 x.2]

/-- The linear subspace of compatible Neumann jet triples. -/
private def ho_graph (hΩ : IsSmoothBoundedDomain Ω φ) : Submodule ℝ (ho_Jets Ω) where
  carrier := {a | ho_good φ a}
  zero_mem' := ho_good_zero hΩ
  add_mem' := fun ha hb => ho_good_add hΩ ha hb
  smul_mem' := fun c _ ha => ho_good_smul hΩ c ha

/-- Select the standard additive group of the compatible submodule directly. -/
local instance (priority := 2000) ho_graph_addGroup (hΩ : IsSmoothBoundedDomain Ω φ) :
    AddCommGroup (ho_graph hΩ) :=
  Submodule.addCommGroup (ho_graph hΩ)

/-- Select the standard real module of the compatible submodule directly. -/
local instance (priority := 2000) ho_graph_module (hΩ : IsSmoothBoundedDomain Ω φ) :
    Module ℝ (ho_graph hΩ) :=
  Submodule.module (ho_graph hΩ)

/-- The graph inherits the standard normed additive group of a submodule. -/
local instance (priority := 2000) ho_graph_normedGroup (hΩ : IsSmoothBoundedDomain Ω φ) :
    NormedAddCommGroup (ho_graph hΩ) :=
  AddSubgroupClass.normedAddCommGroup (ho_graph hΩ)

/-- The standard restricted seminorm is cached independently of the full metric. -/
local instance (priority := 2000) ho_graph_seminormedGroup
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    SeminormedAddCommGroup (ho_graph hΩ) :=
  AddSubgroupClass.seminormedAddCommGroup (ho_graph hΩ)

/-- The compatible submodule inherits the ambient real normed-space structure. -/
local instance (priority := 2000) ho_graph_normedSpace (hΩ : IsSmoothBoundedDomain Ω φ) :
    NormedSpace ℝ (ho_graph hΩ) :=
  Submodule.normedSpace (ho_graph hΩ)

/-- Addition is continuous in the inherited norm topology. -/
local instance (priority := 2000) ho_graph_continuousAdd
    (hΩ : IsSmoothBoundedDomain Ω φ) : ContinuousAdd (ho_graph hΩ) :=
  @ho_seminormed_continuousAdd (ho_graph hΩ) (ho_graph_seminormedGroup hΩ)

/-- Real scalar multiplication is continuous in the inherited norm topology. -/
local instance (priority := 2000) ho_graph_continuousSMul
    (hΩ : IsSmoothBoundedDomain Ω φ) : ContinuousSMul ℝ (ho_graph hΩ) :=
  @ho_normed_continuousSMul (ho_graph hΩ) (ho_graph_seminormedGroup hΩ)
    (ho_graph_normedSpace hΩ)

/-- The inherited real norm is homogeneous. -/
local instance (priority := 2000) ho_graph_normSMul
    (hΩ : IsSmoothBoundedDomain Ω φ) : NormSMulClass ℝ (ho_graph hΩ) :=
  NormedSpace.toNormSMulClass

/-- The inherited extended norm is continuous. -/
local instance (priority := 2000) ho_graph_continuousENorm
    (hΩ : IsSmoothBoundedDomain Ω φ) : ContinuousENorm (ho_graph hΩ) := by
  letI := ho_graph_seminormedGroup hΩ
  infer_instance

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
    (continuousOn_iff_continuous_restrict.mp hc) (supNorm Ω g)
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
  simpa only [sub_add_cancel] using hsum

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
  letI : SecondCountableTopologyEither ℝ (ho_graph hΩ) :=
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
  letI : CompleteSpace (ho_graph hΩ) := (ho_graph_closed hΩ).completeSpace_coe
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
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply,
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
  letI : CompleteSpace (ho_graph hΩ) := (ho_graph_closed hΩ).completeSpace_coe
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
  letI : CompleteSpace (ho_graph hΩ) := (ho_graph_closed hΩ).completeSpace_coe
  let F (t s : ℝ) := t ^ (3 / 2 : ℝ) •
    ho_Zjet hΩ D (t - t * s) (volterraQ D.R (t * s) f)
  obtain ⟨M, _, hm⟩ := ho_rescaled_jet_bound hΩ D f
  have hc (t : ℝ) (ht : t ∈ Ioc 0 τ) : ContinuousOn (F t) (Ioo 0 1) := by
    apply continuousOn_const.smul
    exact ho_jet_integrand_cont hΩ D f (by fun_prop) (by fun_prop)
      (fun _ hs => ho_rescaled_times D ht hs)
  have htc (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ContinuousOn (fun t => F t s) (Ioc 0 τ) := by
    apply (Real.continuous_rpow_const (by norm_num : 0 ≤ (3 / 2 : ℝ))).continuousOn.smul
    exact ho_jet_integrand_cont hΩ D f (by fun_prop) (by fun_prop)
      (fun _ ht => ho_rescaled_times D ht hs)
  have hi := (singularBeta_scaling (p := 3 / 4) (q := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one).1.const_mul M
  letI : SecondCountableTopologyEither ℝ (ho_graph hΩ) :=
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
    correctedHeat, if_neg ht.1.ne', ContinuousLinearMap.add_apply]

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
      simpa only [correctedHeatDerivative, add_assoc] using
        hZ.add (correction_hasDerivWithinAt D t ht)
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
      simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
        BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.neg_apply] using hQ
    rw [← hlap, ho_heatJet, map_add, hsum, hconv, ambient_apply _ hx,
      correctedHeatDerivative, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply]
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

end ShenWork.HigherDim.Existence
