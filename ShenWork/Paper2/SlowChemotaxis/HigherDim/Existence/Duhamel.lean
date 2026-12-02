import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.HeatEstimates
import ShenWork.PDE.RestartedMildSmoothing
import ShenWork.Paper1.WholeLineWeightedRegularityVolterra

/-!
# Duhamel estimates and classical lifting

H04--H07. All time integrals take values in KFun Ω.
Spatial derivative limits are identified by the classical-jet completeness
lemmas. No temporal Hölder assumption is used.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace ShenWork.HigherDim.Existence

variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}

/-- Duhamel's integral with a specified initial time. -/
def duhamelFrom (H : NeumannHeat Ω φ) (a : ℝ)
    (F : ℝ → KFun Ω) (t : ℝ) : KFun Ω :=
  ∫ s in Ioo a t, H.op (t - s) (F s)

/-- The inhomogeneous evolution with initial value h at time a. -/
def evolutionFrom (H : NeumannHeat Ω φ) (a : ℝ)
    (h : KFun Ω) (F : ℝ → KFun Ω) (t : ℝ) : KFun Ω :=
  H.op (t - a) h + duhamelFrom H a F t

/-- The candidate derivative of the inhomogeneous evolution at positive
distance from its initial time. -/
def evolutionDerivative (H : NeumannHeat Ω φ) (a : ℝ)
    (h : KFun Ω) (F : ℝ → KFun Ω) (t : ℝ) : KFun Ω :=
  H.dt (t - a) h + F t + ∫ s in Ioo a t, H.dt (t - s) (F s)

/-- The inverse-square-root profile is integrable on every positive time interval. -/
private lemma dh_half_profile {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Ioo 0 t) volume ∧
      (∫ s in Ioo 0 t, s ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt t := by
  have h := singularBeta_scaling (p := 0) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht
  have he : (1 : ℝ) - 0 - 1 / 2 = 1 / 2 := by norm_num
  constructor
  · simpa only [neg_zero, Real.rpow_zero, one_mul] using h.1
  · simpa only [neg_zero, Real.rpow_zero, one_mul, he,
      singularBeta_special_values.1, ← Real.sqrt_eq_rpow] using h.2

/-- Integration of the value majorant, without an upper restriction on the time. -/
private lemma dh_value_profile {t A B : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => A * s ^ (-(1 / 2 : ℝ)) + B) (Ioo 0 t) volume ∧
      (∫ s in Ioo 0 t, A * s ^ (-(1 / 2 : ℝ)) + B) =
        2 * A * Real.sqrt t + B * t := by
  obtain ⟨hi, he⟩ := dh_half_profile ht
  have hci : IntegrableOn (fun _ : ℝ => B) (Ioo 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
      (intervalIntegrable_const (μ := volume))
  have hAi : IntegrableOn (fun s : ℝ => A * s ^ (-(1 / 2 : ℝ))) (Ioo 0 t) volume :=
    hi.const_mul A
  refine ⟨Integrable.add hAi hci, ?_⟩
  rw [integral_add hAi hci, integral_const_mul, he]
  have hconst : (∫ _s in Ioo (0 : ℝ) t, B) = t * B := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hconst]
  ring

/-- The integrand is Bochner integrable by contraction and the scalar profile;
this argument is independent of spatial regularity. -/
private lemma dh_value_integrable_bound (H : NeumannHeat Ω φ)
    {F : ℝ → KFun Ω} {τ A B t : ℝ}
    (hFc : ContinuousOn F (Ioc 0 τ))
    (hF : ∀ s ∈ Ioc 0 τ, ‖F s‖ ≤ A * s ^ (-(1 / 2 : ℝ)) + B)
    (ht : t ∈ Ioc 0 τ) :
    IntegrableOn (fun s => H.op (t - s) (F s)) (Ioo 0 t) volume ∧
      ‖duhamelFrom H 0 F t‖ ≤ 2 * A * Real.sqrt t + B * t := by
  obtain ⟨hi, he⟩ := dh_value_profile (A := A) (B := B) ht.1
  have hS : Ioo (0 : ℝ) t ⊆ Ioc 0 τ :=
    fun _ hs => ⟨hs.1, hs.2.le.trans ht.2⟩
  have hOc : ContinuousOn (fun s : ℝ => H.op (t - s)) (Ioo 0 t) :=
    H.spec.norm_continuous.comp'
      (continuous_const.sub continuous_id).continuousOn
      (fun _ hs => sub_pos.mpr hs.2)
  have hc : ContinuousOn (fun s => H.op (t - s) (F s)) (Ioo 0 t) :=
    hOc.clm_apply (hFc.mono hS)
  have hmajor : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)),
      ‖H.op (t - s) (F s)‖ ≤ A * s ^ (-(1 / 2 : ℝ)) + B := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
    intro s hs
    exact (H.spec.contractive (t - s) (sub_nonneg.mpr hs.2.le) (F s)).trans
      (hF s (hS hs))
  refine ⟨hi.mono' (hc.aestronglyMeasurable measurableSet_Ioo) hmajor, ?_⟩
  unfold duhamelFrom
  exact (norm_integral_le_of_norm_le hi hmajor).trans_eq he

/-- The scalar gradient majorant with the two exact beta integrals. -/
private lemma dh_gradient_profile {t A B CH : ℝ} (ht : 0 < t) :
    IntegrableOn
      (fun s : ℝ => CH * A * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) +
        CH * B * (t - s) ^ (-(1 / 2 : ℝ))) (Ioo 0 t) volume ∧
      (∫ s in Ioo 0 t, CH * A * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) +
        CH * B * (t - s) ^ (-(1 / 2 : ℝ))) =
        CH * A * Real.pi + CH * B * (2 * Real.sqrt t) := by
  have hβi := ShenWork.Paper1.intervalIntegrable_betaHalf_kernel ht
  have hki : IntervalIntegrable
      (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t :=
    ShenWork.Paper1.intervalIntegrable_invSqrt_sub
  have hAi : IntegrableOn
      (fun s : ℝ => CH * A * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))))
      (Ioo 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp (hβi.const_mul (CH * A))
  have hBi : IntegrableOn (fun s : ℝ => CH * B * (t - s) ^ (-(1 / 2 : ℝ)))
      (Ioo 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp (hki.const_mul (CH * B))
  have hβ : (∫ s in Ioo 0 t, (t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) =
      Real.pi := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
    exact ShenWork.Paper1.intervalIntegral_betaHalf_kernel_eq_pi ht
  have hk : (∫ s in Ioo 0 t, (t - s) ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt t := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
    exact ShenWork.Paper1.intervalIntegral_invSqrt_sub_eq_two_sqrt ht
  refine ⟨Integrable.add hAi hBi, ?_⟩
  rw [integral_add hAi hBi, integral_const_mul, integral_const_mul, hβ, hk]

/-- A point of the closure contributes one of the values defining the concrete supremum. -/
private lemma dh_norm_le_sup {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (hg : ValuesBounded Ω g) {x : E n} (hx : x ∈ closure Ω) :
    ‖g x‖ ≤ supNorm Ω g := by
  apply le_csSup hg
  exact Set.mem_insert_of_mem 0 ⟨x, hx, rfl⟩

/-- A nonnegative pointwise bound gives the same bound on the concrete supremum. -/
private lemma dh_sup_le {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ x ∈ closure Ω, ‖g x‖ ≤ C) :
    supNorm Ω g ≤ C := by
  unfold supNorm
  apply csSup_le ⟨0, Set.mem_insert 0 _⟩
  intro v hv
  change v ∈ insert 0 {r | ∃ x ∈ closure Ω, r = ‖g x‖} at hv
  rcases Set.mem_insert_iff.mp hv with he | he
  · rw [he]
    exact hC
  · obtain ⟨x, hx, rfl⟩ := he
    exact hg x hx

/-- Evaluation differences on the closure commute with a Bochner integral. -/
private lemma dh_integral_eval_sub {G : ℝ → KFun Ω} {t : ℝ}
    (hi : IntegrableOn G (Ioo 0 t) volume) {x y : E n}
    (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    ambient Ω (∫ s in Ioo 0 t, G s) y - ambient Ω (∫ s in Ioo 0 t, G s) x =
      ∫ s in Ioo 0 t, ambient Ω (G s) y - ambient Ω (G s) x := by
  let L : KFun Ω →L[ℝ] ℝ :=
    BoundedContinuousFunction.evalCLM ℝ (⟨y, hy⟩ : ↥(closure Ω)) -
      BoundedContinuousFunction.evalCLM ℝ (⟨x, hx⟩ : ↥(closure Ω))
  have he (f : KFun Ω) : ambient Ω f y - ambient Ω f x = L f :=
    congrArg₂ (fun a b : ℝ => a - b) (ambient_apply f hy) (ambient_apply f hx)
  calc
    _ = L (∫ s in Ioo 0 t, G s) := he _
    _ = ∫ s in Ioo 0 t, L (G s) := (L.integral_comp_comm hi).symm
    _ = _ := setIntegral_congr_fun measurableSet_Ioo (fun s _ => (he (G s)).symm)

/-- A heat output whose within derivative is bounded is Lipschitz on each
interior convex ball, with no global convexity assumption on the domain. -/
private lemma dh_heat_ball_lip (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {r : ℝ} (hr : 0 < r) (f : KFun Ω)
    {x y : E n} {ε C : ℝ} (hε : 0 < ε) (hsub : Metric.ball x ε ⊆ Ω)
    (hy : y ∈ Metric.ball x ε)
    (hC : supNorm Ω (dWithin Ω (ambient Ω (H.op r f))) ≤ C) :
    ‖ambient Ω (H.op r f) y - ambient Ω (H.op r f) x‖ ≤ C * ‖y - x‖ := by
  have hreg := (H.spec.classical f).1 r hr
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_
    (convex_ball x ε) (Metric.mem_ball_self hε) hy
  · intro z hz
    have hmem : closure Ω ∈ 𝓝 z :=
      mem_of_superset (hΩ.isOpen.mem_nhds (hsub hz)) subset_closure
    exact (hreg.1.contDiffAt hmem).differentiableAt (by norm_num)
  · intro z hz
    rw [← dWithin_eq_fderiv hΩ.isOpen (ambient Ω (H.op r f)) (hsub hz)]
    exact (dh_norm_le_sup hreg.2.2.1 (subset_closure (hsub hz))).trans hC

/-- The unweighted gradient estimate follows from local mean-value estimates
and integration of the scalar majorant. Regularity is supplied separately. -/
private lemma dh_gradient_bound (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {F : ℝ → KFun Ω} {τ A B CH t : ℝ}
    (hτ1 : τ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hCH : 0 ≤ CH)
    (hheat : ∀ r ∈ Ioc 0 1, ∀ f,
      supNorm Ω (dWithin Ω (ambient Ω (H.op r f))) ≤
        CH * r ^ (-(1 / 2 : ℝ)) * ‖f‖)
    (hF : ∀ s ∈ Ioc 0 τ, ‖F s‖ ≤ A * s ^ (-(1 / 2 : ℝ)) + B)
    (ht : t ∈ Ioc 0 τ)
    (hi : IntegrableOn (fun s => H.op (t - s) (F s)) (Ioo 0 t) volume)
    (hreg : C1Regular Ω (ambient Ω (duhamelFrom H 0 F t))) :
    supNorm Ω (dWithin Ω (ambient Ω (duhamelFrom H 0 F t))) ≤
      CH * A * Real.pi + CH * B * (2 * Real.sqrt t) := by
  let G : ℝ → KFun Ω := fun s => H.op (t - s) (F s)
  let U := ambient Ω (duhamelFrom H 0 F t)
  let M : ℝ → ℝ := fun s =>
    CH * A * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) +
      CH * B * (t - s) ^ (-(1 / 2 : ℝ))
  let K := CH * A * Real.pi + CH * B * (2 * Real.sqrt t)
  obtain ⟨hMi, hMe⟩ := dh_gradient_profile (A := A) (B := B) (CH := CH) ht.1
  change IntegrableOn M (Ioo 0 t) volume at hMi
  change (∫ s in Ioo 0 t, M s) = K at hMe
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hlocal (x : E n) (hx : x ∈ Ω) : ‖dWithin Ω U x‖ ≤ K := by
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hΩ.isOpen x hx
    rw [dWithin_eq_fderiv hΩ.isOpen U hx]
    apply norm_fderiv_le_of_lip' ℝ hK
    filter_upwards [Metric.ball_mem_nhds x hε] with y hy
    have hyΩ := hsub hy
    have hdiff : U y - U x =
        ∫ s in Ioo 0 t, ambient Ω (G s) y - ambient Ω (G s) x :=
      dh_integral_eval_sub (G := G) (t := t) hi (subset_closure hx)
        (subset_closure hyΩ)
    have hpoint : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)),
        ‖ambient Ω (G s) y - ambient Ω (G s) x‖ ≤ ‖y - x‖ * M s := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
      intro s hs
      have hrs : t - s ∈ Ioc (0 : ℝ) 1 :=
        ⟨sub_pos.mpr hs.2, by linarith only [hs.1, ht.2, hτ1]⟩
      have hss : s ∈ Ioc (0 : ℝ) τ := ⟨hs.1, hs.2.le.trans ht.2⟩
      have hpow : 0 ≤ CH * (t - s) ^ (-(1 / 2 : ℝ)) :=
        mul_nonneg hCH (Real.rpow_nonneg hrs.1.le _)
      have hMs : supNorm Ω (dWithin Ω (ambient Ω (G s))) ≤ M s := by
        calc
          _ ≤ CH * (t - s) ^ (-(1 / 2 : ℝ)) * ‖F s‖ :=
            hheat (t - s) hrs (F s)
          _ ≤ CH * (t - s) ^ (-(1 / 2 : ℝ)) *
              (A * s ^ (-(1 / 2 : ℝ)) + B) :=
            mul_le_mul_of_nonneg_left (hF s hss) hpow
          _ = M s := by
            dsimp only [M]
            ring
      calc
        _ ≤ M s * ‖y - x‖ :=
          dh_heat_ball_lip hΩ H hrs.1 (F s) hε hsub hy hMs
        _ = ‖y - x‖ * M s := mul_comm _ _
    rw [hdiff]
    calc
      _ ≤ ∫ s in Ioo 0 t, ‖y - x‖ * M s :=
        norm_integral_le_of_norm_le (hMi.const_mul ‖y - x‖) hpoint
      _ = K * ‖y - x‖ := by
        rw [integral_const_mul, hMe, mul_comm]
  have hcont : ContinuousOn (fun x => ‖dWithin Ω U x‖) (closure Ω) :=
    (hreg.1.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl).norm
  have hclosed : ∀ x ∈ closure Ω, ‖dWithin Ω U x‖ ≤ K :=
    fun x hx => le_on_closure hlocal hcont continuousOn_const hx
  exact dh_sup_le hK hclosed

/-- H04: weighted continuous forcing gives an actual integral, continuity
at zero, and spatial C¹ regularity at positive times. -/
theorem duhamel_weighted_regular
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {F : ℝ → KFun Ω} {τ A B : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hFc : ContinuousOn F (Ioc 0 τ))
    (hF : ∀ s ∈ Ioc 0 τ, ‖F s‖ ≤ A * s ^ (-(1 / 2 : ℝ)) + B) :
    (∀ t ∈ Ioc 0 τ,
      IntegrableOn (fun s => H.op (t - s) (F s)) (Ioo 0 t)) ∧
    ContinuousOn (duhamelFrom H 0 F) (Icc 0 τ) ∧
    duhamelFrom H 0 F 0 = 0 ∧
    C1TimeContinuous Ω (Ioc 0 τ) (duhamelFrom H 0 F) ∧
    ∀ t ∈ Ioc 0 τ,
      NeumannBC Ω φ (ambient Ω (duhamelFrom H 0 F t)) := by
  sorry

/-- H04: the separate value and weighted-gradient estimates, whose sum
is the weighted norm estimate used in N06 and N07. -/
theorem duhamel_weighted_bounds
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {F : ℝ → KFun Ω} {τ A B CH : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hCH : 0 ≤ CH)
    (hheat : ∀ t ∈ Ioc 0 1, ∀ f,
      supNorm Ω (dWithin Ω (ambient Ω (H.op t f))) ≤
        CH * t ^ (-(1 / 2 : ℝ)) * ‖f‖)
    (hFc : ContinuousOn F (Ioc 0 τ))
    (hF : ∀ s ∈ Ioc 0 τ, ‖F s‖ ≤ A * s ^ (-(1 / 2 : ℝ)) + B) :
    ∀ t ∈ Ioc 0 τ,
      ‖duhamelFrom H 0 F t‖ ≤ 2 * A * Real.sqrt t + B * t ∧
      Real.sqrt t *
        supNorm Ω (dWithin Ω (ambient Ω (duhamelFrom H 0 F t))) ≤
          Real.pi * CH * A * Real.sqrt t + 2 * CH * B * t := by
  intro t ht
  obtain ⟨hi, hv⟩ := dh_value_integrable_bound H hFc hF ht
  obtain ⟨_, _, _, hC1, _⟩ :=
    duhamel_weighted_regular hn hΩ H hτ hτ1 hA hB hFc hF
  have hgrad := dh_gradient_bound hΩ H hτ1 hA hB hCH hheat hF ht hi (hC1.1 t ht)
  refine ⟨hv, ?_⟩
  calc
    _ ≤ Real.sqrt t * (CH * A * Real.pi + CH * B * (2 * Real.sqrt t)) :=
      mul_le_mul_of_nonneg_left hgrad (Real.sqrt_nonneg t)
    _ = Real.pi * CH * A * Real.sqrt t + 2 * CH * B * (Real.sqrt t) ^ 2 := by
      ring
    _ = Real.pi * CH * A * Real.sqrt t + 2 * CH * B * t := by
      rw [Real.sq_sqrt ht.1.le]

/-- H05: bounded continuous forcing gives uniform C¹,θ bounds after
a positive waiting time; the constant is chosen before the data. -/
theorem evolution_first_upgrade
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {a a' b θ : ℝ} (haa' : a < a') (ha'b : a' < b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (h : KFun Ω) (F : ℝ → KFun Ω) (B : ℝ),
        0 ≤ B → ContinuousOn F (Icc a b) →
        (∀ s ∈ Icc a b, ‖F s‖ ≤ B) →
        C1TimeContinuous Ω (Icc a' b) (evolutionFrom H a h F) ∧
        ∀ t ∈ Icc a' b,
          HolderFinite Ω θ
            (dWithin Ω (ambient Ω (evolutionFrom H a h F t))) ∧
          c1HolderNorm Ω θ (ambient Ω (evolutionFrom H a h F t)) ≤
            C * (‖h‖ + B) := by
  sorry

/-- H06: spatial Hölder continuity makes the derivative integral genuinely
Bochner integrable and gives continuous second spatial derivatives. -/
theorem evolution_classical_upgrade
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {a a' b θ : ℝ} (haa' : a < a') (ha'b : a' < b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    (∀ t ∈ Ioc a b,
      IntegrableOn (fun s => H.dt (t - s) (F s)) (Ioo a t)) ∧
    C2TimeContinuous Ω (Icc a' b) (evolutionFrom H a h F) ∧
    ContinuousOn (evolutionDerivative H a h F) (Ioc a b) ∧
    ∀ t ∈ Icc a' b,
      NeumannBC Ω φ (ambient Ω (evolutionFrom H a h F t)) := by
  sorry

/-- H06: the moving-endpoint differentiation formula, with a one-sided
interpretation at the terminal endpoint. -/
theorem evolution_hasDerivWithinAt
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {a b θ : ℝ} (hab : a < b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    ∀ t ∈ Ioc a b,
      HasDerivWithinAt (evolutionFrom H a h F)
        (evolutionDerivative H a h F t) (Icc a b) t := by
  sorry

/-- H06: at interior times the derivative is two-sided and satisfies the
inhomogeneous heat equation, including its continuous boundary trace. -/
theorem evolution_classical_equation
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {a b θ : ℝ} (hab : a < b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    ∀ t ∈ Ioo a b,
      HasDerivAt (evolutionFrom H a h F)
        (evolutionDerivative H a h F t) t ∧
      ∀ x ∈ closure Ω,
        ambient Ω (evolutionDerivative H a h F t) x =
          heatLaplacian Ω (ambient Ω (evolutionFrom H a h F t)) x +
            ambient Ω (F t) x := by
  sorry

/-- H07: time slicing of Duhamel under the weighted forcing hypothesis.
This identity precedes, and does not require, classical lifting. -/
theorem evolution_restart
    (H : NeumannHeat Ω φ)
    {F : ℝ → KFun Ω} {τ A B a t : ℝ}
    (hτ : 0 < τ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hFc : ContinuousOn F (Ioc 0 τ))
    (hF : ∀ s ∈ Ioc 0 τ, ‖F s‖ ≤ A * s ^ (-(1 / 2 : ℝ)) + B)
    (ha : 0 ≤ a) (hat : a < t) (htτ : t ≤ τ) (h : KFun Ω) :
    evolutionFrom H 0 h F t =
      H.op (t - a) (evolutionFrom H 0 h F a) + duhamelFrom H a F t := by
  have ht : 0 < t := ha.trans_lt hat
  let G : ℝ → KFun Ω := fun s => H.op (t - s) (F s)
  have hi : IntegrableOn G (Ioo 0 t) volume :=
    (dh_value_integrable_bound H hFc hF ⟨ht, htτ⟩).1
  have hil : IntegrableOn G (Ioo 0 a) volume :=
    hi.mono_set (fun _ hs => ⟨hs.1, hs.2.trans hat⟩)
  have hir : IntegrableOn G (Ioo a t) volume :=
    hi.mono_set (fun _ hs => ⟨ha.trans_lt hs.1, hs.2⟩)
  have hsplit :
      (∫ s in Ioo 0 a, G s) + (∫ s in Ioo a t, G s) = ∫ s in Ioo 0 t, G s := by
    have hl := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mpr hil
    have hr := (intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mpr hir
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume) hl hr
    simpa only [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le hat.le,
      intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo] using he
  have hia : IntegrableOn (fun s => H.op (a - s) (F s)) (Ioo 0 a) volume := by
    rcases eq_or_lt_of_le ha with hzero | hapos
    · subst a
      simp
    · exact (dh_value_integrable_bound H hFc hF ⟨hapos, hat.le.trans htτ⟩).1
  have hprefix : (∫ s in Ioo 0 a, G s) =
      H.op (t - a) (duhamelFrom H 0 F a) := by
    calc
      _ = ∫ s in Ioo 0 a, H.op (t - a) (H.op (a - s) (F s)) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        have he : t - a + (a - s) = t - s := by ring
        change H.op (t - s) (F s) = H.op (t - a) (H.op (a - s) (F s))
        calc
          _ = H.op (t - a + (a - s)) (F s) := by rw [he]
          _ = _ := by
            rw [H.spec.add (t - a) (a - s) (sub_nonneg.mpr hat.le)
              (sub_nonneg.mpr hs.2.le), ContinuousLinearMap.comp_apply]
      _ = _ := (H.op (t - a)).integral_comp_comm hia
  have hlin : H.op t h = H.op (t - a) (H.op a h) := by
    have he : t - a + a = t := sub_add_cancel t a
    calc
      _ = H.op (t - a + a) h := by rw [he]
      _ = _ := by
        rw [H.spec.add (t - a) a (sub_nonneg.mpr hat.le) ha,
          ContinuousLinearMap.comp_apply]
  unfold evolutionFrom
  simp only [sub_zero, map_add]
  change H.op t h + (∫ s in Ioo 0 t, G s) =
    H.op (t - a) (H.op a h) + H.op (t - a) (duhamelFrom H 0 F a) +
      (∫ s in Ioo a t, G s)
  rw [← hsplit, hprefix, hlin, ← add_assoc]

end ShenWork.HigherDim.Existence
