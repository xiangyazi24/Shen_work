import Chemotaxis.HigherDim.Existence.JetEstimates
import Chemotaxis.Paper1.WholeLineWeightedRegularityVolterra
import Chemotaxis.PDE.RestartedMildSmoothing
import Mathlib.Analysis.Convolution

/-!
# Singular operator convolutions

G08 and the Banach-valued estimates needed by the Volterra correction.
All convolutions are genuine Bochner integrals over open time intervals;
integrability is asserted separately.
-/

open MeasureTheory Set Filter Topology
open scoped Interval

noncomputable section

namespace Chemotaxis.HigherDim.Existence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X]

/-- Composition convolution of two bounded-operator families. -/
def opConvolution (A B : ℝ → X →L[ℝ] X) (t : ℝ) : X →L[ℝ] X :=
  ∫ s in Ioo 0 t, (A (t - s)).comp (B s)

/-- The positive beta integral with singular exponents p and q. -/
def singularBeta (p q : ℝ) : ℝ :=
  ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (-p) * s ^ (-q)

/-- Both endpoints of a real power kernel are integrable when their exponents are below one. -/
private lemma sc_kernel_integrable {p q t : ℝ} (hp : p < 1) (hq : q < 1)
    (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => (t - s) ^ (-p) * s ^ (-q)) (Ioo 0 t) := by
  have hm : 0 < t / 2 := by linarith
  have hmt : t / 2 ≤ t := by linarith
  have hleft0 : IntervalIntegrable (fun s : ℝ => s ^ (-q)) volume 0 (t / 2) :=
    Chemotaxis.PDE.rpow_neg_intervalIntegrable hq
  have hleftc : ContinuousOn (fun s : ℝ => (t - s) ^ (-p)) (uIcc 0 (t / 2)) := by
    refine (continuous_const.sub continuous_id).continuousOn.rpow_const ?_
    intro s hs
    rw [uIcc_of_le hm.le] at hs
    left
    change t - s ≠ 0
    have hslt : s < t := lt_of_le_of_lt hs.2 (by linarith only [ht])
    exact ne_of_gt (sub_pos.mpr hslt)
  have hleft : IntervalIntegrable
      (fun s : ℝ => (t - s) ^ (-p) * s ^ (-q)) volume 0 (t / 2) :=
    hleft0.continuousOn_mul hleftc
  have hright0 : IntervalIntegrable (fun s : ℝ => s ^ (-p))
      volume (t - t) (t - t / 2) :=
    Chemotaxis.PDE.rpow_neg_intervalIntegrable hp
  have hright1 : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-p)) volume (t / 2) t := by
    simpa only [sub_sub_cancel] using (hright0.comp_sub_left t).symm
  have hrightc : ContinuousOn (fun s : ℝ => s ^ (-q)) (uIcc (t / 2) t) := by
    refine continuous_id.continuousOn.rpow_const ?_
    intro s hs
    rw [uIcc_of_le hmt] at hs
    exact Or.inl (ne_of_gt (hm.trans_le hs.1))
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).1
    (hleft.trans (hright1.mul_continuousOn hrightc))

/-- Rescale an open time interval to the unit interval, including the Jacobian. -/
private lemma sc_rescale_integral {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (f : ℝ → Y) {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioo 0 t, f s) = t • (∫ s in Ioo (0 : ℝ) 1, f (t * s)) := by
  calc
    _ = ∫ s in (0 : ℝ)..t, f s := by
      rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    _ = t • (∫ s in (0 : ℝ)..1, f (t * s)) := by
      simpa only [mul_zero, mul_one] using
        (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f t).symm
    _ = _ := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- Factor out the powers of the terminal time on the rescaled interval. -/
private lemma sc_kernel_rescale {p q t s : ℝ} (ht : 0 < t) (hs : s ∈ Ioo (0 : ℝ) 1) :
    (t - t * s) ^ (-p) * (t * s) ^ (-q) =
      (t ^ (-p) * t ^ (-q)) * ((1 - s) ^ (-p) * s ^ (-q)) := by
  have he : t - t * s = t * (1 - s) := by ring
  rw [he, Real.mul_rpow ht.le (sub_nonneg.mpr hs.2.le), Real.mul_rpow ht.le hs.1.le]
  ring

/-- The scalar majorant is integrable and has the expected scaling. -/
theorem singularBeta_scaling {p q t : ℝ}
    (_hp0 : 0 ≤ p) (hp1 : p < 1) (_hq0 : 0 ≤ q) (hq1 : q < 1)
    (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => (t - s) ^ (-p) * s ^ (-q)) (Ioo 0 t) ∧
      (∫ s in Ioo 0 t, (t - s) ^ (-p) * s ^ (-q)) =
        singularBeta p q * t ^ (1 - p - q) := by
  refine ⟨sc_kernel_integrable hp1 hq1 ht, ?_⟩
  have hpow : t ^ (1 - p - q) = t * (t ^ (-p) * t ^ (-q)) := by
    have he : (1 - p - q : ℝ) = 1 + (-p + -q) := by ring
    rw [he, Real.rpow_add ht, Real.rpow_one, Real.rpow_add ht]
  calc
    _ = t • (∫ s in Ioo (0 : ℝ) 1, (t - t * s) ^ (-p) * (t * s) ^ (-q)) :=
      sc_rescale_integral _ ht
    _ = t • (∫ s in Ioo (0 : ℝ) 1,
        (t ^ (-p) * t ^ (-q)) * ((1 - s) ^ (-p) * s ^ (-q))) := by
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo (fun _ hs => sc_kernel_rescale ht hs)
    _ = _ := by
      rw [integral_const_mul, smul_eq_mul, hpow]
      unfold singularBeta
      ring

/-- The two convolution constants used by the weighted contraction. -/
theorem singularBeta_special_values :
    singularBeta 0 (1 / 2) = 2 ∧
      singularBeta (1 / 2) (1 / 2) = Real.pi := by
  constructor
  · unfold singularBeta
    simp only [neg_zero, Real.rpow_zero, one_mul]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      Chemotaxis.PDE.integral_rpow_neg (theta := 1 / 2) (T := 1) (by norm_num) zero_le_one]
    norm_num
  · unfold singularBeta
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact Chemotaxis.Paper1.intervalIntegral_betaHalf_kernel_eq_pi zero_lt_one

/-- A positive interior convolution time and its reflected time lie in the original slab. -/
private lemma sc_time_mem {t T s : ℝ} (ht : t ∈ Ioc 0 T) (hs : s ∈ Ioo 0 t) :
    t - s ∈ Ioc 0 T ∧ s ∈ Ioc 0 T :=
  ⟨⟨sub_pos.mpr hs.2, by linarith [ht.2, hs.1]⟩, ⟨hs.1, hs.2.le.trans ht.2⟩⟩

/-- The rescaled time lies strictly between zero and the terminal time. -/
private lemma sc_mul_mem {t s : ℝ} (ht : 0 < t) (hs : s ∈ Ioo (0 : ℝ) 1) :
    t * s ∈ Ioo 0 t :=
  ⟨mul_pos ht hs.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hs.2 ht⟩

omit [CompleteSpace X] in
/-- The two singular norm estimates multiply under operator composition. -/
private lemma sc_comp_bound {F G : X →L[ℝ] X} {a b p q u v : ℝ}
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hF : ‖F‖ ≤ a * u ^ (-p))
    (hG : ‖G‖ ≤ b * v ^ (-q)) :
    ‖F.comp G‖ ≤ a * b * (u ^ (-p) * v ^ (-q)) := by
  calc
    ‖F.comp G‖ ≤ ‖F‖ * ‖G‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (a * u ^ (-p)) * (b * v ^ (-q)) :=
      mul_le_mul hF hG (norm_nonneg _) (mul_nonneg ha (Real.rpow_nonneg hu _))
    _ = _ := by ring

/-- The positive and negative time powers cancel. -/
private lemma sc_cancel_powers {p q t : ℝ} (ht : 0 < t) :
    (t ^ p * t ^ q) * (t ^ (-p) * t ^ (-q)) = 1 := by
  have hp : t ^ p * t ^ (-p) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  have hq : t ^ q * t ^ (-q) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  calc
    _ = (t ^ p * t ^ (-p)) * (t ^ q * t ^ (-q)) := by ring
    _ = 1 := by rw [hp, hq, one_mul]

omit [CompleteSpace X] in
/-- Singular norm bounds imply actual Bochner integrability and a norm bound. -/
theorem opConvolution_integrable_bound
    {A B : ℝ → X →L[ℝ] X} {T a b p q : ℝ}
    (_hT : 0 < T) (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hAc : ContinuousOn A (Ioc 0 T)) (hBc : ContinuousOn B (Ioc 0 T))
    (hA : ∀ t ∈ Ioc 0 T, ‖A t‖ ≤ a * t ^ (-p))
    (hB : ∀ t ∈ Ioc 0 T, ‖B t‖ ≤ b * t ^ (-q)) :
    ∀ t ∈ Ioc 0 T,
      IntegrableOn (fun s => (A (t - s)).comp (B s)) (Ioo 0 t) ∧
        ‖opConvolution A B t‖ ≤
          a * b * singularBeta p q * t ^ (1 - p - q) := by
  intro t ht
  have hAc' : ContinuousOn (fun s : ℝ => A (t - s)) (Ioo 0 t) :=
    hAc.comp' (continuous_const.sub continuous_id).continuousOn
      (fun _ hs => (sc_time_mem ht hs).1)
  have hBc' : ContinuousOn B (Ioo 0 t) :=
    hBc.mono (fun _ hs => (sc_time_mem ht hs).2)
  have hmeas := (hAc'.clm_comp hBc').aestronglyMeasurable
    (μ := volume) measurableSet_Ioo
  have hscale := singularBeta_scaling hp0 hp1 hq0 hq1 ht.1
  have hi : IntegrableOn
      (fun s : ℝ => a * b * ((t - s) ^ (-p) * s ^ (-q))) (Ioo 0 t) :=
    hscale.1.const_mul (a * b)
  have hdom : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
      ‖(A (t - s)).comp (B s)‖ ≤ a * b * ((t - s) ^ (-p) * s ^ (-q)) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
      sc_comp_bound ha (sc_time_mem ht hs).1.1.le
        (hA _ (sc_time_mem ht hs).1) (hB _ (sc_time_mem ht hs).2)
  refine ⟨hi.mono' hmeas hdom, ?_⟩
  calc
    ‖opConvolution A B t‖ ≤ ∫ s in Ioo 0 t,
        a * b * ((t - s) ^ (-p) * s ^ (-q)) :=
      norm_integral_le_of_norm_le hi hdom
    _ = _ := by rw [integral_const_mul, hscale.2]; ring

/-- Singular convolutions are norm-continuous at positive times. -/
theorem opConvolution_continuousOn
    {A B : ℝ → X →L[ℝ] X} {T a b p q : ℝ}
    (_hT : 0 < T) (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hAc : ContinuousOn A (Ioc 0 T)) (hBc : ContinuousOn B (Ioc 0 T))
    (hA : ∀ t ∈ Ioc 0 T, ‖A t‖ ≤ a * t ^ (-p))
    (hB : ∀ t ∈ Ioc 0 T, ‖B t‖ ≤ b * t ^ (-q)) :
    ContinuousOn (opConvolution A B) (Ioc 0 T) := by
  let F : ℝ → ℝ → X →L[ℝ] X := fun t s =>
    (t ^ p * t ^ q) • (A (t - t * s)).comp (B (t * s))
  have hcoef : Continuous (fun t : ℝ => t ^ p * t ^ q) :=
    (Real.continuous_rpow_const hp0).mul (Real.continuous_rpow_const hq0)
  have hscont (t : ℝ) (ht : t ∈ Ioc 0 T) : ContinuousOn (F t) (Ioo 0 1) := by
    have h1 : ContinuousOn (fun s : ℝ => A (t - t * s)) (Ioo 0 1) :=
      hAc.comp' (by fun_prop) (fun _ hs => (sc_time_mem ht (sc_mul_mem ht.1 hs)).1)
    have h2 : ContinuousOn (fun s : ℝ => B (t * s)) (Ioo 0 1) :=
      hBc.comp' (by fun_prop) (fun _ hs => (sc_time_mem ht (sc_mul_mem ht.1 hs)).2)
    exact (continuous_const.continuousOn :
      ContinuousOn (fun _ : ℝ => t ^ p * t ^ q) (Ioo 0 1)).smul (h1.clm_comp h2)
  have htcont (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ContinuousOn (fun t => F t s) (Ioc 0 T) := by
    have h1 : ContinuousOn (fun t : ℝ => A (t - t * s)) (Ioc 0 T) :=
      hAc.comp' (by fun_prop) (fun _ ht => (sc_time_mem ht (sc_mul_mem ht.1 hs)).1)
    have h2 : ContinuousOn (fun t : ℝ => B (t * s)) (Ioc 0 T) :=
      hBc.comp' (by fun_prop) (fun _ ht => (sc_time_mem ht (sc_mul_mem ht.1 hs)).2)
    exact hcoef.continuousOn.smul (h1.clm_comp h2)
  have hdom (t : ℝ) (ht : t ∈ Ioc 0 T) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ‖F t s‖ ≤ a * b * ((1 - s) ^ (-p) * s ^ (-q)) := by
    have hm := sc_time_mem ht (sc_mul_mem ht.1 hs)
    have hc0 : 0 ≤ t ^ p * t ^ q :=
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg ht.1.le _)
    have hc := sc_comp_bound ha hm.1.1.le (hA _ hm.1) (hB _ hm.2)
    calc
      ‖F t s‖ = (t ^ p * t ^ q) * ‖(A (t - t * s)).comp (B (t * s))‖ := by
        dsimp [F]
        rw [norm_smul, Real.norm_of_nonneg hc0]
      _ ≤ (t ^ p * t ^ q) * (a * b * ((t - t * s) ^ (-p) * (t * s) ^ (-q))) :=
        mul_le_mul_of_nonneg_left hc hc0
      _ = _ := by
        rw [sc_kernel_rescale ht.1 hs]
        calc
          _ = ((t ^ p * t ^ q) * (t ^ (-p) * t ^ (-q))) *
              (a * b * ((1 - s) ^ (-p) * s ^ (-q))) := by ring
          _ = _ := by rw [sc_cancel_powers ht.1, one_mul]
  have hi : IntegrableOn
      (fun s : ℝ => a * b * ((1 - s) ^ (-p) * s ^ (-q))) (Ioo 0 1) :=
    (sc_kernel_integrable hp1 hq1 zero_lt_one).const_mul (a * b)
  have hcont : ContinuousOn (fun t => ∫ s in Ioo (0 : ℝ) 1, F t s) (Ioc 0 T) :=
    continuousOn_of_dominated
      (fun t ht => (hscont t ht).aestronglyMeasurable measurableSet_Ioo)
      (fun t ht => ae_restrict_of_forall_mem measurableSet_Ioo (hdom t ht))
      hi (ae_restrict_of_forall_mem measurableSet_Ioo htcont)
  have hpC : ContinuousOn (fun t : ℝ => t ^ (-p)) (Ioc 0 T) :=
    continuous_id.continuousOn.rpow_const (fun _ ht => Or.inl ht.1.ne')
  have hqC : ContinuousOn (fun t : ℝ => t ^ (-q)) (Ioc 0 T) :=
    continuous_id.continuousOn.rpow_const (fun _ ht => Or.inl ht.1.ne')
  have hfac : ContinuousOn (fun t : ℝ => t * (t ^ (-p) * t ^ (-q))) (Ioc 0 T) :=
    continuous_id.continuousOn.mul (hpC.mul hqC)
  refine (hfac.smul hcont).congr ?_
  intro t ht
  have hres : opConvolution A B t =
      t • (∫ s in Ioo (0 : ℝ) 1, (A (t - t * s)).comp (B (t * s))) :=
    sc_rescale_integral _ ht.1
  have hI : (∫ s in Ioo (0 : ℝ) 1, F t s) =
      (t ^ p * t ^ q) • (∫ s in Ioo (0 : ℝ) 1, (A (t - t * s)).comp (B (t * s))) :=
    integral_smul _ _
  have hcancel : (t * (t ^ (-p) * t ^ (-q))) * (t ^ p * t ^ q) = t := by
    calc
      _ = t * ((t ^ p * t ^ q) * (t ^ (-p) * t ^ (-q))) := by ring
      _ = t := by rw [sc_cancel_powers ht.1, mul_one]
  change opConvolution A B t = (t * (t ^ (-p) * t ^ (-q))) •
    (∫ s in Ioo (0 : ℝ) 1, F t s)
  rw [hres, hI, smul_smul, hcancel]

/-- A family with an integrable singular bound has an integrable zero extension. -/
private lemma sc_cutoff_integrable {Y : Type*} [NormedAddCommGroup Y]
    {f : ℝ → Y} {T a p : ℝ} (hT : 0 < T) (hp : p < 1)
    (hfc : ContinuousOn f (Ioc 0 T)) (hf : ∀ s ∈ Ioc 0 T, ‖f s‖ ≤ a * s ^ (-p)) :
    Integrable ((Ioc 0 T).indicator f) volume := by
  apply (integrable_indicator_iff measurableSet_Ioc).2
  have hi : IntegrableOn (fun s : ℝ => s ^ (-p)) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1
      (Chemotaxis.PDE.rpow_neg_intervalIntegrable hp)
  exact (hi.const_mul a).mono' (hfc.aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc hf)

/-- Zero extension from a positive slab vanishes at nonpositive times. -/
private lemma sc_cutoff_zero {Y : Type*} [Zero Y] (f : ℝ → Y) (T : ℝ)
    (s : ℝ) (hs : s ≤ 0) : (Ioc 0 T).indicator f s = 0 := by
  have hn : s ∉ Ioc (0 : ℝ) T := fun h => (not_lt_of_ge hs) h.1
  simp [hn]

/-- Zero extension agrees with the original family on the positive slab. -/
private lemma sc_cutoff_agree {Y : Type*} [Zero Y] (f : ℝ → Y) (T : ℝ) :
    EqOn ((Ioc 0 T).indicator f) f (Ioc 0 T) := by
  intro s hs
  exact indicator_of_mem hs f

/-- Causal whole-line convolutions vanish at nonpositive times. -/
private lemma sc_causal_zero {Y Z W : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (L : Y →L[ℝ] Z →L[ℝ] W) {F : ℝ → Y} {G : ℝ → Z}
    (hF : ∀ s ≤ 0, F s = 0) (hG : ∀ s ≤ 0, G s = 0) (t : ℝ) (ht : t ≤ 0) :
    convolution F G L volume t = 0 := by
  rw [convolution_eq_swap L]
  have he : (fun s : ℝ => L (F (t - s)) (G s)) = fun _ => 0 := by
    funext s
    by_cases hs : s ≤ 0
    · simp [hG s hs]
    · have hts : t - s ≤ 0 := by linarith
      simp [hF (t - s) hts]
  rw [he]
  simp

/-- Causal whole-line convolution equals the interval convolution on the slab. -/
private lemma sc_causal_eq {Y Z W : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (L : Y →L[ℝ] Z →L[ℝ] W) {F f : ℝ → Y} {G g : ℝ → Z} {T t : ℝ}
    (hF0 : ∀ s ≤ 0, F s = 0) (hG0 : ∀ s ≤ 0, G s = 0)
    (hF : EqOn F f (Ioc 0 T)) (hG : EqOn G g (Ioc 0 T)) (ht : t ∈ Ioc 0 T) :
    convolution F G L volume t = ∫ s in Ioo 0 t, L (f (t - s)) (g s) := by
  rw [convolution_eq_swap L, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ Ioo 0 t
  · rw [indicator_of_mem hs, hF (sc_time_mem ht hs).1, hG (sc_time_mem ht hs).2]
  · by_cases hs0 : s ≤ 0
    · simp [hs, hG0 s hs0]
    · have hts : t ≤ s := le_of_not_gt (fun h => hs ⟨lt_of_not_ge hs0, h⟩)
      simp [hs, hF0 (t - s) (sub_nonpos.mpr hts)]

/-- Convolution is associative under the three integrable singular bounds. -/
theorem opConvolution_assoc
    {A B C : ℝ → X →L[ℝ] X} {T a b c p q r : ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b) (_hc : 0 ≤ c)
    (_hp0 : 0 ≤ p) (hp1 : p < 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hAc : ContinuousOn A (Ioc 0 T))
    (hBc : ContinuousOn B (Ioc 0 T))
    (hCc : ContinuousOn C (Ioc 0 T))
    (hA : ∀ t ∈ Ioc 0 T, ‖A t‖ ≤ a * t ^ (-p))
    (hB : ∀ t ∈ Ioc 0 T, ‖B t‖ ≤ b * t ^ (-q))
    (hC : ∀ t ∈ Ioc 0 T, ‖C t‖ ≤ c * t ^ (-r)) :
    ∀ t ∈ Ioc 0 T,
      opConvolution (opConvolution A B) C t =
        opConvolution A (opConvolution B C) t := by
  intro t ht
  let F : ℝ → X →L[ℝ] X := (Ioc 0 T).indicator A
  let G : ℝ → X →L[ℝ] X := (Ioc 0 T).indicator B
  let K : ℝ → X →L[ℝ] X := (Ioc 0 T).indicator C
  let L := ContinuousLinearMap.compL ℝ X X X
  let N := ContinuousLinearMap.mul ℝ ℝ
  have hFi : Integrable F volume := sc_cutoff_integrable hT hp1 hAc hA
  have hGi : Integrable G volume := sc_cutoff_integrable hT hq1 hBc hB
  have hKi : Integrable K volume := sc_cutoff_integrable hT hr1 hCc hC
  have hF0 : ∀ s ≤ 0, F s = 0 := sc_cutoff_zero A T
  have hG0 : ∀ s ≤ 0, G s = 0 := sc_cutoff_zero B T
  have hK0 : ∀ s ≤ 0, K s = 0 := sc_cutoff_zero C T
  have hFe : EqOn F A (Ioc 0 T) := sc_cutoff_agree A T
  have hGe : EqOn G B (Ioc 0 T) := sc_cutoff_agree B T
  have hKe : EqOn K C (Ioc 0 T) := sc_cutoff_agree C T
  let D : ℝ → ℝ := convolution (fun s => ‖G s‖) (fun s => ‖K s‖) N volume
  have hDi : Integrable D volume := hGi.norm.integrable_convolution N hKi.norm
  have hGn0 : ∀ s ≤ 0, ‖G s‖ = 0 := by
    intro s hs
    rw [hG0 s hs, norm_zero]
  have hKn0 : ∀ s ≤ 0, ‖K s‖ = 0 := by
    intro s hs
    rw [hK0 s hs, norm_zero]
  have hGne : EqOn (fun s => ‖G s‖) (fun s => ‖B s‖) (Ioc 0 T) := by
    intro s hs
    change ‖G s‖ = ‖B s‖
    rw [hGe hs]
  have hKne : EqOn (fun s => ‖K s‖) (fun s => ‖C s‖) (Ioc 0 T) := by
    intro s hs
    change ‖K s‖ = ‖C s‖
    rw [hKe hs]
  have hD0 : ∀ s ≤ 0, D s = 0 := sc_causal_zero N hGn0 hKn0
  have hDpos (s : ℝ) : 0 ≤ D s := by
    change 0 ≤ ∫ z, ‖G z‖ * ‖K (s - z)‖
    exact integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hDe (s : ℝ) (hs : s ∈ Ioc 0 T) :
      D s = ∫ z in Ioo 0 s, ‖B (s - z)‖ * ‖C z‖ := by
    simpa only [D, N, ContinuousLinearMap.mul_apply'] using
      sc_causal_eq N hGn0 hKn0 hGne hKne hs
  have hDb (s : ℝ) (hs : s ∈ Ioc 0 T) :
      D s ≤ b * c * singularBeta q r * s ^ (1 - q - r) := by
    have hsc := singularBeta_scaling hq0 hq1 hr0 hr1 hs.1
    have hi : IntegrableOn
        (fun z : ℝ => b * c * ((s - z) ^ (-q) * z ^ (-r))) (Ioo 0 s) :=
      hsc.1.const_mul (b * c)
    rw [hDe s hs]
    calc
      _ ≤ ∫ z in Ioo 0 s, b * c * ((s - z) ^ (-q) * z ^ (-r)) := by
        refine integral_mono_of_nonneg
          (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ =>
            mul_nonneg (norm_nonneg _) (norm_nonneg _)) hi ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun z hz => ?_
        have hm := sc_time_mem hs hz
        calc
          _ ≤ (b * (s - z) ^ (-q)) * (c * z ^ (-r)) :=
            mul_le_mul (hB _ hm.1) (hC _ hm.2) (norm_nonneg _)
              (mul_nonneg hb (Real.rpow_nonneg hm.1.1.le _))
          _ = _ := by ring
      _ = _ := by rw [integral_const_mul, hsc.2]; ring
  have hm0 := sc_kernel_integrable (p := p) (q := q + r - 1) hp1
    (by linarith [hq1, hr1]) ht.1
  have hexp : -(q + r - 1) = 1 - q - r := by ring
  rw [hexp] at hm0
  have hm : IntegrableOn (fun s : ℝ =>
      (a * (b * c * singularBeta q r)) * ((t - s) ^ (-p) * s ^ (1 - q - r)))
      (Ioo 0 t) := hm0.const_mul _
  have hmeas : AEStronglyMeasurable (fun s : ℝ => ‖F (t - s)‖ * D s) volume :=
    (hFi.comp_sub_left t).norm.aestronglyMeasurable.mul hDi.aestronglyMeasurable
  have hinner : IntegrableOn (fun s : ℝ => ‖F (t - s)‖ * D s) (Ioo 0 t) := by
    refine hm.mono' (hmeas.mono_measure Measure.restrict_le_self) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
    have hs' := sc_time_mem ht hs
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hDpos s)), hFe hs'.1]
    calc
      _ ≤ (a * (t - s) ^ (-p)) * (b * c * singularBeta q r * s ^ (1 - q - r)) :=
        mul_le_mul (hA _ hs'.1) (hDb s hs'.2) (hDpos s)
          (mul_nonneg ha (Real.rpow_nonneg hs'.1.1.le _))
      _ = _ := by ring
  have hwhole : Integrable (fun s : ℝ => ‖F (t - s)‖ * D s) volume := by
    refine (hinner.integrable_indicator measurableSet_Ioo).congr (Eventually.of_forall ?_)
    intro s
    by_cases hs : s ∈ Ioo 0 t
    · simp [hs]
    · by_cases hs0 : s ≤ 0
      · simp [hs, hD0 s hs0]
      · have hts : t ≤ s := le_of_not_gt (fun h => hs ⟨lt_of_not_ge hs0, h⟩)
        simp [hs, hF0 (t - s) (sub_nonpos.mpr hts)]
  have htriple : ConvolutionExistsAt (fun s => ‖F s‖) D t N volume := by
    apply (convolutionExistsAt_iff_integrable_swap (L := N)).2
    exact hwhole
  have hassoc := convolution_assoc L L L L
    (fun f g k => by
      change (f.comp g).comp k = f.comp (g.comp k)
      ext x
      rfl)
    hFi.aestronglyMeasurable hGi.aestronglyMeasurable hKi.aestronglyMeasurable
    (hFi.ae_convolution_exists L hGi) (hGi.norm.ae_convolution_exists N hKi.norm)
    htriple
  have hFG0 : ∀ s ≤ 0, convolution F G L volume s = 0 := sc_causal_zero L hF0 hG0
  have hGK0 : ∀ s ≤ 0, convolution G K L volume s = 0 := sc_causal_zero L hG0 hK0
  have hFGe : EqOn (convolution F G L volume) (opConvolution A B) (Ioc 0 T) := by
    intro s hs
    exact sc_causal_eq L hF0 hG0 hFe hGe hs
  have hGKe : EqOn (convolution G K L volume) (opConvolution B C) (Ioc 0 T) := by
    intro s hs
    exact sc_causal_eq L hG0 hK0 hGe hKe hs
  calc
    _ = convolution (convolution F G L volume) K L volume t :=
      (sc_causal_eq L hFG0 hK0 hFGe hKe ht).symm
    _ = convolution F (convolution G K L volume) L volume t := hassoc
    _ = _ := sc_causal_eq L hF0 hGK0 hFe hGKe ht

omit [CompleteSpace X] in
/-- If the combined singularity is integrable with positive scaling,
the convolution tends to zero at the initial time. -/
theorem opConvolution_tendsto_zero
    {A B : ℝ → X →L[ℝ] X} {T a b p q : ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hpq : p + q < 1)
    (hAc : ContinuousOn A (Ioc 0 T)) (hBc : ContinuousOn B (Ioc 0 T))
    (hA : ∀ t ∈ Ioc 0 T, ‖A t‖ ≤ a * t ^ (-p))
    (hB : ∀ t ∈ Ioc 0 T, ‖B t‖ ≤ b * t ^ (-q)) :
    Tendsto (opConvolution A B) (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 T := by
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds hT)] with t ht0 htT
    exact ⟨ht0, le_of_lt htT⟩
  refine squeeze_zero_norm' (a := fun t : ℝ => a * b * singularBeta p q *
    t ^ (1 - p - q)) ?_ ?_
  · filter_upwards [hev] with t ht
    exact (opConvolution_integrable_bound hT ha hb hp0 hp1 hq0 hq1 hAc hBc hA hB t ht).2
  · have he : 0 < 1 - p - q := by linarith
    have hc : Continuous (fun t : ℝ => a * b * singularBeta p q * t ^ (1 - p - q)) :=
      continuous_const.mul (Real.continuous_rpow_const he.le)
    have hlim := (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    simpa only [Real.zero_rpow he.ne', mul_zero] using hlim

end Chemotaxis.HigherDim.Existence
