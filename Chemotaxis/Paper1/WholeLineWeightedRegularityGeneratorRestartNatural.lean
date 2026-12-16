import Chemotaxis.Paper1.WholeLineWeightedRegularityGeneratorForcingNatural
import Chemotaxis.Paper1.WholeLineWeightedRegularityGeneratorMild
import Chemotaxis.Paper1.WholeLineWeightedRegularityDuhamelContinuity

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Natural restart data for the exact-weight generator history

This file supplies the measure-theoretic part of the full-generator restart.
The nonlinear forcing is used only at the target exponential weight.  In
particular, no stronger weight, weighted second derivative, or realization of
the spatial generator is assumed.
-/

/-- The norm of the canonical total `L²` realization is the concrete square
integral whenever the scalar representative is measurable and square
integrable. -/
theorem wholeLineRealL2Total_norm_sq_eq_integral
    {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_sq : Integrable (fun x : ℝ => f x ^ 2) volume) :
    ‖wholeLineRealL2Total f‖ ^ 2 = ∫ x : ℝ, f x ^ 2 := by
  have hrep := wholeLineRealL2Total_coe_ae f hf_meas hf_sq
  rw [wholeLineRealL2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [hrep] with x hx
  rw [hx]

/-- A uniform square budget for scalar representatives gives a uniform norm
budget for their canonical `L²` realizations. -/
theorem wholeLineRealL2Total_norm_le_sqrt_of_integral_sq_le
    {f : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_sq : Integrable (fun x : ℝ => f x ^ 2) volume)
    (hf_le : (∫ x : ℝ, f x ^ 2) ≤ C) :
    ‖wholeLineRealL2Total f‖ ≤ Real.sqrt C := by
  have hnorm := wholeLineRealL2Total_norm_sq_eq_integral hf_meas hf_sq
  have hsqrt0 : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
  have hsqrt_sq : (Real.sqrt C) ^ 2 = C := Real.sq_sqrt hC
  nlinarith [sq_nonneg (‖wholeLineRealL2Total f‖ - Real.sqrt C),
    norm_nonneg (wholeLineRealL2Total f)]

/-- On a finite nonnegative lag window, the concrete weighted heat growth is
bounded by one explicit exponential constant. -/
theorem weightedMovingHeatGrowth_le_exp_abs_mul_of_mem_Icc
    {eta c H lag : ℝ}
    (hlag : lag ∈ Set.Icc (0 : ℝ) H) :
    weightedMovingHeatGrowth eta c lag ≤
      Real.exp (|eta ^ 2 - c * eta| * H) := by
  unfold weightedMovingHeatGrowth
  apply Real.exp_le_exp.mpr
  calc
    (eta ^ 2 - c * eta) * lag ≤
        |eta ^ 2 - c * eta| * lag := by
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hlag.1
    _ ≤ |eta ^ 2 - c * eta| * H := by
      exact mul_le_mul_of_nonneg_left hlag.2 (abs_nonneg _)

/-- Static exact-weight forcing square bounds and measurability of the heat
history imply its Bochner interval-integrability.  The time-measurability
premise is deliberately stated for the composed heat history: it is the
separate history-section issue, while all norm and integrability estimates
are discharged here from the scalar square budget. -/
theorem weightedMovingHeatL2Semigroup_intervalIntegrable_of_uniform_square_bound
    {eta c a r C : ℝ} (har : a ≤ r) (hC : 0 ≤ C)
    {f : ℝ → ℝ → ℝ}
    (hf_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (f q) volume)
    (hf_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, f q x ^ 2) ≤ C)
    (hhist_meas : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
        (wholeLineRealL2Total (f q)))
      (volume.restrict (Set.Icc a r))) :
    IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
        (wholeLineRealL2Total (f q))) volume a r := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le har]
  apply IntegrableOn.of_bound measure_Icc_lt_top hhist_meas
    (Real.exp (|eta ^ 2 - c * eta| * (r - a)) * Real.sqrt C)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
  have hlag : r - q ∈ Set.Icc (0 : ℝ) (r - a) := by
    constructor <;> linarith [hq.1, hq.2]
  have hsource : ‖wholeLineRealL2Total (f q)‖ ≤ Real.sqrt C :=
    wholeLineRealL2Total_norm_le_sqrt_of_integral_sq_le hC
      (hf_meas q hq) (hf_sq q hq) (hf_le q hq)
  rcases hlag.1.eq_or_lt with hzero | hpos
  · have hzero' : r - q = 0 := hzero.symm
    rw [hzero', weightedMovingHeatL2Semigroup_zero,
      _root_.one_apply_eq_self]
    exact hsource.trans (by
      simpa using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤
            Real.exp (|eta ^ 2 - c * eta| * (r - a)) by
          rw [← Real.exp_zero]
          apply Real.exp_le_exp.mpr
          exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr har))
        (Real.sqrt_nonneg C))
  · calc
      ‖weightedMovingHeatL2Semigroup eta c (r - q)
          (wholeLineRealL2Total (f q))‖ ≤
          weightedMovingHeatGrowth eta c (r - q) *
            ‖wholeLineRealL2Total (f q)‖ :=
        by
          rw [weightedMovingHeatL2Semigroup_of_pos hpos]
          exact weightedMovingHeatL2Fun_norm_le hpos _
      _ ≤ Real.exp (|eta ^ 2 - c * eta| * (r - a)) *
          Real.sqrt C := by
        gcongr
        exact weightedMovingHeatGrowth_le_exp_abs_mul_of_mem_Icc
          hlag

/-- A jointly measurable scalar heat history with a uniform exact-weight
forcing square budget is locally product-integrable on every finite-measure
spatial set.  This is the concrete Fubini premise used by
`weightedMovingHeatL2Semigroup_mild_restart_eq_of_pointwise_total`.

The terminal zero-lag slice is discarded as a null time.  Every remaining
slice is controlled by the concrete `L²` heat estimate, so no global spatial
`L¹` assumption is introduced. -/
theorem weightedMovingHeatEta_history_local_prod_integrable_of_uniform_square_bound
    {eta c a r C : ℝ} (har : a ≤ r) (hC : 0 ≤ C)
    {f : ℝ → ℝ → ℝ}
    (hf_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (f q) volume)
    (hf_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, f q x ^ 2) ≤ C)
    (hjoint : AEStronglyMeasurable
      (fun z : ℝ × ℝ =>
        weightedMovingHeatEta eta c (r - z.1) (f z.1) z.2)
      ((volume.restrict (Set.Ioc a r)).prod volume))
    (A : Set ℝ) (hA : MeasurableSet A)
    (hAfin : (volume : Measure ℝ) A < ⊤) :
    Integrable
      (fun z : ℝ × ℝ => A.indicator
        (weightedMovingHeatEta eta c (r - z.1) (f z.1)) z.2)
      ((volume.restrict (Set.Ioc a r)).prod volume) := by
  have _ := har
  let mu : Measure ℝ := volume.restrict (Set.Ioc a r)
  let raw : ℝ × ℝ → ℝ := fun z =>
    weightedMovingHeatEta eta c (r - z.1) (f z.1) z.2
  let B : ℝ :=
    Real.exp (|eta ^ 2 - c * eta| * (r - a)) ^ 2 * C
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) hC
  have hmu_fin : mu Set.univ < ⊤ := by
    dsimp only [mu]
    rw [Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top
  let : IsFiniteMeasure mu := ⟨hmu_fin⟩
  have hslice : ∀ᵐ q ∂mu,
      Integrable (fun x : ℝ => raw (q, x) ^ 2) volume ∧
        (∫ x : ℝ, raw (q, x) ^ 2) ≤ B := by
    have hne : ∀ᵐ q : ℝ ∂mu, q ≠ r := by
      simpa only [mu] using
        (Measure.ae_ne volume r).filter_mono ae_restrict_le
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne]
      with q hq hqr
    have hqcc : q ∈ Set.Icc a r := ⟨hq.1.le, hq.2⟩
    have hlag : 0 < r - q := sub_pos.mpr (lt_of_le_of_ne hq.2 hqr)
    let Z : WholeLineRealL2 := wholeLineRealL2Total (f q)
    have hrep : ((Z : ℝ → ℝ) =ᵐ[volume] f q) := by
      exact wholeLineRealL2Total_coe_ae _
        (hf_meas q hqcc) (hf_sq q hqcc)
    have heq : weightedMovingHeatEta eta c (r - q) (Z : ℝ → ℝ) =
        weightedMovingHeatEta eta c (r - q) (f q) := by
      funext x
      exact weightedMovingHeatEta_congr_ae hrep x
    have hdata := weightedMovingHeatEta_l2_data
      (eta := eta) (c := c) hlag Z
    have hnormZ : ‖Z‖ ^ 2 ≤ C := by
      dsimp only [Z]
      rw [wholeLineRealL2Total_norm_sq_eq_integral
        (hf_meas q hqcc) (hf_sq q hqcc)]
      exact hf_le q hqcc
    have hgrowth : weightedMovingHeatGrowth eta c (r - q) ≤
        Real.exp (|eta ^ 2 - c * eta| * (r - a)) := by
      apply weightedMovingHeatGrowth_le_exp_abs_mul_of_mem_Icc
      constructor <;> linarith [hq.1, hq.2]
    have hgrowth0 : 0 ≤ weightedMovingHeatGrowth eta c (r - q) :=
      Real.exp_nonneg _
    have hexp0 : 0 ≤
        Real.exp (|eta ^ 2 - c * eta| * (r - a)) := Real.exp_nonneg _
    constructor
    · simpa only [raw, heq] using hdata.2.1
    · have hZint : (∫ x : ℝ, (Z x) ^ 2) = ‖Z‖ ^ 2 :=
        (wholeLineRealL2_norm_sq_eq_integral Z).symm
      calc
        (∫ x : ℝ, raw (q, x) ^ 2) =
            ∫ x : ℝ,
              weightedMovingHeatEta eta c (r - q) (Z : ℝ → ℝ) x ^ 2 := by
          simp only [raw, heq]
        _ ≤ weightedMovingHeatGrowth eta c (r - q) ^ 2 *
              ∫ x : ℝ, (Z x) ^ 2 := hdata.2.2
        _ = weightedMovingHeatGrowth eta c (r - q) ^ 2 * ‖Z‖ ^ 2 := by
          rw [hZint]
        _ ≤ Real.exp (|eta ^ 2 - c * eta| * (r - a)) ^ 2 * C := by
          gcongr
  have hraw_sq_meas : AEStronglyMeasurable (fun z => raw z ^ 2)
      (mu.prod volume) := by
    exact hjoint.pow 2
  have htime_meas : AEStronglyMeasurable
      (fun q => ∫ x : ℝ, ‖raw (q, x) ^ 2‖ ∂volume) mu :=
    hraw_sq_meas.norm.integral_prod_right'
  have htime_int : Integrable
      (fun q => ∫ x : ℝ, ‖raw (q, x) ^ 2‖ ∂volume) mu := by
    apply Integrable.of_bound htime_meas B
    filter_upwards [hslice] with q hq
    have hnon : 0 ≤ ∫ x : ℝ, ‖raw (q, x) ^ 2‖ ∂volume :=
      integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnon]
    simpa only [Real.norm_eq_abs, abs_sq] using hq.2
  have hraw_sq_int : Integrable (fun z => raw z ^ 2) (mu.prod volume) := by
    rw [integrable_prod_iff hraw_sq_meas]
    exact ⟨hslice.mono (fun q hq => hq.1), htime_int⟩
  have hraw_mem : MemLp raw 2 (mu.prod volume) :=
    (memLp_two_iff_integrable_sq hjoint).2 (by
      simpa only [mu, raw] using hraw_sq_int)
  let Zprod : Lp ℝ 2 (mu.prod volume) := hraw_mem.toLp raw
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ A
  have hS : MeasurableSet S := MeasurableSet.univ.prod hA
  have hSfin : (mu.prod volume) S ≠ ⊤ := by
    dsimp only [S]
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hmu_fin.ne hAfin.ne
  have hZon : IntegrableOn (Zprod : ℝ × ℝ → ℝ) S
      (mu.prod volume) :=
    integrableOn_Lp_of_measure_ne_top Zprod
      fact_one_le_two_ennreal.elim hSfin
  have hrep : ((Zprod : ℝ × ℝ → ℝ) =ᵐ[mu.prod volume] raw) :=
    MemLp.coeFn_toLp hraw_mem
  have hraw_on : IntegrableOn raw S (mu.prod volume) :=
    hZon.congr_fun_ae (hrep.filter_mono ae_restrict_le)
  have hind : Integrable (S.indicator raw) (mu.prod volume) :=
    (integrable_indicator_iff hS).2 hraw_on
  refine hind.congr ?_
  exact Eventually.of_forall fun z => by
    by_cases hz : z.2 ∈ A
    · simp [S, raw, hz]
    · simp [S, raw, hz]

/-- The two measure-theoretic hypotheses required by the pointwise-to-`L²`
restart lift follow together from one uniform exact-weight square budget.
Only time measurability of the `L²` history and joint measurability of its
scalar representative remain explicit. -/
theorem weightedMovingHeat_generatorRestart_data_of_uniform_square_bound
    {eta c a r C : ℝ} (har : a ≤ r) (hC : 0 ≤ C)
    {f : ℝ → ℝ → ℝ}
    (hf_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (f q) volume)
    (hf_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, f q x ^ 2) ≤ C)
    (hhist_meas : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
        (wholeLineRealL2Total (f q)))
      (volume.restrict (Set.Icc a r)))
    (hjoint : AEStronglyMeasurable
      (fun z : ℝ × ℝ =>
        weightedMovingHeatEta eta c (r - z.1) (f z.1) z.2)
      ((volume.restrict (Set.Ioc a r)).prod volume)) :
    IntervalIntegrable
        (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
          (wholeLineRealL2Total (f q))) volume a r ∧
      ∀ A : Set ℝ, MeasurableSet A →
        (volume : Measure ℝ) A < ⊤ →
        Integrable
          (fun z : ℝ × ℝ => A.indicator
            (weightedMovingHeatEta eta c (r - z.1) (f z.1)) z.2)
          ((volume.restrict (Set.Ioc a r)).prod volume) := by
  refine ⟨weightedMovingHeatL2Semigroup_intervalIntegrable_of_uniform_square_bound
      har hC hf_meas hf_sq hf_le hhist_meas, ?_⟩
  intro A hA hAfin
  exact weightedMovingHeatEta_history_local_prod_integrable_of_uniform_square_bound
    har hC hf_meas hf_sq hf_le hjoint A hA hAfin

/-- Fully assembled pointwise-to-`L²` restart lift under a uniform
exact-weight forcing square budget.  This theorem removes both Bochner
integrability and local Fubini from downstream generator-restart proofs. -/
theorem weightedMovingHeatL2Semigroup_mild_restart_eq_of_pointwise_total_of_uniform_square_bound
    {eta c a r C : ℝ} (har : a < r) (hC : 0 ≤ C)
    {z f : ℝ → ℝ → ℝ}
    (hz_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (z q) volume)
    (hz_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => z q x ^ 2) volume)
    (hf_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (f q) volume)
    (hf_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, f q x ^ 2) ≤ C)
    (hhist_meas : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
        (wholeLineRealL2Total (f q)))
      (volume.restrict (Set.Icc a r)))
    (hjoint : AEStronglyMeasurable
      (fun w : ℝ × ℝ =>
        weightedMovingHeatEta eta c (r - w.1) (f w.1) w.2)
      ((volume.restrict (Set.Ioc a r)).prod volume))
    (hpoint : ∀ᵐ x ∂volume,
      z r x = weightedMovingHeatEta eta c (r - a) (z a) x +
        ∫ q in a..r,
          weightedMovingHeatEta eta c (r - q) (f q) x) :
    wholeLineRealL2Total (z r) =
      weightedMovingHeatL2Semigroup eta c (r - a)
          (wholeLineRealL2Total (z a)) +
        ∫ q in a..r,
          weightedMovingHeatL2Semigroup eta c (r - q)
            (wholeLineRealL2Total (f q)) := by
  have hdata :=
    weightedMovingHeat_generatorRestart_data_of_uniform_square_bound
      har.le hC hf_meas hf_sq hf_le hhist_meas hjoint
  exact weightedMovingHeatL2Semigroup_mild_restart_eq_of_pointwise_total
    har hz_meas hz_sq
      (fun q hq => hf_meas q ⟨hq.1.le, hq.2⟩)
      (fun q hq => hf_sq q ⟨hq.1.le, hq.2⟩)
      hdata.1 hdata.2 hpoint

/-! ## The zero-order Volterra seam

The canonical Cauchy restart is written for the damped generator and has the
solution itself in the shifted source.  Removing that zero-order damping is
therefore a Volterra uniqueness problem.  The following lemma closes its
uniqueness half on a short window without a generator-domain assumption.
-/

/-- Uniform operator bound for the totalized weighted heat semigroup on a
compact nonnegative lag window. -/
theorem weightedMovingHeatL2Semigroup_norm_apply_le_on_lag_window
    {eta c H lag : ℝ} (hlag : lag ∈ Set.Icc (0 : ℝ) H)
    (Z : WholeLineRealL2) :
    ‖weightedMovingHeatL2Semigroup eta c lag Z‖ ≤
      Real.exp (|eta ^ 2 - c * eta| * H) * ‖Z‖ := by
  rcases hlag.1.eq_or_lt with hzero | hpos
  · have hzero' : lag = 0 := hzero.symm
    rw [hzero', weightedMovingHeatL2Semigroup_zero,
      _root_.one_apply_eq_self]
    have hK : (1 : ℝ) ≤ Real.exp (|eta ^ 2 - c * eta| * H) := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      exact mul_nonneg (abs_nonneg _) (hlag.1.trans hlag.2)
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hK (norm_nonneg Z)
  · calc
      ‖weightedMovingHeatL2Semigroup eta c lag Z‖ ≤
          weightedMovingHeatGrowth eta c lag * ‖Z‖ := by
        rw [weightedMovingHeatL2Semigroup_of_pos hpos]
        exact weightedMovingHeatL2Fun_norm_le hpos Z
      _ ≤ Real.exp (|eta ^ 2 - c * eta| * H) * ‖Z‖ := by
        exact mul_le_mul_of_nonneg_right
          (weightedMovingHeatGrowth_le_exp_abs_mul_of_mem_Icc hlag)
          (norm_nonneg Z)

/-- A strongly measurable `L²` forcing history with one uniform norm
budget has an interval-integrable heat history on every finite restart
window.  This is the Hilbert-valued counterpart of the scalar square-budget
producer above. -/
theorem weightedMovingHeatL2Semigroup_intervalIntegrable_of_uniform_norm_bound
    {eta c a r K : ℝ} (har : a ≤ r) (hK : 0 ≤ K)
    {F : ℝ → WholeLineRealL2}
    (hF : ∀ q ∈ Set.Icc a r, ‖F q‖ ≤ K)
    (hhist_meas : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
      (volume.restrict (Set.Icc a r))) :
    IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
      volume a r := by
  have _ := hK
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le har]
  apply IntegrableOn.of_bound measure_Icc_lt_top hhist_meas
    (Real.exp (|eta ^ 2 - c * eta| * (r - a)) * K)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
  have hlag : r - q ∈ Set.Icc (0 : ℝ) (r - a) := by
    constructor <;> linarith [hq.1, hq.2]
  exact (weightedMovingHeatL2Semigroup_norm_apply_le_on_lag_window
    (eta := eta) (c := c) hlag (F q)).trans
      (mul_le_mul_of_nonneg_left (hF q hq) (Real.exp_nonneg _))





/-- The undamped full-generator Duhamel candidate based at `a`. -/
def weightedMovingHeatFullGeneratorCandidate
    (eta c a : ℝ) (Z₀ : WholeLineRealL2)
    (F : ℝ → WholeLineRealL2) (t : ℝ) : WholeLineRealL2 :=
  weightedMovingHeatL2Semigroup eta c (t - a) Z₀ +
    ∫ q in a..t,
      weightedMovingHeatL2Semigroup eta c (t - q) (F q)


















/-- The homogeneous weighted-heat orbit is continuous on every closed
forward time window, including its zero-lag endpoint.  At the endpoint this
is precisely strong continuity of the semigroup on `L²`; away from it the
already constructed positive-lag derivative gives ordinary continuity. -/
theorem weightedMovingHeatL2Semigroup_homogeneous_continuousOn
    {eta c a r : ℝ} (har : a ≤ r) (Z₀ : WholeLineRealL2) :
    ContinuousOn
      (fun t : ℝ => weightedMovingHeatL2Semigroup eta c (t - a) Z₀)
      (Set.Icc a r) := by
  have _ := har
  intro t ht
  by_cases hta : t = a
  · subst t
    rw [Metric.continuousWithinAt_iff]
    intro eps heps
    have hzero := weightedMovingHeatL2Semigroup_tendsto_zero eta c Z₀
    have hevent := (Metric.tendsto_nhds.1 hzero) eps heps
    change {s : ℝ |
      dist (weightedMovingHeatL2Semigroup eta c s Z₀) Z₀ < eps} ∈
        𝓝[Set.Ioi (0 : ℝ)] 0 at hevent
    obtain ⟨delta, hdelta, hball⟩ :=
      Metric.mem_nhdsWithin_iff.mp hevent
    refine ⟨delta, hdelta, ?_⟩
    intro y hy hydist
    by_cases hya : y = a
    · simpa only [hya, sub_self, dist_self] using heps
    · have hay : a < y := lt_of_le_of_ne hy.1 (Ne.symm hya)
      have hlag_mem : y - a ∈ Metric.ball (0 : ℝ) delta ∩ Set.Ioi 0 := by
        constructor
        · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
          exact hydist
        · exact sub_pos.mpr hay
      have hclose := hball hlag_mem
      have hsimpa := hclose; simp only [sub_self, weightedMovingHeatL2Semigroup_zero,
        _root_.one_apply_eq_self] at hsimpa ⊢; exact hsimpa
  · have hlag : t - a ≠ 0 := sub_ne_zero.mpr hta
    exact (ContinuousAt.comp
      (f := fun q : ℝ => q - a)
      (weightedMovingHeatL2Semigroup_orbit_continuousAt_of_ne_zero Z₀ hlag)
      (continuousAt_id.sub continuousAt_const)).continuousWithinAt

/-- Uniformly bounded measurable forcing gives continuity of the complete
undamped full-generator candidate on every compact window strictly inside
the ambient forcing window.  Thus continuity is not an independent analytic
input to damping removal. -/
theorem weightedMovingHeatFullGeneratorCandidate_continuousOn_of_uniform_norm_bound
    {eta c L R a r K : ℝ}
    (hLa : L < a) (har : a ≤ r) (hrR : r < R)
    {F : ℝ → WholeLineRealL2} (Z₀ : WholeLineRealL2)
    (hK : 0 ≤ K)
    (hF : ∀ q ∈ Set.Icc L R, ‖F q‖ ≤ K)
    (hhist_meas : ∀ t : ℝ, AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (t - q) (F q))
      (volume.restrict (Set.uIoc L R))) :
    ContinuousOn
      (weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F)
      (Set.Icc a r) := by
  have hLR : L < R := hLa.trans_le (har.trans hrR.le)
  have hhom := weightedMovingHeatL2Semigroup_homogeneous_continuousOn
    (eta := eta) (c := c) har Z₀
  intro t ht
  have htLR : t ∈ Set.Ioo L R := by
    constructor <;> linarith [ht.1, ht.2]
  have hduhamel :=
    weightedMovingHeatL2Semigroup_duhamel_continuousAt_of_uniform_norm_bound
      (eta := eta) (c := c) hLR (show a ∈ Set.Ioo L R by
        constructor <;> linarith) htLR hK hF hhist_meas
  exact (hhom t ht).add hduhamel.continuousWithinAt


section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
