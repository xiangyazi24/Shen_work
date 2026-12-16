import Chemotaxis.Paper1.Theorem12ConcreteBudget

open Chemotaxis.Paper1

open Filter Topology MeasureTheory

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Corrected Paper 1 stability-energy producer

This file connects the concrete corrected speed threshold to the actual
moving-frame energy and to the already-proved whole-line elliptic estimate.
It keeps only genuine Cauchy regularity, integrability, and continuation data
for the later parabolic producer.
-/

theorem remark5SpeedCondition_of_correctedCStarStar_lt
    (p : CMParams) {c : ℝ}
    (hc : correctedCStarStar p p.χ < c) :
    remark5SpeedCondition p c waveSigma := by
  unfold remark5SpeedCondition
  exact (correctedCStarStar_remark_le p).trans_lt hc

theorem barrierSpeed_lt_of_correctedCStarStar_lt
    (p : CMParams) {c : ℝ}
    (hc : correctedCStarStar p p.χ < c) :
    waveMonotoneBarrierSpeed p < c :=
  (correctedCStarStar_barrier_le p).trans_lt hc

/-- Twice the natural half-energy is the scalar energy used by the theorem
statement. -/
def weightedEnergy
    (η c : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * weightedHalfEnergy η c u U t

theorem weightedEnergy_eq_coMovingWeightedL2Energy
    (η c : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t : ℝ) :
    weightedEnergy η c u U t =
      coMovingWeightedL2Energy η c u U t := by
  unfold weightedEnergy weightedHalfEnergy
    Chemotaxis.Paper1.wholeLineHalfEnergy coMovingWeightedL2Energy
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold weightedPopulation coMovingPath
  rw [sq_abs, mul_pow]
  have hexp : Real.exp (η * x) ^ 2 = Real.exp (2 * η * x) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- The full corrected energy is the squared weighted population norm. -/
theorem weightedEnergy_eq_weightedPopulationIntegral
    (η c : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t : ℝ) :
    weightedEnergy η c u U t =
      ∫ x, (weightedPopulation η (coMovingPath c u) U t x) ^ 2 := by
  unfold weightedEnergy weightedHalfEnergy
    Chemotaxis.Paper1.wholeLineHalfEnergy
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

/-- Doubling the half-energy derivative gives the derivative of the full
energy used in the theorem statement. -/
theorem weightedEnergy_hasDerivAt_of_half
    {η c t d : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hhalf : HasDerivAt (weightedHalfEnergy η c u U) d t) :
    HasDerivAt (weightedEnergy η c u U) (2 * d) t := by
  have hsimpa := hhalf.const_mul 2
  exact hsimpa

/-- Scalar conversion from the corrected half-energy inequality to the
full-energy differential inequality consumed by the Section 5 Gronwall
argument. -/
theorem weightedEnergy_deriv_le_of_half
    {η c t d q : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hhalf : HasDerivAt (weightedHalfEnergy η c u U) d t)
    (hle : d ≤ q * ∫ x,
      (weightedPopulation η (coMovingPath c u) U t x) ^ 2) :
    deriv (weightedEnergy η c u U) t ≤
      2 * q * weightedEnergy η c u U t := by
  have hfull := weightedEnergy_hasDerivAt_of_half hhalf
  rw [hfull.deriv,
    weightedEnergy_eq_weightedPopulationIntegral]
  nlinarith

/-- Two square-integrable continuous real fields have an integrable product.
This is the whole-line Young inequality in the exact form needed for the
energy boundary terms. -/
theorem integrable_mul_of_sq_integrable_of_continuous
    {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf2 : Integrable (fun x => (f x) ^ 2))
    (hg2 : Integrable (fun x => (g x) ^ 2)) :
    Integrable (fun x => f x * g x) := by
  let dom : ℝ → ℝ := fun x =>
    (1 / 2 : ℝ) * (f x) ^ 2 + (1 / 2 : ℝ) * (g x) ^ 2
  have hdom : Integrable dom := by
    dsimp [dom]
    exact (hf2.const_mul (1 / 2 : ℝ)).add
      (hg2.const_mul (1 / 2 : ℝ))
  refine Integrable.mono' hdom (hf.mul hg).aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs]
  have hyoung := two_mul_le_add_sq |f x| |g x|
  rw [sq_abs, sq_abs] at hyoung
  dsimp [dom]
  rw [abs_mul]
  nlinarith

/-- The whole-line boundary decay used by diffusion integration by parts and
drift cancellation follows from the weighted `H²` integrability already
needed by the energy identity.  Thus these four tail limits and the drift
product integrability are not independent Cauchy hypotheses. -/
theorem weightedPopulation_spatial_product_data
    {η t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (u t)) (hU2 : ContDiff ℝ 2 U)
    (hW2 : Integrable (fun x =>
      (weightedPopulation η u U t x) ^ 2))
    (hWx2 : Integrable (fun x =>
      (weightedPopulationX η u U t x) ^ 2))
    (hWWxx : Integrable (fun x =>
      weightedPopulation η u U t x *
        weightedPopulationXX η u U t x)) :
    Integrable (fun x =>
        weightedPopulationX η u U t x *
          weightedPopulation η u U t x) ∧
      Tendsto (fun x =>
        weightedPopulation η u U t x *
          weightedPopulationX η u U t x) atBot (𝓝 0) ∧
      Tendsto (fun x =>
        weightedPopulation η u U t x *
          weightedPopulationX η u U t x) atTop (𝓝 0) ∧
      Tendsto (fun x =>
        weightedPopulation η u U t x *
          weightedPopulation η u U t x) atBot (𝓝 0) ∧
      Tendsto (fun x =>
        weightedPopulation η u U t x *
          weightedPopulation η u U t x) atTop (𝓝 0) := by
  have hu1 : ContDiff ℝ 1 (u t) := hu2.of_le (by norm_num)
  have hU1 : ContDiff ℝ 1 U := hU2.of_le (by norm_num)
  have hWder : ∀ x,
      HasDerivAt (weightedPopulation η u U t)
        (weightedPopulationX η u U t x) x := by
    intro x
    exact weightedPopulation_space_hasDerivAt
      ((contDiff_one_iff_deriv.mp hu1).1 x)
      ((contDiff_one_iff_deriv.mp hU1).1 x)
  have hWxder : ∀ x,
      HasDerivAt (weightedPopulationX η u U t)
        (weightedPopulationXX η u U t x) x := by
    intro x
    exact weightedPopulationX_space_hasDerivAt hu2 hU2
  have hWcont : Continuous (weightedPopulation η u U t) :=
    continuous_iff_continuousAt.mpr fun x => (hWder x).continuousAt
  have hWxcont : Continuous (weightedPopulationX η u U t) :=
    continuous_iff_continuousAt.mpr fun x => (hWxder x).continuousAt
  have hWWx : Integrable (fun x =>
      weightedPopulation η u U t x *
        weightedPopulationX η u U t x) :=
    integrable_mul_of_sq_integrable_of_continuous
      hWcont hWxcont hW2 hWx2
  have hWxW : Integrable (fun x =>
      weightedPopulationX η u U t x *
        weightedPopulation η u U t x) := by
    simpa only [mul_comm] using hWWx
  have hWxWx : Integrable (fun x =>
      weightedPopulationX η u U t x *
        weightedPopulationX η u U t x) := by
    simpa only [pow_two] using hWx2
  have hdiffDerivInt : Integrable (fun x =>
      weightedPopulationX η u U t x *
          weightedPopulationX η u U t x +
        weightedPopulation η u U t x *
          weightedPopulationXX η u U t x) :=
    hWxWx.add hWWxx
  have hdiffDeriv : ∀ x, HasDerivAt
      (fun y => weightedPopulation η u U t y *
        weightedPopulationX η u U t y)
      (weightedPopulationX η u U t x *
          weightedPopulationX η u U t x +
        weightedPopulation η u U t x *
          weightedPopulationXX η u U t x) x := by
    intro x
    exact (hWder x).mul (hWxder x)
  have hdiffBot := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic
    (a := 0) (fun x _hx => hdiffDeriv x)
    hdiffDerivInt.integrableOn hWWx.integrableOn
  have hdiffTop := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (a := 0) (fun x _hx => hdiffDeriv x)
    hdiffDerivInt.integrableOn hWWx.integrableOn
  have hdriftInt : Integrable (fun x =>
      weightedPopulation η u U t x *
        weightedPopulation η u U t x) := by
    simpa only [pow_two] using hW2
  have hdriftDerivInt : Integrable (fun x =>
      weightedPopulationX η u U t x *
          weightedPopulation η u U t x +
        weightedPopulation η u U t x *
          weightedPopulationX η u U t x) :=
    hWxW.add hWWx
  have hdriftDeriv : ∀ x, HasDerivAt
      (fun y => weightedPopulation η u U t y *
        weightedPopulation η u U t y)
      (weightedPopulationX η u U t x *
          weightedPopulation η u U t x +
        weightedPopulation η u U t x *
          weightedPopulationX η u U t x) x := by
    intro x
    exact (hWder x).mul (hWder x)
  have hdriftBot := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic
    (a := 0) (fun x _hx => hdriftDeriv x)
    hdriftDerivInt.integrableOn hdriftInt.integrableOn
  have hdriftTop := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (a := 0) (fun x _hx => hdriftDeriv x)
    hdriftDerivInt.integrableOn hdriftInt.integrableOn
  exact ⟨hWxW, hdiffBot, hdiffTop, hdriftBot, hdriftTop⟩

/-- Lemma 5.3 in the exact moving-frame signal fields used by the corrected
energy identity.  The two elliptic equalities are the canonical-resolver
property of the Cauchy solution and of the wave; after those identifications,
no signal estimate remains external. -/
theorem weightedSignal_resolver_bounds
    (p : CMParams) {M η c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hM : 1 ≤ M) (hη : 0 < η) (hη1 : η < 1)
    (hu : IsCUnifBdd (coMovingPath c u t)) (hU : IsCUnifBdd U)
    (huM : ∀ x, coMovingPath c u t x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : coMovingPath c v t =
      frozenElliptic p (coMovingPath c u t))
    (hVEq : V = frozenElliptic p U)
    (hvDiff : Differentiable ℝ (coMovingPath c v t))
    (hVDiff : Differentiable ℝ V)
    (hclose : Integrable (fun x =>
      Real.exp (2 * η * x) *
        |coMovingPath c u t x - U x| ^ 2)) :
    (∫ x : ℝ,
        (weightedSignal η (coMovingPath c v) V t x) ^ 2) ≤
        weightedResolverVFactor p M η *
          ∫ x : ℝ,
            (weightedPopulation η (coMovingPath c u) U t x) ^ 2 ∧
      (∫ x : ℝ,
        (weightedSignalX η (coMovingPath c v) V t x) ^ 2) ≤
        weightedResolverVxFactor p M η *
          ∫ x : ℝ,
            (weightedPopulation η (coMovingPath c u) U t x) ^ 2 := by
  have hraw := weighted_frozenElliptic_difference_l2_bound p hM hη hη1
    hU hu hUM huM hclose
  dsimp only at hraw
  have hZ :
      (fun x => Real.exp (η * x) *
        (frozenElliptic p (coMovingPath c u t) x -
          frozenElliptic p U x)) =
        weightedSignal η (coMovingPath c v) V t := by
    funext x
    simp only [weightedSignal]
    rw [hvEq, hVEq]
  have hZderiv :
      deriv (weightedSignal η (coMovingPath c v) V t) =
        weightedSignalX η (coMovingPath c v) V t := by
    funext x
    exact (weightedSignal_space_hasDerivAt
      (hvDiff x) (hVDiff x)).deriv
  constructor
  · simpa only [weightedPopulation, weightedSignal, hvEq, hVEq,
      weightedResolverVFactor, sq_abs] using hraw.1
  · have hrawx := hraw.2
    rw [hZ, hZderiv] at hrawx
    simpa only [weightedPopulation, weightedResolverVxFactor,
      sq_abs] using hrawx

/-- Lemma 5.3 with the two square-integrability facts needed by the
whole-line remainder integral. -/
theorem weightedSignal_resolver_data
    (p : CMParams) {M η c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hM : 1 ≤ M) (hη : 0 < η) (hη1 : η < 1)
    (hu : IsCUnifBdd (coMovingPath c u t)) (hU : IsCUnifBdd U)
    (huM : ∀ x, coMovingPath c u t x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : coMovingPath c v t =
      frozenElliptic p (coMovingPath c u t))
    (hVEq : V = frozenElliptic p U)
    (hvDiff : Differentiable ℝ (coMovingPath c v t))
    (hVDiff : Differentiable ℝ V)
    (hclose : Integrable (fun x =>
      Real.exp (2 * η * x) *
        |coMovingPath c u t x - U x| ^ 2)) :
    Integrable (fun x =>
        (weightedSignal η (coMovingPath c v) V t x) ^ 2) ∧
      Integrable (fun x =>
        (weightedSignalX η (coMovingPath c v) V t x) ^ 2) ∧
      (∫ x : ℝ,
        (weightedSignal η (coMovingPath c v) V t x) ^ 2) ≤
        weightedResolverVFactor p M η *
          ∫ x : ℝ,
            (weightedPopulation η (coMovingPath c u) U t x) ^ 2 ∧
      (∫ x : ℝ,
        (weightedSignalX η (coMovingPath c v) V t x) ^ 2) ≤
        weightedResolverVxFactor p M η *
          ∫ x : ℝ,
            (weightedPopulation η (coMovingPath c u) U t x) ^ 2 := by
  have hraw := weighted_frozenElliptic_difference_l2_data p hM hη hη1
    hU hu hUM huM hclose
  dsimp only at hraw
  have hZ :
      (fun x => Real.exp (η * x) *
        (frozenElliptic p (coMovingPath c u t) x -
          frozenElliptic p U x)) =
        weightedSignal η (coMovingPath c v) V t := by
    funext x
    simp only [weightedSignal]
    rw [hvEq, hVEq]
  have hZderiv :
      deriv (weightedSignal η (coMovingPath c v) V t) =
        weightedSignalX η (coMovingPath c v) V t := by
    funext x
    exact (weightedSignal_space_hasDerivAt
      (hvDiff x) (hVDiff x)).deriv
  have hVint : Integrable (fun x =>
      (weightedSignal η (coMovingPath c v) V t x) ^ 2) := by
    refine hraw.1.congr (Filter.Eventually.of_forall fun x => ?_)
    change (Real.exp (η * x) *
      (frozenElliptic p (coMovingPath c u t) x -
        frozenElliptic p U x)) ^ 2 =
      (weightedSignal η (coMovingPath c v) V t x) ^ 2
    rw [congrFun hZ x]
  have hVxint : Integrable (fun x =>
      (weightedSignalX η (coMovingPath c v) V t x) ^ 2) := by
    have hx := hraw.2.1
    rw [hZ, hZderiv] at hx
    exact hx
  have hbounds := weightedSignal_resolver_bounds p hM hη hη1
    hu hU huM hUM hvEq hVEq hvDiff hVDiff hclose
  exact ⟨hVint, hVxint, hbounds.1, hbounds.2⟩

/-- Fixed-positive-time corrected energy inequality at an arbitrary common
population bound `M`.  This is the paper-faithful form used after choosing
`M > MChi` from the eventual limsup estimate. -/
theorem weightedHalfEnergy_deriv_le_common_of_timeLeibniz
    (p : CMParams) {M T η c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hχ : p.χ ≠ 0)
    (hc : correctedCStarStar p p.χ < c)
    (hη : 0 < η) (hηcap : η < stabilityWeightCap p)
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hMChiM : MChi p ≤ M)
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (huM : ∀ x, coMovingPath c u t x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : coMovingPath c v t =
      frozenElliptic p (coMovingPath c u t))
    (hclose : Integrable (fun x =>
      Real.exp (2 * η * x) *
        |coMovingPath c u t x - U x| ^ 2))
    (htime : deriv (weightedHalfEnergy η c u U) t =
      ∫ x, weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulationT η
          (coMovingMaterialTime c u) t x)
    (hdiff_int : Integrable (fun x =>
      weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulationXX η (coMovingPath c u) U t x))
    (hWx2 : Integrable (fun x =>
      (weightedPopulationX η (coMovingPath c u) U t x) ^ 2))
    (hdrift_int : Integrable (fun x =>
      weightedPopulationX η (coMovingPath c u) U t x *
        weightedPopulation η (coMovingPath c u) U t x))
    (hrem_int : Integrable
      (correctedRemainderDensity p η c
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation η (coMovingPath c u) U t)
        (weightedPopulationX η (coMovingPath c u) U t)
        (weightedSignal η (coMovingPath c v) V t)
        (weightedSignalX η (coMovingPath c v) V t) t))
    (hdiff_decay_bot : Tendsto (fun x =>
      weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulationX η (coMovingPath c u) U t x)
      atBot (𝓝 0))
    (hdiff_decay_top : Tendsto (fun x =>
      weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulationX η (coMovingPath c u) U t x)
      atTop (𝓝 0))
    (hdrift_decay_bot : Tendsto (fun x =>
      weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulation η (coMovingPath c u) U t x)
      atBot (𝓝 0))
    (hdrift_decay_top : Tendsto (fun x =>
      weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulation η (coMovingPath c u) U t x)
      atTop (𝓝 0)) :
    deriv (weightedHalfEnergy η c u U) t ≤
      weightQuadratic c (weightCommonA p M) (weightCommonB p M) η *
        ∫ x, (weightedPopulation η
          (coMovingPath c u) U t x) ^ 2 := by
  have hMChi1 : 1 ≤ MChi p := MChi_ge_one_of_travelingWave hTW hbound
  have hMChiPos : 0 < MChi p := zero_lt_one.trans_le hMChi1
  have hM1 : 1 ≤ M := hMChi1.trans hMChiM
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have huC : IsCUnifBdd (coMovingPath c u t) := by
    refine ⟨hu2.continuous, ⟨M, fun x => ?_⟩⟩
    rw [abs_of_nonneg (huM x).1]
    exact (huM x).2
  have hUC : IsCUnifBdd U :=
    U_isCUnifBdd_of_continuous hbound hreg.U_cont
  have hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M :=
    fun x => ⟨(hTW.U_pos x).le, (hbound.le_MChi x).trans hMChiM⟩
  have hVEq : V = frozenElliptic p U :=
    IsTravelingWave.V_eq_frozenElliptic_full hTW hbound hreg
  have hγ0 : 0 ≤ p.γ := zero_le_one.trans p.hγ
  have huγ : ∀ x, (coMovingPath c u t x) ^ p.γ ≤ M ^ p.γ :=
    fun x => Real.rpow_le_rpow (huM x).1 (huM x).2 hγ0
  have hvUpper : ∀ x,
      coMovingPath c v t x ≤ M ^ p.γ := by
    intro x
    rw [hvEq]
    exact frozenElliptic_le_of_rpow_le p (Real.rpow_nonneg hM0 _)
      hu2.continuous (fun y => (huM y).1) huγ x
  have hvM : ∀ x,
      coMovingPath c v t x ∈ Set.Icc (0 : ℝ) (M ^ p.γ) := by
    intro x
    constructor
    · rw [hvEq]
      exact frozenElliptic_nonneg p (fun y => (huM y).1) x
    · exact hvUpper x
  have hvDeriv : ∀ x,
      |deriv (coMovingPath c v t) x| ≤ M ^ p.γ := by
    intro x
    have hvUpper' := hvUpper x
    rw [hvEq] at hvUpper'
    rw [hvEq]
    exact (frozenElliptic_deriv_abs_le p huC (fun y => (huM y).1) x).trans
      hvUpper'
  have hspeed := remark5SpeedCondition_of_correctedCStarStar_lt p hc
  have hbarrier := barrierSpeed_lt_of_correctedCStarStar_lt p hc
  have hcoeff : ∀ x,
      |fluxB1 p (coMovingPath c u) (coMovingPath c v) t x| ≤
          commonB1 p M ∧
        |fluxB2 p (coMovingPath c u) (coMovingPath c v) U t x| ≤
          commonB2 p M ∧
        |fluxB3 p U x| ≤ commonB3 p M ∧
        |fluxB4 p U x| ≤ commonB4 p M := by
    intro x
    have hx := coefficientBounds_of_barrier_speed_common_bound p
      (sigma := waveSigma) (t := t) (x := x)
      (by norm_num [waveSigma]) hχ hspeed hbarrier hTW hreg hbound
      hMChiM (huM x) (hvDeriv x)
    simpa only [commonB1, commonB2, commonB3,
      commonB4, concreteLu] using hx
  have hη1 : η < 1 := by
    have hcap1 : stabilityWeightCap p ≤ 1 := by
      unfold stabilityWeightCap
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
    exact hηcap.trans_le hcap1
  have hsignal := weightedSignal_resolver_data p hM1 hη hη1
    huC hUC huM hUM hvEq hVEq
    (hv2.differentiable (by norm_num))
    (hV2.differentiable (by norm_num)) hclose
  have hW2 : Integrable (fun x =>
      (weightedPopulation η (coMovingPath c u) U t x) ^ 2) := by
    refine hclose.congr (Filter.Eventually.of_forall fun x => ?_)
    change Real.exp (2 * η * x) *
        |coMovingPath c u t x - U x| ^ 2 =
      (Real.exp (η * x) * (coMovingPath c u t x - U x)) ^ 2
    rw [mul_pow, sq_abs,
      show Real.exp (η * x) ^ 2 = Real.exp (2 * η * x) by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring]
  have hpoint := correctedWeightedDensity_identity_of_classical p
    (η := η)
    hsol ht0 htT hTW (fun x => (huM x).1)
    (hu2.of_le (by norm_num)) hv2
    (hU2.of_le (by norm_num)) hV2
  have hpde := correctedWeightedTimeIntegral_eq p hpoint
    hdiff_int hdrift_int hrem_int
  have hgrad_int : Integrable (fun x =>
      weightedPopulationX η (coMovingPath c u) U t x *
        weightedPopulationX η (coMovingPath c u) U t x) := by
    simpa only [pow_two] using hWx2
  have hdiff := weightedPopulation_diffusion_ibp hu2 hU2
    hdiff_int hgrad_int hdiff_decay_bot hdiff_decay_top
  have hdrift := weightedPopulation_driftIntegral_eq_zero
    (hu2.of_le (by norm_num)) (hU2.of_le (by norm_num)) hdrift_int
    hdrift_decay_bot hdrift_decay_top
  obtain ⟨hB1, hB2, hB3, hB4, hK⟩ :=
    commonBounds_nonneg p hM0 hMChiPos
  have hraw0 := correctedRemainderIntegral_le p hη.le hM0
    hB3 hB4 huM hUM hvM
    (fun x => (hcoeff x).1) (fun x => (hcoeff x).2.1)
    (fun x => (hcoeff x).2.2.1) (fun x => (hcoeff x).2.2.2)
    hrem_int hWx2 hW2 hsignal.2.1 hsignal.1
  have hresolved := correctedRemainderIntegral_le_of_resolver p
    hη.le hB3 hB4 hraw0 hsignal.2.2.2 hsignal.2.2.1
  have hraw :
      (∫ x, correctedRemainderDensity p η c
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation η (coMovingPath c u) U t)
        (weightedPopulationX η (coMovingPath c u) U t)
        (weightedSignal η (coMovingPath c v) V t)
        (weightedSignalX η (coMovingPath c v) V t) t x) ≤
      (1 / 2 : ℝ) * (∫ x,
        (weightedPopulationX η (coMovingPath c u) U t x) ^ 2) +
      rawW2Coefficient p η c M
        (commonB1 p M) (commonB2 p M)
        (commonB3 p M) (commonB4 p M) *
          (∫ x, (weightedPopulation η
            (coMovingPath c u) U t x) ^ 2) +
      (|p.χ| * commonB3 p M / 2) *
        weightedResolverVxFactor p M η *
          (∫ x, (weightedPopulation η
            (coMovingPath c u) U t x) ^ 2) +
      (|p.χ| * (η * commonB3 p M + commonB4 p M) / 2) *
        weightedResolverVFactor p M η *
          (∫ x, (weightedPopulation η
            (coMovingPath c u) U t x) ^ 2) := by
    unfold resolvedW2Coefficient at hresolved
    convert hresolved using 1; ring
  have hcaps := weightedResolverFactors_le_cap p hχ hM0 hη.le hηcap
  have hfinal := correctedHalfEnergy_deriv_le_corrected531 p
    hη.le hB3 hB4 htime hpde hdiff hdrift hraw
    weightedPopulation_gradientIntegral_nonneg
    (integral_nonneg fun _ => sq_nonneg _)
    hcaps.1 hcaps.2
  simpa only [weightCommonA, weightCommonB,
    commonResolverK] using hfinal


/-- Fixed-positive-time corrected inequality for the full energy.  Unlike the
equality-only interface above, this version retains the actual
`HasDerivAt` witness produced by dominated time differentiation, so the
doubling from half-energy to the headline energy is justified at the
derivative level. -/
theorem weightedEnergy_deriv_le_common_of_halfDerivative
    (p : CMParams) {M T η c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hχ : p.χ ≠ 0)
    (hc : correctedCStarStar p p.χ < c)
    (hη : 0 < η) (hηcap : η < stabilityWeightCap p)
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hMChiM : MChi p ≤ M)
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (huM : ∀ x, coMovingPath c u t x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : coMovingPath c v t =
      frozenElliptic p (coMovingPath c u t))
    (hclose : Integrable (fun x =>
      Real.exp (2 * η * x) *
        |coMovingPath c u t x - U x| ^ 2))
    (hhalf : HasDerivAt (weightedHalfEnergy η c u U)
      (∫ x, weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulationT η
          (coMovingMaterialTime c u) t x) t)
    (hdiff_int : Integrable (fun x =>
      weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulationXX η (coMovingPath c u) U t x))
    (hWx2 : Integrable (fun x =>
      (weightedPopulationX η (coMovingPath c u) U t x) ^ 2))
    (hdrift_int : Integrable (fun x =>
      weightedPopulationX η (coMovingPath c u) U t x *
        weightedPopulation η (coMovingPath c u) U t x))
    (hrem_int : Integrable
      (correctedRemainderDensity p η c
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation η (coMovingPath c u) U t)
        (weightedPopulationX η (coMovingPath c u) U t)
        (weightedSignal η (coMovingPath c v) V t)
        (weightedSignalX η (coMovingPath c v) V t) t))
    (hdiff_decay_bot : Tendsto (fun x =>
      weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulationX η (coMovingPath c u) U t x)
      atBot (𝓝 0))
    (hdiff_decay_top : Tendsto (fun x =>
      weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulationX η (coMovingPath c u) U t x)
      atTop (𝓝 0))
    (hdrift_decay_bot : Tendsto (fun x =>
      weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulation η (coMovingPath c u) U t x)
      atBot (𝓝 0))
    (hdrift_decay_top : Tendsto (fun x =>
      weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulation η (coMovingPath c u) U t x)
      atTop (𝓝 0)) :
    deriv (weightedEnergy η c u U) t ≤
      2 * weightQuadratic c (weightCommonA p M)
        (weightCommonB p M) η * weightedEnergy η c u U t := by
  have hhalf_le :=
    weightedHalfEnergy_deriv_le_common_of_timeLeibniz p hχ hc
      hη hηcap hsol ht0 htT hTW hreg hbound hMChiM hu2 hv2 hU2 hV2 huM
      hvEq hclose hhalf.deriv hdiff_int hWx2 hdrift_int hrem_int
      hdiff_decay_bot hdiff_decay_top hdrift_decay_bot hdrift_decay_top
  apply weightedEnergy_deriv_le_of_half hhalf
  rw [← hhalf.deriv]
  exact hhalf_le


/-- Reduced full-energy producer.  The drift product and all four endpoint
limits are derived from the weighted `H²` data, leaving only the three genuine
whole-line integrability inputs: `W·Wxx`, `Wx²`, and the nonlinear
remainder. -/
theorem weightedEnergy_deriv_le_common_of_coreIntegrability
    (p : CMParams) {M T η c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hχ : p.χ ≠ 0)
    (hc : correctedCStarStar p p.χ < c)
    (hη : 0 < η) (hηcap : η < stabilityWeightCap p)
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hMChiM : MChi p ≤ M)
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (huM : ∀ x, coMovingPath c u t x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : coMovingPath c v t =
      frozenElliptic p (coMovingPath c u t))
    (hclose : Integrable (fun x =>
      Real.exp (2 * η * x) *
        |coMovingPath c u t x - U x| ^ 2))
    (hhalf : HasDerivAt (weightedHalfEnergy η c u U)
      (∫ x, weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulationT η
          (coMovingMaterialTime c u) t x) t)
    (hdiff_int : Integrable (fun x =>
      weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulationXX η (coMovingPath c u) U t x))
    (hWx2 : Integrable (fun x =>
      (weightedPopulationX η (coMovingPath c u) U t x) ^ 2))
    (hrem_int : Integrable
      (correctedRemainderDensity p η c
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation η (coMovingPath c u) U t)
        (weightedPopulationX η (coMovingPath c u) U t)
        (weightedSignal η (coMovingPath c v) V t)
        (weightedSignalX η (coMovingPath c v) V t) t)) :
    deriv (weightedEnergy η c u U) t ≤
      2 * weightQuadratic c (weightCommonA p M)
        (weightCommonB p M) η * weightedEnergy η c u U t := by
  have hW2 : Integrable (fun x =>
      (weightedPopulation η (coMovingPath c u) U t x) ^ 2) := by
    refine hclose.congr (Filter.Eventually.of_forall fun x => ?_)
    change Real.exp (2 * η * x) *
        |coMovingPath c u t x - U x| ^ 2 =
      (Real.exp (η * x) * (coMovingPath c u t x - U x)) ^ 2
    rw [mul_pow, sq_abs,
      show Real.exp (η * x) ^ 2 = Real.exp (2 * η * x) by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring]
  obtain ⟨hdrift_int, hdiff_decay_bot, hdiff_decay_top,
      hdrift_decay_bot, hdrift_decay_top⟩ :=
    weightedPopulation_spatial_product_data hu2 hU2
      hW2 hWx2 hdiff_int
  exact weightedEnergy_deriv_le_common_of_halfDerivative p hχ hc
    hη hηcap hsol ht0 htT hTW hreg hbound hMChiM hu2 hv2 hU2 hV2 huM
    hvEq hclose hhalf hdiff_int hWx2 hdrift_int hrem_int
    hdiff_decay_bot hdiff_decay_top hdrift_decay_bot hdrift_decay_top


section Theorem12EnergyProducerAxiomAudit


end Theorem12EnergyProducerAxiomAudit

end Chemotaxis.Paper1
