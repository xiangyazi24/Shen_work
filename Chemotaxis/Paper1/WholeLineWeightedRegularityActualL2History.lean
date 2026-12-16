import Chemotaxis.Paper1.WholeLineWeightedRegularityActualHistory
import Chemotaxis.Paper1.WholeLineWeightedRegularityCanonicalSlice
import Chemotaxis.Paper1.WholeLineWeightedRegularityBUCHistory
import Chemotaxis.Paper1.WholeLineWeightedRegularityBUCTranslate
import Chemotaxis.Paper1.WholeLineWeightedRegularityPicard

open Chemotaxis.Paper1

open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal

noncomputable section
namespace Chemotaxis.Paper1

theorem capWeightSqrt_le_plateau
    (eta R x : ℝ) :
    capWeightSqrt eta R x ≤ Real.exp (eta * R) := by
  unfold capWeightSqrt
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · calc
      capWeight eta R x ≤ Real.exp (2 * eta * R) :=
        capWeight_le_plateau eta R x
      _ = Real.exp (eta * R) ^ 2 := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring

theorem capWeightSqrt_hasDerivAt
    (eta R x : ℝ) :
    HasDerivAt (capWeightSqrt eta R)
      (eta * capWeightSqrt eta R x /
        (1 + Real.exp (2 * eta * (x - R)))) x := by
  have h := (capWeight_hasDerivAt eta R x).sqrt
    (ne_of_gt (capWeight_pos eta R x))
  unfold capWeightSqrt
  convert h using 1
  have hs : Real.sqrt (capWeight eta R x) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (capWeight_pos eta R x))
  field_simp [hs]
  rw [Real.sq_sqrt (capWeight_pos eta R x).le]

theorem capWeightSqrt_abs_deriv_le
    {eta : ℝ} (heta : 0 ≤ eta) (R x : ℝ) :
    |deriv (capWeightSqrt eta R) x| ≤
      eta * Real.exp (eta * R) := by
  rw [(capWeightSqrt_hasDerivAt eta R x).deriv,
    abs_of_nonneg (div_nonneg
      (mul_nonneg heta (capWeightSqrt_pos eta R x).le) (by positivity))]
  have hden : 1 ≤ 1 + Real.exp (2 * eta * (x - R)) := by
    linarith [Real.exp_pos (2 * eta * (x - R))]
  calc
    eta * capWeightSqrt eta R x /
          (1 + Real.exp (2 * eta * (x - R))) ≤
        eta * capWeightSqrt eta R x :=
      div_le_self (mul_nonneg heta (capWeightSqrt_pos eta R x).le) hden
    _ ≤ eta * Real.exp (eta * R) :=
      mul_le_mul_of_nonneg_left (capWeightSqrt_le_plateau eta R x) heta

theorem capWeightSqrt_lipschitz
    {eta : ℝ} (heta : 0 ≤ eta) (R : ℝ) :
    LipschitzWith (Real.toNNReal (eta * Real.exp (eta * R)))
      (capWeightSqrt eta R) := by
  apply lipschitzWith_of_nnnorm_deriv_le
  · intro x
    exact (capWeightSqrt_hasDerivAt eta R x).differentiableAt
  · intro x
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
      Real.coe_toNNReal _ (mul_nonneg heta (Real.exp_pos _).le)]
    exact capWeightSqrt_abs_deriv_le heta R x



/-- Pointwise multiplication by the fixed cap square root as a BUC map. -/
def capWeightSqrtMulBUC
    (eta R : ℝ) (heta : 0 ≤ eta) (u : WholeLineBUC) : WholeLineBUC :=
  wholeLineBUCOfUniformBound
    (fun x => capWeightSqrt eta R x * u.1 x)
    (uniformContinuous_mul_of_bounded
      (capWeightSqrt_lipschitz heta R).uniformContinuous u.2
      (fun x => by
        rw [abs_of_pos (capWeightSqrt_pos eta R x)]
        exact capWeightSqrt_le_plateau eta R x)
      (fun x => WholeLineBUC.abs_apply_le_norm u x))
    (Real.exp (eta * R) * ‖u‖)
    (fun x => by
      rw [abs_mul]
      exact mul_le_mul
        (by
          rw [abs_of_pos (capWeightSqrt_pos eta R x)]
          exact capWeightSqrt_le_plateau eta R x)
        (WholeLineBUC.abs_apply_le_norm u x)
        (abs_nonneg _) (Real.exp_pos _).le)

@[simp] theorem capWeightSqrtMulBUC_apply
    (eta R : ℝ) (heta : 0 ≤ eta) (u : WholeLineBUC) (x : ℝ) :
    (capWeightSqrtMulBUC eta R heta u).1 x =
      capWeightSqrt eta R x * u.1 x := rfl

theorem capWeightSqrtMulBUC_dist_le
    (eta R : ℝ) (heta : 0 ≤ eta) (u v : WholeLineBUC) :
    dist (capWeightSqrtMulBUC eta R heta u)
        (capWeightSqrtMulBUC eta R heta v) ≤
      Real.exp (eta * R) * dist u v := by
  change dist
      (capWeightSqrtMulBUC eta R heta u).1
      (capWeightSqrtMulBUC eta R heta v).1 ≤ _
  rw [BoundedContinuousFunction.dist_le_iff_of_nonempty]
  intro x
  rw [Real.dist_eq]
  change |capWeightSqrt eta R x * u.1 x -
      capWeightSqrt eta R x * v.1 x| ≤ _
  rw [← mul_sub, abs_mul]
  have hpoint : |u.1 x - v.1 x| ≤ dist u v := by
    change dist (u.1 x) (v.1 x) ≤ dist u.1 v.1
    exact BoundedContinuousFunction.dist_coe_le_dist x
  exact mul_le_mul
    (by
      rw [abs_of_pos (capWeightSqrt_pos eta R x)]
      exact capWeightSqrt_le_plateau eta R x)
    hpoint (abs_nonneg _) (Real.exp_pos _).le

theorem capWeightSqrtMulBUC_lipschitz
    (eta R : ℝ) (heta : 0 ≤ eta) :
    LipschitzWith (Real.toNNReal (Real.exp (eta * R)))
      (capWeightSqrtMulBUC eta R heta) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro u v
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
  exact capWeightSqrtMulBUC_dist_le eta R heta u v

theorem wholeLineBUCTranslate_dist_le_prime
    (a : ℝ) (u v : WholeLineBUC) :
    dist (wholeLineBUCTranslate a u) (wholeLineBUCTranslate a v) ≤
      dist u v := by
  change dist (wholeLineBUCTranslate a u).1
      (wholeLineBUCTranslate a v).1 ≤ dist u.1 v.1
  rw [BoundedContinuousFunction.dist_le_iff_of_nonempty]
  intro x
  change dist (u.1 (x + a)) (v.1 (x + a)) ≤ dist u.1 v.1
  exact BoundedContinuousFunction.dist_coe_le_dist (x + a)

theorem wholeLineBUCTranslate_lipschitz_prime
    (a : ℝ) :
    LipschitzWith 1 (wholeLineBUCTranslate a) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro u v
  simpa only [NNReal.coe_one, one_mul] using
    wholeLineBUCTranslate_dist_le_prime a u v

/-- Pointwise difference with an explicit BUC construction.  Keeping this
away from the reducible submodule's inherited `Sub` instance also makes the
topological continuity proof instance-stable. -/
def wholeLineBUCPointwiseSub (u v : WholeLineBUC) : WholeLineBUC :=
  wholeLineBUCOfUniformBound
    (fun x => u.1 x - v.1 x)
    (u.2.sub v.2)
    (‖u‖ + ‖v‖)
    (fun x => by
      exact (abs_sub (u.1 x) (v.1 x)).trans
        (add_le_add (WholeLineBUC.abs_apply_le_norm u x)
          (WholeLineBUC.abs_apply_le_norm v x)))

@[simp] theorem wholeLineBUCPointwiseSub_apply
    (u v : WholeLineBUC) (x : ℝ) :
    (wholeLineBUCPointwiseSub u v).1 x = u.1 x - v.1 x := rfl

theorem wholeLineBUCPointwiseSub_dist_le
    (u₂ u₁ v₂ v₁ : WholeLineBUC) :
    dist (wholeLineBUCPointwiseSub u₂ u₁)
        (wholeLineBUCPointwiseSub v₂ v₁) ≤
      dist u₂ v₂ + dist u₁ v₁ := by
  change dist (wholeLineBUCPointwiseSub u₂ u₁).1
      (wholeLineBUCPointwiseSub v₂ v₁).1 ≤ _
  rw [BoundedContinuousFunction.dist_le_iff_of_nonempty]
  intro x
  rw [Real.dist_eq]
  change |(u₂.1 x - u₁.1 x) - (v₂.1 x - v₁.1 x)| ≤ _
  calc
    |(u₂.1 x - u₁.1 x) - (v₂.1 x - v₁.1 x)| ≤
        |u₂.1 x - v₂.1 x| + |u₁.1 x - v₁.1 x| := by
      rw [show (u₂.1 x - u₁.1 x) - (v₂.1 x - v₁.1 x) =
        (u₂.1 x - v₂.1 x) - (u₁.1 x - v₁.1 x) by ring]
      exact abs_sub _ _
    _ ≤ dist u₂ v₂ + dist u₁ v₁ := by
      apply add_le_add
      · change dist (u₂.1 x) (v₂.1 x) ≤ dist u₂.1 v₂.1
        exact BoundedContinuousFunction.dist_coe_le_dist x
      · change dist (u₁.1 x) (v₁.1 x) ≤ dist u₁.1 v₁.1
        exact BoundedContinuousFunction.dist_coe_le_dist x

theorem wholeLineBUCPointwiseSub_continuousOn
    {f g : ℝ → WholeLineBUC} {S : Set ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun s => wholeLineBUCPointwiseSub (f s) (g s)) S := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro eps heps
  obtain ⟨δf, hδf, hfmod⟩ := (Metric.continuousWithinAt_iff.mp (hf s hs))
    (eps / 2) (by linarith)
  obtain ⟨δg, hδg, hgmod⟩ := (Metric.continuousWithinAt_iff.mp (hg s hs))
    (eps / 2) (by linarith)
  refine ⟨min δf δg, lt_min hδf hδg, ?_⟩
  intro y hyS hys
  have hfy := hfmod hyS (lt_of_lt_of_le hys (min_le_left _ _))
  have hgy := hgmod hyS (lt_of_lt_of_le hys (min_le_right _ _))
  exact lt_of_le_of_lt
    (wholeLineBUCPointwiseSub_dist_le (f y) (g y) (f s) (g s))
    (by linarith)

/-- The cap-conjugated chemotaxis slice in a moving-frame Picard comparison. -/
def capWeightedPicardChemotaxisBUCHistory
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (eta R c : ℝ) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) (t s : ℝ) : WholeLineBUC :=
  capWeightSqrtMulBUC eta R heta
    ((-p.χ) • wholeLineBUCTranslate (c * t)
      (wholeLineBUCPointwiseSub
        (wholeLineCauchyGradientBUCIntegrand p hM hT U₂ t s)
        (wholeLineCauchyGradientBUCIntegrand p hM hT U₁ t s)))

/-- BUC-valued cap-conjugated reaction history. -/
def capWeightedPicardReactionBUCHistory
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (eta R c : ℝ) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) (t s : ℝ) : WholeLineBUC :=
  capWeightSqrtMulBUC eta R heta
    (wholeLineBUCTranslate (c * t)
      (wholeLineBUCPointwiseSub
        (wholeLineCauchyValueBUCIntegrand p hM hT U₂ t s)
        (wholeLineCauchyValueBUCIntegrand p hM hT U₁ t s)))

/-- Scalar heat convolution preserves pointwise differences of BUC inputs.
This is stated at the scalar operator level to avoid the duplicate additive
instances carried by the reducible BUC submodule abbreviation. -/
theorem capWeightedPicardChemotaxisBUCHistory_apply_of_lt
    (p : CMParams) {M T eta R c t s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) (hst : s < t) (x : ℝ) :
    (capWeightedPicardChemotaxisBUCHistory
        p hM hT eta R c heta U₂ U₁ t s).1 x =
      capWeightedPicardChemotaxisHistoryRaw
        p hM hT eta R c U₂ U₁ t s x := by
  rw [capWeightedPicardChemotaxisHistoryRaw_eq_gradientBUCIntegrand
    p hM hT U₂ U₁ hst x]
  simp only [capWeightedPicardChemotaxisBUCHistory,
    capWeightSqrtMulBUC_apply, wholeLineBUCTranslate_apply,
    Submodule.coe_smul_of_tower, BoundedContinuousFunction.coe_smul,
    wholeLineBUCPointwiseSub_apply, smul_eq_mul]
  ring

theorem capWeightedPicardReactionBUCHistory_apply_of_lt
    (p : CMParams) {M T eta R c t s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) (hst : s < t) (x : ℝ) :
    (capWeightedPicardReactionBUCHistory
        p hM hT eta R c heta U₂ U₁ t s).1 x =
      capWeightedPicardReactionHistoryRaw
        p hM hT eta R c U₂ U₁ t s x := by
  rw [capWeightedPicardReactionHistoryRaw_eq_valueBUCIntegrand
    p hM hT U₂ U₁ hst x]
  simp only [capWeightedPicardReactionBUCHistory,
    capWeightSqrtMulBUC_apply, wholeLineBUCTranslate_apply,
    wholeLineBUCPointwiseSub_apply]

theorem capWeightedPicardChemotaxisBUCHistory_continuousOn_Iio
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) :
    ContinuousOn
      (capWeightedPicardChemotaxisBUCHistory
        p hM hT eta R c heta U₂ U₁ t) (Set.Iio t) := by
  have hsub : ContinuousOn
      (fun s => wholeLineBUCPointwiseSub
        (wholeLineCauchyGradientBUCIntegrand p hM hT U₂ t s)
        (wholeLineCauchyGradientBUCIntegrand p hM hT U₁ t s))
      (Set.Iio t) :=
    wholeLineBUCPointwiseSub_continuousOn
      (wholeLineCauchyGradientBUCIntegrand_continuousOn_Iio
        p hM hT U₂)
      (wholeLineCauchyGradientBUCIntegrand_continuousOn_Iio
        p hM hT U₁)
  have htrans : ContinuousOn
      (fun s => wholeLineBUCTranslate (c * t)
        (wholeLineBUCPointwiseSub
          (wholeLineCauchyGradientBUCIntegrand p hM hT U₂ t s)
          (wholeLineCauchyGradientBUCIntegrand p hM hT U₁ t s)))
      (Set.Iio t) :=
    by
      simpa only [Function.comp_def] using
        (wholeLineBUCTranslate_lipschitz_prime (c * t)).continuous.comp_continuousOn hsub
  have hsmul : ContinuousOn
      (fun s => (-p.χ) • wholeLineBUCTranslate (c * t)
        (wholeLineBUCPointwiseSub
          (wholeLineCauchyGradientBUCIntegrand p hM hT U₂ t s)
          (wholeLineCauchyGradientBUCIntegrand p hM hT U₁ t s)))
      (Set.Iio t) := htrans.const_smul (-p.χ)
  unfold capWeightedPicardChemotaxisBUCHistory
  exact (capWeightSqrtMulBUC_lipschitz eta R heta).continuous.comp_continuousOn hsmul

theorem capWeightedPicardReactionBUCHistory_continuousOn_Iio
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) :
    ContinuousOn
      (capWeightedPicardReactionBUCHistory
        p hM hT eta R c heta U₂ U₁ t) (Set.Iio t) := by
  have hsub : ContinuousOn
      (fun s => wholeLineBUCPointwiseSub
        (wholeLineCauchyValueBUCIntegrand p hM hT U₂ t s)
        (wholeLineCauchyValueBUCIntegrand p hM hT U₁ t s))
      (Set.Iio t) :=
    wholeLineBUCPointwiseSub_continuousOn
      (wholeLineCauchyValueBUCIntegrand_continuousOn_Iio
        p hM hT U₂)
      (wholeLineCauchyValueBUCIntegrand_continuousOn_Iio
        p hM hT U₁)
  have htrans : ContinuousOn
      (fun s => wholeLineBUCTranslate (c * t)
        (wholeLineBUCPointwiseSub
          (wholeLineCauchyValueBUCIntegrand p hM hT U₂ t s)
          (wholeLineCauchyValueBUCIntegrand p hM hT U₁ t s)))
      (Set.Iio t) :=
    by
      simpa only [Function.comp_def] using
        (wholeLineBUCTranslate_lipschitz_prime (c * t)).continuous.comp_continuousOn hsub
  exact (capWeightSqrtMulBUC_lipschitz eta R heta).continuous.comp_continuousOn htrans

/-- Terminal-zero totalization of the BUC chemotaxis history. -/
def capWeightedPicardChemotaxisBUCHistoryIio
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (eta R c : ℝ) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) (t s : ℝ) : WholeLineBUC :=
  if s < t then
    capWeightedPicardChemotaxisBUCHistory
      p hM hT eta R c heta U₂ U₁ t s
  else 0

/-- Terminal-zero totalization of the BUC reaction history. -/
def capWeightedPicardReactionBUCHistoryIio
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (eta R c : ℝ) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) (t s : ℝ) : WholeLineBUC :=
  if s < t then
    capWeightedPicardReactionBUCHistory
      p hM hT eta R c heta U₂ U₁ t s
  else 0

theorem capWeightedPicardChemotaxisBUCHistoryIio_continuousOn_Iio
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) :
    ContinuousOn
      (capWeightedPicardChemotaxisBUCHistoryIio
        p hM hT eta R c heta U₂ U₁ t) (Set.Iio t) := by
  refine (capWeightedPicardChemotaxisBUCHistory_continuousOn_Iio
    p hM hT (R := R) (c := c) heta U₂ U₁).congr ?_
  intro s hs
  have hst : s < t := hs
  simp only [capWeightedPicardChemotaxisBUCHistoryIio, if_pos hst]

theorem capWeightedPicardReactionBUCHistoryIio_continuousOn_Iio
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) :
    ContinuousOn
      (capWeightedPicardReactionBUCHistoryIio
        p hM hT eta R c heta U₂ U₁ t) (Set.Iio t) := by
  refine (capWeightedPicardReactionBUCHistory_continuousOn_Iio
    p hM hT (R := R) (c := c) heta U₂ U₁).congr ?_
  intro s hs
  have hst : s < t := hs
  simp only [capWeightedPicardReactionBUCHistoryIio, if_pos hst]

theorem capWeightedPicardChemotaxisBUCHistoryIio_aestronglyMeasurable
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) :
    AEStronglyMeasurable
      (capWeightedPicardChemotaxisBUCHistoryIio
        p hM hT eta R c heta U₂ U₁ t) volume := by
  let F := capWeightedPicardChemotaxisBUCHistory
    p hM hT eta R c heta U₂ U₁ t
  have hFIio : AEStronglyMeasurable F (volume.restrict (Set.Iio t)) :=
    (capWeightedPicardChemotaxisBUCHistory_continuousOn_Iio
      p hM hT heta U₂ U₁).aestronglyMeasurable measurableSet_Iio
  have hind : AEStronglyMeasurable ((Set.Iio t).indicator F) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Iio).2 hFIio
  exact hind.congr (Eventually.of_forall fun s => by
    simp only [Set.indicator_apply, Set.mem_Iio]
    by_cases hst : s < t
    · simp [capWeightedPicardChemotaxisBUCHistoryIio, F, hst]
    · simp [capWeightedPicardChemotaxisBUCHistoryIio, F, hst])

theorem capWeightedPicardReactionBUCHistoryIio_aestronglyMeasurable
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) :
    AEStronglyMeasurable
      (capWeightedPicardReactionBUCHistoryIio
        p hM hT eta R c heta U₂ U₁ t) volume := by
  let F := capWeightedPicardReactionBUCHistory
    p hM hT eta R c heta U₂ U₁ t
  have hFIio : AEStronglyMeasurable F (volume.restrict (Set.Iio t)) :=
    (capWeightedPicardReactionBUCHistory_continuousOn_Iio
      p hM hT heta U₂ U₁).aestronglyMeasurable measurableSet_Iio
  have hind : AEStronglyMeasurable ((Set.Iio t).indicator F) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Iio).2 hFIio
  exact hind.congr (Eventually.of_forall fun s => by
    simp only [Set.indicator_apply, Set.mem_Iio]
    by_cases hst : s < t
    · simp [capWeightedPicardReactionBUCHistoryIio, F, hst]
    · simp [capWeightedPicardReactionBUCHistoryIio, F, hst])

theorem capWeightSqrtMulBUC_norm_le
    (eta R : ℝ) (heta : 0 ≤ eta) (u : WholeLineBUC) :
    ‖capWeightSqrtMulBUC eta R heta u‖ ≤
      Real.exp (eta * R) * ‖u‖ := by
  change ‖(capWeightSqrtMulBUC eta R heta u).1‖ ≤ _
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg u))).2
  intro x
  change |capWeightSqrt eta R x * u.1 x| ≤ Real.exp (eta * R) * ‖u‖
  rw [abs_mul]
  exact mul_le_mul
    (by
      rw [abs_of_pos (capWeightSqrt_pos eta R x)]
      exact capWeightSqrt_le_plateau eta R x)
    (WholeLineBUC.abs_apply_le_norm u x)
    (abs_nonneg _) (Real.exp_pos _).le

theorem wholeLineBUCTranslate_norm_le_prime
    (a : ℝ) (u : WholeLineBUC) :
    ‖wholeLineBUCTranslate a u‖ ≤ ‖u‖ := by
  change ‖(wholeLineBUCTranslate a u).1‖ ≤ ‖u.1‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg u.1)).2
  intro x
  exact WholeLineBUC.abs_apply_le_norm u (x + a)

theorem wholeLineBUCPointwiseSub_norm_le_dist
    (u v : WholeLineBUC) :
    ‖wholeLineBUCPointwiseSub u v‖ ≤ dist u v := by
  change ‖(wholeLineBUCPointwiseSub u v).1‖ ≤ dist u.1 v.1
  apply (BoundedContinuousFunction.norm_le dist_nonneg).2
  intro x
  change |u.1 x - v.1 x| ≤ dist u.1 v.1
  exact BoundedContinuousFunction.dist_coe_le_dist
    (f := u.1) (g := v.1) (x : ℝ)

theorem capWeightedPicardChemotaxisBUCHistoryIio_norm_le
    (p : CMParams) {M T eta R c t s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) (hst : s < t) :
    ‖capWeightedPicardChemotaxisBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t s‖ ≤
      Real.exp (eta * R) * |p.χ| *
        ((2 / Real.sqrt (4 * Real.pi)) *
          (wholeLineCauchyFluxLip p M * dist U₂ U₁)) *
            (t - s) ^ (-(1 / 2 : ℝ)) := by
  let I₂ := wholeLineCauchyGradientBUCIntegrand p hM hT U₂ t s
  let I₁ := wholeLineCauchyGradientBUCIntegrand p hM hT U₁ t s
  have hdist : dist I₂ I₁ ≤
      ((2 / Real.sqrt (4 * Real.pi)) *
        (wholeLineCauchyFluxLip p M * dist U₂ U₁)) *
          (t - s) ^ (-(1 / 2 : ℝ)) := by
    rw [WholeLineBUC.dist_eq_norm_sub]
    exact wholeLineCauchyGradientBUCIntegrand_sub_norm_le
      p hM hT U₂ U₁ hst
  rw [capWeightedPicardChemotaxisBUCHistoryIio, if_pos hst]
  calc
    ‖capWeightedPicardChemotaxisBUCHistory
        p hM hT eta R c heta U₂ U₁ t s‖ ≤
        Real.exp (eta * R) *
          ‖(-p.χ) • wholeLineBUCTranslate (c * t)
            (wholeLineBUCPointwiseSub I₂ I₁)‖ :=
      capWeightSqrtMulBUC_norm_le eta R heta _
    _ = Real.exp (eta * R) * |p.χ| *
          ‖wholeLineBUCTranslate (c * t)
            (wholeLineBUCPointwiseSub I₂ I₁)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      ring
    _ ≤ Real.exp (eta * R) * |p.χ| *
          ‖wholeLineBUCPointwiseSub I₂ I₁‖ := by
      gcongr
      exact wholeLineBUCTranslate_norm_le_prime _ _
    _ ≤ Real.exp (eta * R) * |p.χ| * dist I₂ I₁ := by
      gcongr
      exact wholeLineBUCPointwiseSub_norm_le_dist I₂ I₁
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hdist
        (mul_nonneg (Real.exp_pos (eta * R)).le (abs_nonneg p.χ))
      exact le_of_le_of_eq h (by ring)

theorem capWeightedPicardReactionBUCHistoryIio_norm_le
    (p : CMParams) {M T eta R c t s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) (hst : s < t) :
    ‖capWeightedPicardReactionBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t s‖ ≤
      Real.exp (eta * R) *
        ((1 + reactionLip p.α M) * dist U₂ U₁) := by
  let I₂ := wholeLineCauchyValueBUCIntegrand p hM hT U₂ t s
  let I₁ := wholeLineCauchyValueBUCIntegrand p hM hT U₁ t s
  have hdist : dist I₂ I₁ ≤
      (1 + reactionLip p.α M) * dist U₂ U₁ := by
    rw [WholeLineBUC.dist_eq_norm_sub]
    exact wholeLineCauchyValueBUCIntegrand_sub_norm_le
      p hM hT U₂ U₁ hst.le
  rw [capWeightedPicardReactionBUCHistoryIio, if_pos hst]
  calc
    ‖capWeightedPicardReactionBUCHistory
        p hM hT eta R c heta U₂ U₁ t s‖ ≤
        Real.exp (eta * R) *
          ‖wholeLineBUCTranslate (c * t)
            (wholeLineBUCPointwiseSub I₂ I₁)‖ :=
      capWeightSqrtMulBUC_norm_le eta R heta _
    _ ≤ Real.exp (eta * R) *
          ‖wholeLineBUCPointwiseSub I₂ I₁‖ := by
      gcongr
      exact wholeLineBUCTranslate_norm_le_prime _ _
    _ ≤ Real.exp (eta * R) * dist I₂ I₁ := by
      gcongr
      exact wholeLineBUCPointwiseSub_norm_le_dist I₂ I₁
    _ ≤ _ := by
      gcongr

theorem capWeightedPicardChemotaxisBUCHistoryIio_sq_integrable
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (heta : 0 ≤ eta) (heta_one : eta < 1)
    (U₂ U₁ : WholeLineBUCTrajectory T) {r : ℝ → ℝ}
    (hr : ∀ s, s < t → 0 ≤ r s)
    (hclose : ∀ s, s < t → Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2))
    (henergy : ∀ s, s < t → (∫ x : ℝ, capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2) ≤
          (r s) ^ 2) :
    ∀ s, Integrable (fun x : ℝ =>
      (capWeightedPicardChemotaxisBUCHistoryIio
        p hM hT eta R c heta U₂ U₁ t s).1 x ^ 2) volume := by
  intro s
  by_cases hst : s < t
  · rcases exists_canonical_capWeightedMovingHeatGradient_truncatedChemotaxisL2_le_kernel
      p hM heta heta_one (sub_pos.mpr hst) le_rfl (hr s hst)
      (wholeLineBUCTrajectoryExtend hT U₂ s)
      (wholeLineBUCTrajectoryExtend hT U₁ s)
      (hclose s hst) (henergy s hst) with ⟨hgmeas, hg2, _hbound⟩
    refine hg2.congr (Eventually.of_forall fun x => ?_)
    change (capWeightedPicardChemotaxisHistoryRaw
      p hM hT eta R c U₂ U₁ t s x) ^ 2 =
        (capWeightedPicardChemotaxisBUCHistoryIio
          p hM hT eta R c heta U₂ U₁ t s).1 x ^ 2
    rw [capWeightedPicardChemotaxisBUCHistoryIio, if_pos hst,
      capWeightedPicardChemotaxisBUCHistory_apply_of_lt
        p hM hT heta U₂ U₁ hst x]
  · simp [capWeightedPicardChemotaxisBUCHistoryIio, hst]

theorem capWeightedPicardReactionBUCHistoryIio_sq_integrable
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) {r : ℝ → ℝ}
    (hr : ∀ s, s < t → 0 ≤ r s)
    (hclose : ∀ s, s < t → Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2))
    (henergy : ∀ s, s < t → (∫ x : ℝ, capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2) ≤
          (r s) ^ 2) :
    ∀ s, Integrable (fun x : ℝ =>
      (capWeightedPicardReactionBUCHistoryIio
        p hM hT eta R c heta U₂ U₁ t s).1 x ^ 2) volume := by
  intro s
  by_cases hst : s < t
  · rcases exists_canonical_capWeightedMovingHeat_truncatedReactionL2_le_kernel
      p hM heta (sub_pos.mpr hst) le_rfl (hr s hst)
      (wholeLineBUCTrajectoryExtend hT U₂ s)
      (wholeLineBUCTrajectoryExtend hT U₁ s)
      (hclose s hst) (henergy s hst) with ⟨hgmeas, hg2, _hbound⟩
    refine hg2.congr (Eventually.of_forall fun x => ?_)
    change (capWeightedPicardReactionHistoryRaw
      p hM hT eta R c U₂ U₁ t s x) ^ 2 =
        (capWeightedPicardReactionBUCHistoryIio
          p hM hT eta R c heta U₂ U₁ t s).1 x ^ 2
    rw [capWeightedPicardReactionBUCHistoryIio, if_pos hst,
      capWeightedPicardReactionBUCHistory_apply_of_lt
        p hM hT heta U₂ U₁ hst x]
  · simp [capWeightedPicardReactionBUCHistoryIio, hst]

theorem capWeightedPicardChemotaxisL2History_norm_le
    (p : CMParams) {M T eta R c t s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (htT : t ≤ T)
    (heta : 0 ≤ eta) (heta_one : eta < 1)
    (U₂ U₁ : WholeLineBUCTrajectory T) {r : ℝ → ℝ}
    (hr : ∀ q, q < t → 0 ≤ r q)
    (hclose : ∀ q, q < t → Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ q).1 (x + c * q) -
        (wholeLineBUCTrajectoryExtend hT U₁ q).1 (x + c * q)| ^ 2))
    (henergy : ∀ q, q < t → (∫ x : ℝ, capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ q).1 (x + c * q) -
        (wholeLineBUCTrajectoryExtend hT U₁ q).1 (x + c * q)| ^ 2) ≤
          (r q) ^ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) t) (hst : s < t) :
    let F := capWeightedPicardChemotaxisBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t
    let hF2 := capWeightedPicardChemotaxisBUCHistoryIio_sq_integrable
      p hM hT heta heta_one U₂ U₁ hr hclose henergy
    ‖wholeLineRealL2Section
      (fun q x => (F q).1 x)
      (fun q => (F q).1.continuous.aestronglyMeasurable)
      hF2 s‖ ≤
        ((2 * capMildGrowthBound eta c T * eta *
              Real.sqrt (capWeightedChemotaxisOperatorSquareConstant p M eta)) +
          capMildKernelInvSqrtConstant p M eta c T *
            (t - s) ^ (-(1 / 2 : ℝ))) * r s := by
  dsimp only
  let F := capWeightedPicardChemotaxisBUCHistoryIio
    p hM hT eta R c heta U₂ U₁ t
  let hF2 := capWeightedPicardChemotaxisBUCHistoryIio_sq_integrable
    p hM hT heta heta_one U₂ U₁ hr hclose henergy
  let g : ℝ → ℝ := capWeightedPicardChemotaxisHistoryRaw
    p hM hT eta R c U₂ U₁ t s
  rcases exists_canonical_capWeightedMovingHeatGradient_truncatedChemotaxisL2_le_kernel
      (T := T) p hM heta heta_one (sub_pos.mpr hst)
      (by linarith [hs.1, htT]) (hr s hst)
      (wholeLineBUCTrajectoryExtend hT U₂ s)
      (wholeLineBUCTrajectoryExtend hT U₁ s)
      (hclose s hst) (henergy s hst) with ⟨hgmeas, hg2, hbound⟩
  let Z := wholeLineRealL2Section
    (fun q x => (F q).1 x)
    (fun q => (F q).1.continuous.aestronglyMeasurable)
    hF2
  have hfun : (fun x => (F s).1 x) = g := by
    funext x
    simp only [F, g, capWeightedPicardChemotaxisBUCHistoryIio,
      if_pos hst]
    exact capWeightedPicardChemotaxisBUCHistory_apply_of_lt
      p hM hT heta U₂ U₁ hst x
  have hZeq : Z s = wholeLineRealL2OfSqIntegrable g hgmeas hg2 := by
    apply Lp.ext
    filter_upwards [wholeLineRealL2Section_coe_ae
      (fun q x => (F q).1 x)
      (fun q => (F q).1.continuous.aestronglyMeasurable) hF2 s,
      wholeLineRealL2OfSqIntegrable_coe_ae g hgmeas hg2]
      with x hx hgx
    rw [hx, hgx]
    exact congrFun hfun x
  change ‖Z s‖ ≤ _
  rw [hZeq]
  exact hbound

theorem capWeightedPicardReactionL2History_norm_le
    (p : CMParams) {M T eta R c t s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (htT : t ≤ T)
    (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) {r : ℝ → ℝ}
    (hr : ∀ q, q < t → 0 ≤ r q)
    (hclose : ∀ q, q < t → Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ q).1 (x + c * q) -
        (wholeLineBUCTrajectoryExtend hT U₁ q).1 (x + c * q)| ^ 2))
    (henergy : ∀ q, q < t → (∫ x : ℝ, capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ q).1 (x + c * q) -
        (wholeLineBUCTrajectoryExtend hT U₁ q).1 (x + c * q)| ^ 2) ≤
          (r q) ^ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) t) (hst : s < t) :
    let F := capWeightedPicardReactionBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t
    let hF2 := capWeightedPicardReactionBUCHistoryIio_sq_integrable
      p hM hT heta U₂ U₁ hr hclose henergy
    ‖wholeLineRealL2Section
      (fun q x => (F q).1 x)
      (fun q => (F q).1.continuous.aestronglyMeasurable)
      hF2 s‖ ≤
        (2 * capMildGrowthBound eta c T *
          (1 + reactionLip p.α M)) * r s := by
  dsimp only
  let F := capWeightedPicardReactionBUCHistoryIio
    p hM hT eta R c heta U₂ U₁ t
  let hF2 := capWeightedPicardReactionBUCHistoryIio_sq_integrable
    p hM hT heta U₂ U₁ hr hclose henergy
  let g : ℝ → ℝ := capWeightedPicardReactionHistoryRaw
    p hM hT eta R c U₂ U₁ t s
  rcases exists_canonical_capWeightedMovingHeat_truncatedReactionL2_le_kernel
      (T := T) p hM heta (sub_pos.mpr hst)
      (by linarith [hs.1, htT]) (hr s hst)
      (wholeLineBUCTrajectoryExtend hT U₂ s)
      (wholeLineBUCTrajectoryExtend hT U₁ s)
      (hclose s hst) (henergy s hst) with ⟨hgmeas, hg2, hbound⟩
  let Z := wholeLineRealL2Section
    (fun q x => (F q).1 x)
    (fun q => (F q).1.continuous.aestronglyMeasurable)
    hF2
  have hfun : (fun x => (F s).1 x) = g := by
    funext x
    simp only [F, g, capWeightedPicardReactionBUCHistoryIio,
      if_pos hst]
    exact capWeightedPicardReactionBUCHistory_apply_of_lt
      p hM hT heta U₂ U₁ hst x
  have hZeq : Z s = wholeLineRealL2OfSqIntegrable g hgmeas hg2 := by
    apply Lp.ext
    filter_upwards [wholeLineRealL2Section_coe_ae
      (fun q x => (F q).1 x)
      (fun q => (F q).1.continuous.aestronglyMeasurable) hF2 s,
      wholeLineRealL2OfSqIntegrable_coe_ae g hgmeas hg2]
      with x hx hgx
    rw [hx, hgx]
    exact congrFun hfun x
  change ‖Z s‖ ≤ _
  rw [hZeq]
  exact hbound

/-- The terminal-zero cap-weighted chemotaxis history is Bochner integrable
in `BUC(ℝ)` on every positive time window.  The only singularity is the
integrable heat-gradient factor `(t-s)⁻¹ᐟ²`. -/
theorem capWeightedPicardChemotaxisBUCHistoryIio_norm_integrable
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ht : 0 ≤ t) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) :
    Integrable (fun s => ‖capWeightedPicardChemotaxisBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t s‖)
      (volume.restrict (Set.Ioc (0 : ℝ) t)) := by
  let C : ℝ := Real.exp (eta * R) * |p.χ| *
    ((2 / Real.sqrt (4 * Real.pi)) *
      (wholeLineCauchyFluxLip p M * dist U₂ U₁))
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      (mul_nonneg
        (div_nonneg (by norm_num)
          (Real.sqrt_pos.2 (by positivity)).le)
        (mul_nonneg (wholeLineCauchyFluxLip_nonneg p hM) dist_nonneg))
  have hdomII : IntervalIntegrable
      (fun s : ℝ => C * (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t :=
    (Chemotaxis.IntervalGradDuhamelBound.intervalIntegrable_sub_rpow_neg_half t).const_mul C
  have hdom : Integrable
      (fun s : ℝ => C * (t - s) ^ (-(1 / 2 : ℝ)))
      (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hdomII
  refine Integrable.mono' hdom
    ((capWeightedPicardChemotaxisBUCHistoryIio_aestronglyMeasurable
      p hM hT heta U₂ U₁).norm.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  by_cases hst : s < t
  · simpa only [C, mul_assoc] using
      capWeightedPicardChemotaxisBUCHistoryIio_norm_le
        p hM hT heta U₂ U₁ hst
  · have hse : s = t := le_antisymm hs.2 (le_of_not_gt hst)
    subst s
    simp [capWeightedPicardChemotaxisBUCHistoryIio]

/-- The terminal-zero cap-weighted reaction history is Bochner integrable
in `BUC(ℝ)` on every positive time window. -/
theorem capWeightedPicardReactionBUCHistoryIio_norm_integrable
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ht : 0 ≤ t) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) :
    Integrable (fun s => ‖capWeightedPicardReactionBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t s‖)
      (volume.restrict (Set.Ioc (0 : ℝ) t)) := by
  let C : ℝ := Real.exp (eta * R) *
    ((1 + reactionLip p.α M) * dist U₂ U₁)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg
        (add_nonneg zero_le_one (reactionLip_nonneg p.hα hM)) dist_nonneg)
  have hdomII : IntervalIntegrable (fun _s : ℝ => C) volume 0 t :=
    intervalIntegrable_const
  have hdom : Integrable (fun _s : ℝ => C)
      (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hdomII
  refine Integrable.mono' hdom
    ((capWeightedPicardReactionBUCHistoryIio_aestronglyMeasurable
      p hM hT heta U₂ U₁).norm.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  by_cases hst : s < t
  · simpa only [C] using
      capWeightedPicardReactionBUCHistoryIio_norm_le
        p hM hT heta U₂ U₁ hst
  · have hse : s = t := le_antisymm hs.2 (le_of_not_gt hst)
    subst s
    simp [capWeightedPicardReactionBUCHistoryIio, C, hC]

/-- A Banach-valued history which is strongly measurable strictly before its
terminal time and dominated by the heat-gradient singularity is Bochner
interval integrable.  The endpoint value is irrelevant. -/
theorem intervalIntegrable_of_aestronglyMeasurableOn_Iio_of_norm_le_sub_rpow_neg_half
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t A : ℝ} {Z : ℝ → E}
    (ht : 0 ≤ t) (hA : 0 ≤ A)
    (hZmeas : AEStronglyMeasurable Z
      (volume.restrict (Set.Iio t)))
    (hZnorm : ∀ s ∈ Set.Ico (0 : ℝ) t,
      ‖Z s‖ ≤ A * (t - s) ^ (-(1 / 2 : ℝ))) :
    IntervalIntegrable Z volume 0 t := by
  have hdomII : IntervalIntegrable
      (fun s : ℝ => A * (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t :=
    (Chemotaxis.IntervalGradDuhamelBound.intervalIntegrable_sub_rpow_neg_half
      t).const_mul A
  have hdom : IntegrableOn
      (fun s : ℝ => A * (t - s) ^ (-(1 / 2 : ℝ)))
      (Set.Ico (0 : ℝ) t) volume :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le ht).1 hdomII
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le ht]
  refine ⟨hZmeas.mono_set Set.Ico_subset_Iio_self, ?_⟩
  exact hdom.2.mono_enorm (by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    have hnorm := hZnorm s hs
    have hg : 0 ≤ A * (t - s) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg hA (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
    rw [← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs, abs_of_nonneg hg] using hnorm)

/-- Constant-majorant companion to the preceding terminal-time lemma. -/
theorem intervalIntegrable_of_aestronglyMeasurableOn_Iio_of_norm_le_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t A : ℝ} {Z : ℝ → E}
    (ht : 0 ≤ t) (hA : 0 ≤ A)
    (hZmeas : AEStronglyMeasurable Z
      (volume.restrict (Set.Iio t)))
    (hZnorm : ∀ s ∈ Set.Ico (0 : ℝ) t, ‖Z s‖ ≤ A) :
    IntervalIntegrable Z volume 0 t := by
  have hdomII : IntervalIntegrable (fun _s : ℝ => A) volume 0 t :=
    intervalIntegrable_const
  have hdom : IntegrableOn (fun _s : ℝ => A)
      (Set.Ico (0 : ℝ) t) volume :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le ht).1 hdomII
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le ht]
  refine ⟨hZmeas.mono_set Set.Ico_subset_Iio_self, ?_⟩
  exact hdom.2.mono_enorm (by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    have hnorm := hZnorm s hs
    rw [← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs, abs_of_nonneg hA] using hnorm)

/-- The canonical cap-weighted chemotaxis history is Bochner interval
integrable whenever the input trajectory difference stays in one fixed
cap-energy ball. -/
theorem capWeightedPicardChemotaxisL2History_intervalIntegrable_of_uniform_cap
    (p : CMParams) {M T eta R c t B : ℝ} {r : ℝ → ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ht : 0 ≤ t) (htT : t ≤ T)
    (heta : 0 ≤ eta) (heta_one : eta < 1) (hB : 0 ≤ B)
    (U₂ U₁ : WholeLineBUCTrajectory T)
    (hr : ∀ s, s < t → 0 ≤ r s)
    (hclose : ∀ s, s < t → Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2))
    (henergy : ∀ s, s < t → (∫ x : ℝ, capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2) ≤
          (r s) ^ 2)
    (hrB : ∀ s ∈ Set.Icc (0 : ℝ) t, s < t → r s ≤ B) :
    let F := capWeightedPicardChemotaxisBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t
    let hF2 := capWeightedPicardChemotaxisBUCHistoryIio_sq_integrable
      p hM hT heta heta_one U₂ U₁ hr hclose henergy
    IntervalIntegrable
      (wholeLineRealL2Section
        (fun s x => (F s).1 x)
        (fun s => (F s).1.continuous.aestronglyMeasurable)
        hF2) volume 0 t := by
  dsimp only
  let F := capWeightedPicardChemotaxisBUCHistoryIio
    p hM hT eta R c heta U₂ U₁ t
  let hF2 := capWeightedPicardChemotaxisBUCHistoryIio_sq_integrable
    p hM hT heta heta_one U₂ U₁ hr hclose henergy
  let Z := wholeLineRealL2Section
    (fun s x => (F s).1 x)
    (fun s => (F s).1.continuous.aestronglyMeasurable)
    hF2
  let C0 : ℝ := 2 * capMildGrowthBound eta c T * eta *
    Real.sqrt (capWeightedChemotaxisOperatorSquareConstant p M eta)
  let C1 : ℝ := capMildKernelInvSqrtConstant p M eta c T
  let q : ℝ → ℝ := fun s =>
    (C0 + C1 * (t - s) ^ (-(1 / 2 : ℝ))) * B
  have hC0 : 0 ≤ C0 := by
    dsimp [C0, capMildGrowthBound]
    unfold capWeightedChemotaxisOperatorSquareConstant
      capWeightedFluxSquareConstant
    positivity
  have hC1 : 0 ≤ C1 :=
    capMildKernelInvSqrtConstant_nonneg p hM heta hT c
  have hq_int : IntervalIntegrable q volume 0 t := by
    dsimp only [q]
    exact (intervalIntegrable_const_add_mul_invSqrt_sub
      (t := t) (C0 := C0) (C1 := C1)).mul_const B
  have hq_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ q s := by
    intro s hs
    exact mul_nonneg
      (add_nonneg hC0
        (mul_nonneg hC1 (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))) hB
  have htot : IntervalIntegrable
      (fun s => if s < t then Z s else 0) volume 0 t := by
    apply wholeLineRealL2Section_Iio_totalized_intervalIntegrable_of_majorant
      ht
      (capWeightedPicardChemotaxisBUCHistoryIio_continuousOn_Iio
        p hM hT heta U₂ U₁)
      hF2 hq_int hq_nonneg
    intro s hs hst
    have hnorm := capWeightedPicardChemotaxisL2History_norm_le
      p hM hT htT heta heta_one U₂ U₁ hr hclose henergy hs hst
    have hcoef : 0 ≤ C0 + C1 * (t - s) ^ (-(1 / 2 : ℝ)) :=
      add_nonneg hC0
        (mul_nonneg hC1 (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))
    simpa only [Z, F, hF2, q, C0, C1] using
      hnorm.trans (mul_le_mul_of_nonneg_left (hrB s hs hst) hcoef)
  change IntervalIntegrable Z volume 0 t
  refine IntervalIntegrable.congr ?_ htot
  intro s hs
  rw [Set.uIoc_of_le ht] at hs
  by_cases hst : s < t
  · simp [hst]
  · have hFs : F s = 0 := by
      simp [F, capWeightedPicardChemotaxisBUCHistoryIio, hst]
    have hZs : Z s = 0 := by
      apply Lp.ext
      filter_upwards [wholeLineRealL2Section_coe_ae
        (fun q x => (F q).1 x)
        (fun q => (F q).1.continuous.aestronglyMeasurable) hF2 s]
        with x hx
      rw [hx]
      simp [hFs]
    simp [hst, hZs]

/-- The canonical cap-weighted reaction history is Bochner interval
integrable under the same fixed cap-energy bound. -/
theorem capWeightedPicardReactionL2History_intervalIntegrable_of_uniform_cap
    (p : CMParams) {M T eta R c t B : ℝ} {r : ℝ → ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ht : 0 ≤ t) (htT : t ≤ T)
    (heta : 0 ≤ eta) (hB : 0 ≤ B)
    (U₂ U₁ : WholeLineBUCTrajectory T)
    (hr : ∀ s, s < t → 0 ≤ r s)
    (hclose : ∀ s, s < t → Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2))
    (henergy : ∀ s, s < t → (∫ x : ℝ, capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2) ≤
          (r s) ^ 2)
    (hrB : ∀ s ∈ Set.Icc (0 : ℝ) t, s < t → r s ≤ B) :
    let F := capWeightedPicardReactionBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t
    let hF2 := capWeightedPicardReactionBUCHistoryIio_sq_integrable
      p hM hT heta U₂ U₁ hr hclose henergy
    IntervalIntegrable
      (wholeLineRealL2Section
        (fun s x => (F s).1 x)
        (fun s => (F s).1.continuous.aestronglyMeasurable)
        hF2) volume 0 t := by
  dsimp only
  let F := capWeightedPicardReactionBUCHistoryIio
    p hM hT eta R c heta U₂ U₁ t
  let hF2 := capWeightedPicardReactionBUCHistoryIio_sq_integrable
    p hM hT heta U₂ U₁ hr hclose henergy
  let Z := wholeLineRealL2Section
    (fun s x => (F s).1 x)
    (fun s => (F s).1.continuous.aestronglyMeasurable)
    hF2
  let C : ℝ := 2 * capMildGrowthBound eta c T *
    (1 + reactionLip p.α M)
  let q : ℝ → ℝ := fun _s => C * B
  have hC : 0 ≤ C := by
    dsimp [C, capMildGrowthBound]
    exact mul_nonneg
      (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (add_nonneg zero_le_one (reactionLip_nonneg p.hα hM))
  have hq_int : IntervalIntegrable q volume 0 t :=
    intervalIntegrable_const
  have hq_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ q s := by
    intro _s _hs
    exact mul_nonneg hC hB
  have htot : IntervalIntegrable
      (fun s => if s < t then Z s else 0) volume 0 t := by
    apply wholeLineRealL2Section_Iio_totalized_intervalIntegrable_of_majorant
      ht
      (capWeightedPicardReactionBUCHistoryIio_continuousOn_Iio
        p hM hT heta U₂ U₁)
      hF2 hq_int hq_nonneg
    intro s hs hst
    have hnorm := capWeightedPicardReactionL2History_norm_le
      p hM hT htT heta U₂ U₁ hr hclose henergy hs hst
    simpa only [Z, F, hF2, q, C] using
      hnorm.trans (mul_le_mul_of_nonneg_left (hrB s hs hst) hC)
  change IntervalIntegrable Z volume 0 t
  refine IntervalIntegrable.congr ?_ htot
  intro s hs
  rw [Set.uIoc_of_le ht] at hs
  by_cases hst : s < t
  · simp [hst]
  · have hFs : F s = 0 := by
      simp [F, capWeightedPicardReactionBUCHistoryIio, hst]
    have hZs : Z s = 0 := by
      apply Lp.ext
      filter_upwards [wholeLineRealL2Section_coe_ae
        (fun q x => (F q).1 x)
        (fun q => (F q).1.continuous.aestronglyMeasurable) hF2 s]
        with x hx
      rw [hx]
      simp [hFs]
    simp [hst, hZs]

/-- The Bochner integral of the canonical chemotaxis history realizes the
actual cap-weighted moving-frame difference of the two BUC Duhamel legs. -/
theorem capWeightedPicardChemotaxisL2History_integral_rep_of_uniform_cap
    (p : CMParams) {M T eta R c t B : ℝ} {r : ℝ → ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ht : 0 ≤ t) (htT : t ≤ T)
    (heta : 0 ≤ eta) (heta_one : eta < 1) (hB : 0 ≤ B)
    (U₂ U₁ : WholeLineBUCTrajectory T)
    (hr : ∀ s, s < t → 0 ≤ r s)
    (hclose : ∀ s, s < t → Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2))
    (henergy : ∀ s, s < t → (∫ x : ℝ, capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2) ≤
          (r s) ^ 2)
    (hrB : ∀ s ∈ Set.Icc (0 : ℝ) t, s < t → r s ≤ B) :
    let F := capWeightedPicardChemotaxisBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t
    let hF2 := capWeightedPicardChemotaxisBUCHistoryIio_sq_integrable
      p hM hT heta heta_one U₂ U₁ hr hclose henergy
    let Z := wholeLineRealL2Section
      (fun s x => (F s).1 x)
      (fun s => (F s).1.continuous.aestronglyMeasurable)
      hF2
    ((((∫ s in (0 : ℝ)..t, Z s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x =>
        capWeightSqrt eta R x * (-p.χ) *
          ((wholeLineCauchyGradientDuhamelBUC p hM hT U₂ t).1
              (x + c * t) -
            (wholeLineCauchyGradientDuhamelBUC p hM hT U₁ t).1
              (x + c * t))) := by
  dsimp only
  let F := capWeightedPicardChemotaxisBUCHistoryIio
    p hM hT eta R c heta U₂ U₁ t
  let hF2 := capWeightedPicardChemotaxisBUCHistoryIio_sq_integrable
    p hM hT heta heta_one U₂ U₁ hr hclose henergy
  let Z := wholeLineRealL2Section
    (fun s x => (F s).1 x)
    (fun s => (F s).1.continuous.aestronglyMeasurable)
    hF2
  have hZint : IntervalIntegrable Z volume 0 t := by
    simpa only [Z, F, hF2] using
      capWeightedPicardChemotaxisL2History_intervalIntegrable_of_uniform_cap
        p hM hT ht htT heta heta_one hB U₂ U₁
          hr hclose henergy hrB
  have hFub : ((((∫ s in (0 : ℝ)..t, Z s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x => ∫ s in (0 : ℝ)..t, (F s).1 x) := by
    apply wholeLineRealL2_intervalIntegral_coe_ae_of_buc_history ht
    · exact (capWeightedPicardChemotaxisBUCHistoryIio_aestronglyMeasurable
        p hM hT heta U₂ U₁).restrict
    · exact capWeightedPicardChemotaxisBUCHistoryIio_norm_integrable
        p hM hT ht heta U₂ U₁
    · exact hZint
  refine hFub.trans (Eventually.of_forall fun x => ?_)
  let I₂ := wholeLineCauchyGradientBUCIntegrand p hM hT U₂ t
  let I₁ := wholeLineCauchyGradientBUCIntegrand p hM hT U₁ t
  let A : ℝ := (2 / Real.sqrt (4 * Real.pi)) *
    (M ^ p.m * M ^ p.γ)
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hI₂ : IntervalIntegrable
      (fun s => (I₂ s).1 (x + c * t)) volume 0 t := by
    apply intervalIntegrable_of_aestronglyMeasurableOn_Iio_of_norm_le_sub_rpow_neg_half
      ht hA
    · exact ((wholeLineBUCEvalCLM (x + c * t)).continuous.comp_continuousOn
        (wholeLineCauchyGradientBUCIntegrand_continuousOn_Iio
          p hM hT U₂)).aestronglyMeasurable measurableSet_Iio
    · intro s hs
      calc
        ‖(I₂ s).1 (x + c * t)‖ ≤ ‖I₂ s‖ := by
          simpa only [Real.norm_eq_abs] using
            WholeLineBUC.abs_apply_le_norm (I₂ s) (x + c * t)
        _ ≤ A * (t - s) ^ (-(1 / 2 : ℝ)) := by
          simpa only [I₂, A] using
            wholeLineCauchyGradientBUCIntegrand_norm_le
              p hM hT U₂ hs.2
  have hI₁ : IntervalIntegrable
      (fun s => (I₁ s).1 (x + c * t)) volume 0 t := by
    apply intervalIntegrable_of_aestronglyMeasurableOn_Iio_of_norm_le_sub_rpow_neg_half
      ht hA
    · exact ((wholeLineBUCEvalCLM (x + c * t)).continuous.comp_continuousOn
        (wholeLineCauchyGradientBUCIntegrand_continuousOn_Iio
          p hM hT U₁)).aestronglyMeasurable measurableSet_Iio
    · intro s hs
      calc
        ‖(I₁ s).1 (x + c * t)‖ ≤ ‖I₁ s‖ := by
          simpa only [Real.norm_eq_abs] using
            WholeLineBUC.abs_apply_le_norm (I₁ s) (x + c * t)
        _ ≤ A * (t - s) ^ (-(1 / 2 : ℝ)) := by
          simpa only [I₁, A] using
            wholeLineCauchyGradientBUCIntegrand_norm_le
              p hM hT U₁ hs.2
  calc
    (∫ s in (0 : ℝ)..t, (F s).1 x) =
        ∫ s in (0 : ℝ)..t,
          (capWeightSqrt eta R x * (-p.χ)) *
            ((I₂ s).1 (x + c * t) - (I₁ s).1 (x + c * t)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [Measure.ae_ne volume t] with s hne hs
      rw [Set.uIoc_of_le ht] at hs
      have hst : s < t := lt_of_le_of_ne hs.2 hne
      simp only [F, capWeightedPicardChemotaxisBUCHistoryIio, if_pos hst]
      rw [capWeightedPicardChemotaxisBUCHistory_apply_of_lt
          p hM hT heta U₂ U₁ hst x,
        capWeightedPicardChemotaxisHistoryRaw_eq_gradientBUCIntegrand
          p hM hT U₂ U₁ hst x]
    _ = (capWeightSqrt eta R x * (-p.χ)) *
        (∫ s in (0 : ℝ)..t,
          ((I₂ s).1 (x + c * t) - (I₁ s).1 (x + c * t))) := by
      rw [intervalIntegral.integral_const_mul]
    _ = capWeightSqrt eta R x * (-p.χ) *
        ((wholeLineCauchyGradientDuhamelBUC p hM hT U₂ t).1
            (x + c * t) -
          (wholeLineCauchyGradientDuhamelBUC p hM hT U₁ t).1
            (x + c * t)) := by
      rw [intervalIntegral.integral_sub hI₂ hI₁,
        wholeLineCauchyGradientDuhamelBUC_apply p hM hT U₂ ht,
        wholeLineCauchyGradientDuhamelBUC_apply p hM hT U₁ ht]

/-- The canonical reaction history has the parallel exact Duhamel
representative. -/
theorem capWeightedPicardReactionL2History_integral_rep_of_uniform_cap
    (p : CMParams) {M T eta R c t B : ℝ} {r : ℝ → ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ht : 0 ≤ t) (htT : t ≤ T)
    (heta : 0 ≤ eta) (hB : 0 ≤ B)
    (U₂ U₁ : WholeLineBUCTrajectory T)
    (hr : ∀ s, s < t → 0 ≤ r s)
    (hclose : ∀ s, s < t → Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2))
    (henergy : ∀ s, s < t → (∫ x : ℝ, capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2) ≤
          (r s) ^ 2)
    (hrB : ∀ s ∈ Set.Icc (0 : ℝ) t, s < t → r s ≤ B) :
    let F := capWeightedPicardReactionBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t
    let hF2 := capWeightedPicardReactionBUCHistoryIio_sq_integrable
      p hM hT heta U₂ U₁ hr hclose henergy
    let Z := wholeLineRealL2Section
      (fun s x => (F s).1 x)
      (fun s => (F s).1.continuous.aestronglyMeasurable)
      hF2
    ((((∫ s in (0 : ℝ)..t, Z s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x =>
        capWeightSqrt eta R x *
          ((wholeLineCauchyValueDuhamelBUC p hM hT U₂ t).1
              (x + c * t) -
            (wholeLineCauchyValueDuhamelBUC p hM hT U₁ t).1
              (x + c * t))) := by
  dsimp only
  let F := capWeightedPicardReactionBUCHistoryIio
    p hM hT eta R c heta U₂ U₁ t
  let hF2 := capWeightedPicardReactionBUCHistoryIio_sq_integrable
    p hM hT heta U₂ U₁ hr hclose henergy
  let Z := wholeLineRealL2Section
    (fun s x => (F s).1 x)
    (fun s => (F s).1.continuous.aestronglyMeasurable)
    hF2
  have hZint : IntervalIntegrable Z volume 0 t := by
    simpa only [Z, F, hF2] using
      capWeightedPicardReactionL2History_intervalIntegrable_of_uniform_cap
        p hM hT ht htT heta hB U₂ U₁ hr hclose henergy hrB
  have hFub : ((((∫ s in (0 : ℝ)..t, Z s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x => ∫ s in (0 : ℝ)..t, (F s).1 x) := by
    apply wholeLineRealL2_intervalIntegral_coe_ae_of_buc_history ht
    · exact (capWeightedPicardReactionBUCHistoryIio_aestronglyMeasurable
        p hM hT heta U₂ U₁).restrict
    · exact capWeightedPicardReactionBUCHistoryIio_norm_integrable
        p hM hT ht heta U₂ U₁
    · exact hZint
  refine hFub.trans (Eventually.of_forall fun x => ?_)
  let I₂ := wholeLineCauchyValueBUCIntegrand p hM hT U₂ t
  let I₁ := wholeLineCauchyValueBUCIntegrand p hM hT U₁ t
  let A : ℝ := M + M * (1 + M ^ p.α)
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hI₂ : IntervalIntegrable
      (fun s => (I₂ s).1 (x + c * t)) volume 0 t := by
    apply intervalIntegrable_of_aestronglyMeasurableOn_Iio_of_norm_le_const
      ht hA
    · exact ((wholeLineBUCEvalCLM (x + c * t)).continuous.comp_continuousOn
        (wholeLineCauchyValueBUCIntegrand_continuousOn_Iio
          p hM hT U₂)).aestronglyMeasurable measurableSet_Iio
    · intro s hs
      calc
        ‖(I₂ s).1 (x + c * t)‖ ≤ ‖I₂ s‖ := by
          simpa only [Real.norm_eq_abs] using
            WholeLineBUC.abs_apply_le_norm (I₂ s) (x + c * t)
        _ ≤ A := by
          simpa only [I₂, A] using
            wholeLineCauchyValueBUCIntegrand_norm_le
              p hM hT U₂ hs.2.le
  have hI₁ : IntervalIntegrable
      (fun s => (I₁ s).1 (x + c * t)) volume 0 t := by
    apply intervalIntegrable_of_aestronglyMeasurableOn_Iio_of_norm_le_const
      ht hA
    · exact ((wholeLineBUCEvalCLM (x + c * t)).continuous.comp_continuousOn
        (wholeLineCauchyValueBUCIntegrand_continuousOn_Iio
          p hM hT U₁)).aestronglyMeasurable measurableSet_Iio
    · intro s hs
      calc
        ‖(I₁ s).1 (x + c * t)‖ ≤ ‖I₁ s‖ := by
          simpa only [Real.norm_eq_abs] using
            WholeLineBUC.abs_apply_le_norm (I₁ s) (x + c * t)
        _ ≤ A := by
          simpa only [I₁, A] using
            wholeLineCauchyValueBUCIntegrand_norm_le
              p hM hT U₁ hs.2.le
  calc
    (∫ s in (0 : ℝ)..t, (F s).1 x) =
        ∫ s in (0 : ℝ)..t,
          capWeightSqrt eta R x *
            ((I₂ s).1 (x + c * t) - (I₁ s).1 (x + c * t)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [Measure.ae_ne volume t] with s hne hs
      rw [Set.uIoc_of_le ht] at hs
      have hst : s < t := lt_of_le_of_ne hs.2 hne
      simp only [F, capWeightedPicardReactionBUCHistoryIio, if_pos hst]
      rw [capWeightedPicardReactionBUCHistory_apply_of_lt
          p hM hT heta U₂ U₁ hst x,
        capWeightedPicardReactionHistoryRaw_eq_valueBUCIntegrand
          p hM hT U₂ U₁ hst x]
    _ = capWeightSqrt eta R x *
        (∫ s in (0 : ℝ)..t,
          ((I₂ s).1 (x + c * t) - (I₁ s).1 (x + c * t))) := by
      rw [intervalIntegral.integral_const_mul]
    _ = capWeightSqrt eta R x *
        ((wholeLineCauchyValueDuhamelBUC p hM hT U₂ t).1
            (x + c * t) -
          (wholeLineCauchyValueDuhamelBUC p hM hT U₁ t).1
            (x + c * t)) := by
      rw [intervalIntegral.integral_sub hI₂ hI₁,
        wholeLineCauchyValueDuhamelBUC_apply p hM hT U₂ ht,
        wholeLineCauchyValueDuhamelBUC_apply p hM hT U₁ ht]





/-- An `L²` representative of a cap-weighted difference recovers both
the raw weighted-square integrability and its scalar energy bound. -/
theorem capEnergy_of_wholeLineRealL2_rep
    {eta R B : ℝ} {d : ℝ → ℝ} (hB : 0 ≤ B)
    (Z : WholeLineRealL2)
    (hrep : ((Z : ℝ → ℝ) =ᵐ[volume]
      fun x => capWeightSqrt eta R x * d x))
    (hZnorm : ‖Z‖ ≤ B) :
    Integrable (fun x : ℝ => capWeight eta R x * |d x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x * |d x| ^ 2) ≤ B ^ 2 := by
  have hZsq : Integrable (fun x : ℝ => Z x ^ 2) volume :=
    (memLp_two_iff_integrable_sq (Lp.memLp Z).1).1 (Lp.memLp Z)
  have hcap : Integrable (fun x : ℝ =>
      (capWeightSqrt eta R x * d x) ^ 2) volume := by
    refine hZsq.congr ?_
    filter_upwards [hrep] with x hx
    rw [hx]
  have hweighted : Integrable (fun x : ℝ =>
      capWeight eta R x * |d x| ^ 2) volume := by
    refine hcap.congr (ae_of_all _ ?_)
    intro x
    exact capWeightSqrt_mul_sq_eq eta R x (d x)
  refine ⟨hweighted, ?_⟩
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq Z Z hrep hrep
  rw [real_inner_self_eq_norm_sq] at hinner
  have heq : (∫ x : ℝ, capWeight eta R x * |d x| ^ 2) = ‖Z‖ ^ 2 := by
    rw [← hinner]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      simpa only [pow_two] using
        (capWeightSqrt_mul_sq_eq eta R x (d x)).symm)
  rw [heq]
  exact (sq_le_sq₀ (norm_nonneg Z) hB).2 hZnorm


theorem wholeLineCauchyBUCMildMap_zero_eq_data (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (U : WholeLineBUCTrajectory T) :
    wholeLineCauchyBUCMildMap p hM hT u₀ U ⟨0, le_rfl, hT⟩ = u₀ := by
  ext x
  simp [wholeLineCauchyBUCMildMap,
    wholeLineCauchyGradientDuhamelBUC,
    wholeLineCauchyValueDuhamelBUC,
    wholeLineCauchyHeatBUCTotal]

theorem wholeLineCauchyBUCMildPicardFrom_zero_eq_data_of_ne_zero (p : CMParams) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (W : WholeLineBUCTrajectory T) :
    ∀ n : ℕ, n ≠ 0 →
      wholeLineCauchyBUCMildPicardFrom p hM hT u₀ W n
          ⟨0, le_rfl, hT⟩ = u₀ := by
  intro n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one,
    wholeLineCauchyBUCMildPicardFrom_succ]
  exact wholeLineCauchyBUCMildMap_zero_eq_data p hM hT u₀ _

theorem wholeLineCauchyBUCMildFixedReference_zero_eq_data (p : CMParams) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (W : WholeLineBUCTrajectory T)
    (hfixed : IsFixedPt (wholeLineCauchyBUCMildMap p hM hT u₀) W) :
    W ⟨0, le_rfl, hT⟩ = u₀ := by
  have h := congrArg
    (fun V : WholeLineBUCTrajectory T => V ⟨0, le_rfl, hT⟩) hfixed
  simpa only [wholeLineCauchyBUCMildMap_zero_eq_data p hM hT u₀ W] using h.symm




end Chemotaxis.Paper1
