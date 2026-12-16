import Chemotaxis.Paper1.WholeLineWeightedRegularityHeatGradientDuhamelHolder
import Chemotaxis.Paper1.WholeLineWeightedRegularityRestart

open Chemotaxis.PDE

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval

noncomputable section

namespace Chemotaxis.Paper1

/-!
# The spatial gradient of the full weighted mild candidate

The first spatial derivative of a full weighted heat restart consists of the
heat-gradient orbit of the restart datum and the heat-gradient Duhamel
history of the exact-weight forcing.  This construction uses the forcing
itself, not a spatial derivative of the forcing.
-/

/-- First spatial heat derivative of the full-generator mild candidate based
at `a`.  The totalized heat-gradient is zero at its zero-lag endpoint, which
is harmless in the Bochner time integral. -/
def weightedMovingHeatFullGradientCandidate
    (eta c a : ℝ) (Z₀ : WholeLineRealL2)
    (F : ℝ → WholeLineRealL2) (t : ℝ) : WholeLineRealL2 :=
  weightedMovingHeatL2Gradient eta c (t - a) Z₀ +
    ∫ q in a..t,
      weightedMovingHeatL2Gradient eta c (t - q) (F q)

/-- The scalar weighted heat-gradient depends only on the almost-everywhere
class of its `L²` datum. -/
theorem weightedMovingHeatGradientEta_congr_ae
    {eta c t : ℝ} {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume] g) (x : ℝ) :
    weightedMovingHeatGradientEta eta c t f x =
      weightedMovingHeatGradientEta eta c t g x := by
  unfold weightedMovingHeatGradientEta
  congr 1
  apply integral_congr_ae
  filter_upwards [hfg] with y hy
  rw [hy]

/-- A bounded measurable datum has the scalar weighted heat-gradient as the
classical spatial derivative of its positive-time weighted heat orbit. -/
theorem weightedMovingHeatEta_spatial_hasDerivAt_of_bounded
    {eta c t x C : ℝ} {f : ℝ → ℝ}
    (ht : 0 < t)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf : ∀ y, |f y| ≤ C) :
    HasDerivAt (weightedMovingHeatEta eta c t f)
      (weightedMovingHeatGradientEta eta c t f x) x := by
  have hbase := wholeLineDriftHeatOp_spatial_hasDerivAt_of_bounded
    (d := c - 2 * eta) (x := x) ht hf_meas hf
  have hscaled := hbase.const_mul (weightedMovingHeatGrowth eta c t)
  have hexp : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add]
    simp
  refine (hscaled.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => ?_)).congr_deriv (Eq.symm ?_)
  · unfold weightedMovingHeatEta weightedMovingHeatMarkovKernel
      wholeLineDriftHeatOp wholeLineCauchyMovingHeatOp
      wholeLineCauchyHeatOp modifiedSemigroup heatSemigroup
    congr 1
    rw [← mul_assoc, hexp, one_mul]
  · unfold weightedMovingHeatGradientEta wholeLineDriftHeatGradOp
      wholeLineCauchyHeatGradOp
    congr 1
    have hintegrand : (fun y : ℝ => Real.exp (-t) *
          (deriv (fun z : ℝ => heatKernel t (z - y))
              (x + (c - 2 * eta) * t) * f y)) =
        fun y => Real.exp (-t) *
          (deriv (fun z : ℝ => heatKernel t z)
              (x + (c - 2 * eta) * t - y) * f y) := by
      funext y
      rw [deriv_comp_sub_const]
    rw [hintegrand, integral_const_mul, ← mul_assoc, hexp, one_mul]


/-- Scalar Duhamel history for the weighted moving heat flow. -/
def weightedMovingHeatValueHistory
    (eta c a r : ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ q in a..r, weightedMovingHeatEta eta c (r - q) (f q) x

/-- Scalar spatial-gradient Duhamel history for the weighted moving heat
flow. -/
def weightedMovingHeatGradientHistory
    (eta c a r : ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ q in a..r, weightedMovingHeatGradientEta eta c (r - q) (f q) x




/-- Scalar representative of a heat-gradient Bochner history.  As for the
value semigroup, only local space-time product integrability is needed to
justify Fubini on the unbounded spatial line. -/
theorem weightedMovingHeatL2Gradient_intervalIntegral_coe_ae
    {eta c a r : ℝ} (har : a ≤ r)
    {f : ℝ → ℝ → ℝ} {F : ℝ → WholeLineRealL2}
    (hFrep : ∀ q ∈ Set.Ioc a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q))
    (hDint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Gradient eta c (r - q) (F q))
      volume a r)
    (hlocal : ∀ A : Set ℝ, MeasurableSet A →
      (volume : Measure ℝ) A < ⊤ →
      Integrable
        (fun z : ℝ × ℝ => A.indicator
          (weightedMovingHeatGradientEta eta c (r - z.1) (f z.1)) z.2)
        ((volume.restrict (Set.Ioc a r)).prod volume)) :
    ((((∫ q in a..r,
          weightedMovingHeatL2Gradient eta c (r - q) (F q)) :
        WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun x => ∫ q in a..r,
        weightedMovingHeatGradientEta eta c (r - q) (f q) x) := by
  have hDrep : ∀ᵐ q ∂(volume.restrict (Set.Ioc a r)),
      (((weightedMovingHeatL2Gradient eta c (r - q) (F q) :
          WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedMovingHeatGradientEta eta c (r - q) (f q)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (Measure.ae_ne volume r).filter_mono ae_restrict_le] with q hq hqr
    have hlag : 0 < r - q := sub_pos.mpr (lt_of_le_of_ne hq.2 hqr)
    rw [weightedMovingHeatL2Gradient_of_pos hlag]
    exact (weightedMovingHeatGradientL2CLM_coe_ae hlag (F q)).trans
      (Eventually.of_forall fun x =>
        weightedMovingHeatGradientEta_congr_ae (hFrep q hq) x)
  exact wholeLineRealL2_intervalIntegral_coe_ae_of_local_prod_integrable
    har hDint hDrep hlocal

/-- Uniform exact-weight forcing control and strong measurability produce
the Bochner-integrable heat-gradient history.  The only endpoint
singularity is `(r-q)⁻¹ᐟ²`, which is integrable. -/
theorem weightedMovingHeatL2Gradient_intervalIntegrable_of_uniform_norm_bound
    {eta c a r K : ℝ} (har : a ≤ r) (_hK : 0 ≤ K)
    {F : ℝ → WholeLineRealL2}
    (hF : ∀ q ∈ Set.Icc a r, ‖F q‖ ≤ K)
    (hhist_meas : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Gradient eta c (r - q) (F q))
      (volume.restrict (Set.Icc a r))) :
    IntervalIntegrable
      (fun q => weightedMovingHeatL2Gradient eta c (r - q) (F q))
      volume a r := by
  let A := weightedMovingHeatGradientHorizonConst eta c (r - a)
  have hA : 0 ≤ A :=
    weightedMovingHeatGradientHorizonConst_nonneg eta c (r - a)
  have hmajor : IntervalIntegrable
      (fun q : ℝ => A * K * (r - q) ^ (-(1 / 2 : ℝ)))
      volume a r := by
    exact (intervalIntegrable_sub_rpow_neg_half_between a r).const_mul
      (A * K)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le har] at hmajor ⊢
  apply hmajor.mono' hhist_meas
  filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
  have hlag0 : 0 ≤ r - q := sub_nonneg.mpr hq.2
  have hlagH : r - q ≤ r - a := by linarith [hq.1]
  calc
    ‖weightedMovingHeatL2Gradient eta c (r - q) (F q)‖ ≤
        A * (r - q) ^ (-(1 / 2 : ℝ)) * ‖F q‖ := by
      exact weightedMovingHeatL2Gradient_apply_norm_le_rpow_neg_half
        hlag0 hlagH (F q)
    _ ≤ A * (r - q) ^ (-(1 / 2 : ℝ)) * K :=
      mul_le_mul_of_nonneg_left (hF q hq)
        (mul_nonneg hA (Real.rpow_nonneg hlag0 _))
    _ = A * K * (r - q) ^ (-(1 / 2 : ℝ)) := by ring




/-- Any concrete function represented almost everywhere by an element of
`WholeLineRealL2` has an integrable square. -/
theorem integrable_sq_of_wholeLineRealL2_ae_eq
    (Z : WholeLineRealL2) {w : ℝ → ℝ}
    (hrep : ((Z : ℝ → ℝ) =ᵐ[volume] w)) :
    Integrable (fun x : ℝ => w x ^ 2) volume := by
  have hZsq : Integrable (fun x : ℝ => Z x ^ 2) volume :=
    (memLp_two_iff_integrable_sq (Lp.memLp Z).1).1 (Lp.memLp Z)
  refine hZsq.congr ?_
  filter_upwards [hrep] with x hx
  exact congrArg (fun z : ℝ => z ^ 2) hx



/-- The full spatial-gradient candidate is square-root Hölder on every
positive interior window.  The forcing is required only to be uniformly
bounded in the exact weighted `L²` space, together with the two Bochner
integrability statements which define the Duhamel histories. -/
theorem weightedMovingHeatFullGradientCandidate_sub_norm_le_sqrt
    {eta c a R s t delta K : ℝ}
    (hdelta : 0 < delta) (hK : 0 ≤ K)
    (haR : a < R)
    (hsInterior : a + delta ≤ s) (hst : s ≤ t) (htR : t ≤ R)
    (hstep : 0 < t - s)
    (hsmall : t - s ≤ min (delta / 2) 1)
    {F : ℝ → WholeLineRealL2} (Z₀ : WholeLineRealL2)
    (hF : ∀ q ∈ Set.Icc a R, ‖F q‖ ≤ K)
    (hTint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Gradient eta c (t - q) (F q))
      volume a t)
    (hSint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Gradient eta c (s - q) (F q))
      volume a s) :
    ‖weightedMovingHeatFullGradientCandidate eta c a Z₀ F t -
        weightedMovingHeatFullGradientCandidate eta c a Z₀ F s‖ ≤
      (weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
          (s - a) ^ (-(3 / 2 : ℝ)) * ‖Z₀‖ +
        5 * weightedMovingHeatGradientHorizonConst eta c (R - a) * K +
        2 * weightedMovingHeatGradientTimeHorizonConst eta c (R - a) * K) *
        Real.sqrt (t - s) := by
  have has : a ≤ s := by linarith
  have hr : 0 < s - a := by linarith
  have hh0 : 0 ≤ t - s := hstep.le
  have hrhR : (s - a) + (t - s) ≤ R - a := by linarith
  have hfar : a ≤ s - (t - s) := by
    have hhdelta : t - s ≤ delta / 2 :=
      hsmall.trans (min_le_left _ _)
    linarith
  have hhom0 :=
    weightedMovingHeatL2Gradient_sub_apply_norm_le_rpow_neg_three_half
      (eta := eta) (c := c) hr hh0 hrhR Z₀
  have hstep_one : t - s ≤ 1 := hsmall.trans (min_le_right _ _)
  have hle_sqrt : t - s ≤ Real.sqrt (t - s) := by
    rw [Real.le_sqrt' hstep]
    nlinarith
  have hH : 0 ≤ R - a := sub_nonneg.mpr haR.le
  have hB : 0 ≤
      weightedMovingHeatGradientTimeHorizonConst eta c (R - a) :=
    weightedMovingHeatGradientTimeHorizonConst_nonneg hH
  have hcoef : 0 ≤
      weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
        (s - a) ^ (-(3 / 2 : ℝ)) * ‖Z₀‖ := by positivity
  have hhom :
      ‖weightedMovingHeatL2Gradient eta c (t - a) Z₀ -
          weightedMovingHeatL2Gradient eta c (s - a) Z₀‖ ≤
        (weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
          (s - a) ^ (-(3 / 2 : ℝ)) * ‖Z₀‖) *
          Real.sqrt (t - s) := by
    calc
      ‖weightedMovingHeatL2Gradient eta c (t - a) Z₀ -
          weightedMovingHeatL2Gradient eta c (s - a) Z₀‖ =
          ‖weightedMovingHeatL2Gradient eta c
              ((s - a) + (t - s)) Z₀ -
            weightedMovingHeatL2Gradient eta c (s - a) Z₀‖ := by
        congr 3
        ring_nf
      _ ≤ (weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
            (s - a) ^ (-(3 / 2 : ℝ)) * (t - s)) * ‖Z₀‖ := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hhom0
      _ = (weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
            (s - a) ^ (-(3 / 2 : ℝ)) * ‖Z₀‖) * (t - s) := by ring
      _ ≤ (weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
            (s - a) ^ (-(3 / 2 : ℝ)) * ‖Z₀‖) *
            Real.sqrt (t - s) :=
        mul_le_mul_of_nonneg_left hle_sqrt hcoef
  have hduh := weightedMovingHeatL2Gradient_duhamel_sub_norm_le_sqrt
    (eta := eta) (c := c) haR hK has hst htR hstep hfar
      hF hTint hSint
  unfold weightedMovingHeatFullGradientCandidate
  calc
    ‖(weightedMovingHeatL2Gradient eta c (t - a) Z₀ +
          ∫ q in a..t,
            weightedMovingHeatL2Gradient eta c (t - q) (F q)) -
        (weightedMovingHeatL2Gradient eta c (s - a) Z₀ +
          ∫ q in a..s,
            weightedMovingHeatL2Gradient eta c (s - q) (F q))‖ ≤
        ‖weightedMovingHeatL2Gradient eta c (t - a) Z₀ -
            weightedMovingHeatL2Gradient eta c (s - a) Z₀‖ +
          ‖(∫ q in a..t,
              weightedMovingHeatL2Gradient eta c (t - q) (F q)) -
            ∫ q in a..s,
              weightedMovingHeatL2Gradient eta c (s - q) (F q)‖ := by
      have hrearrange :
          (weightedMovingHeatL2Gradient eta c (t - a) Z₀ +
              ∫ q in a..t,
                weightedMovingHeatL2Gradient eta c (t - q) (F q)) -
            (weightedMovingHeatL2Gradient eta c (s - a) Z₀ +
              ∫ q in a..s,
                weightedMovingHeatL2Gradient eta c (s - q) (F q)) =
          (weightedMovingHeatL2Gradient eta c (t - a) Z₀ -
              weightedMovingHeatL2Gradient eta c (s - a) Z₀) +
            ((∫ q in a..t,
                weightedMovingHeatL2Gradient eta c (t - q) (F q)) -
              ∫ q in a..s,
                weightedMovingHeatL2Gradient eta c (s - q) (F q)) := by
        abel
      rw [hrearrange]
      exact norm_add_le _ _
    _ ≤ (weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
            (s - a) ^ (-(3 / 2 : ℝ)) * ‖Z₀‖) * Real.sqrt (t - s) +
        (5 * weightedMovingHeatGradientHorizonConst eta c (R - a) * K +
          2 * weightedMovingHeatGradientTimeHorizonConst eta c (R - a) * K) *
          Real.sqrt (t - s) := add_le_add hhom hduh
    _ = _ := by ring

/-- Measurable-history specialization of the full gradient modulus.  The
integrable inverse-square-root endpoint majorant is discharged internally. -/
theorem weightedMovingHeatFullGradientCandidate_sub_norm_le_sqrt_of_history_measurable
    {eta c a R s t delta K : ℝ}
    (hdelta : 0 < delta) (hK : 0 ≤ K)
    (haR : a < R)
    (hsInterior : a + delta ≤ s) (hst : s ≤ t) (htR : t ≤ R)
    (hstep : 0 < t - s)
    (hsmall : t - s ≤ min (delta / 2) 1)
    {F : ℝ → WholeLineRealL2} (Z₀ : WholeLineRealL2)
    (hF : ∀ q ∈ Set.Icc a R, ‖F q‖ ≤ K)
    (hhist_meas : ∀ r ∈ Set.Icc a R,
      AEStronglyMeasurable
        (fun q => weightedMovingHeatL2Gradient eta c (r - q) (F q))
        (volume.restrict (Set.Icc a r))) :
    ‖weightedMovingHeatFullGradientCandidate eta c a Z₀ F t -
        weightedMovingHeatFullGradientCandidate eta c a Z₀ F s‖ ≤
      (weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
          (s - a) ^ (-(3 / 2 : ℝ)) * ‖Z₀‖ +
        5 * weightedMovingHeatGradientHorizonConst eta c (R - a) * K +
        2 * weightedMovingHeatGradientTimeHorizonConst eta c (R - a) * K) *
        Real.sqrt (t - s) := by
  have has : a ≤ s := by linarith
  have hat : a ≤ t := has.trans hst
  have hsR : s ≤ R := hst.trans htR
  have hTint :=
    weightedMovingHeatL2Gradient_intervalIntegrable_of_uniform_norm_bound
      (eta := eta) (c := c) hat hK
      (fun q hq => hF q ⟨hq.1, hq.2.trans htR⟩)
      (hhist_meas t ⟨hat, htR⟩)
  have hSint :=
    weightedMovingHeatL2Gradient_intervalIntegrable_of_uniform_norm_bound
      (eta := eta) (c := c) has hK
      (fun q hq => hF q ⟨hq.1, hq.2.trans hsR⟩)
      (hhist_meas s ⟨has, hsR⟩)
  exact weightedMovingHeatFullGradientCandidate_sub_norm_le_sqrt
    hdelta hK haR hsInterior hst htR hstep hsmall Z₀ hF hTint hSint

section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
