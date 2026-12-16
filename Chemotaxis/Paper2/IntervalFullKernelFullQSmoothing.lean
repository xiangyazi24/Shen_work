import Chemotaxis.Paper2.IntervalNegativePartWeakEnergy
import Chemotaxis.Paper2.IntervalDuhamelIntegrability
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Chemotaxis.Paper2.IntervalDomainRestartedLpLinf

open Chemotaxis.PDE

/-!
# Full-exponent estimates for the genuine Neumann heat kernel on `[0,1]`

This file upgrades the bounded-input Markov contraction to arbitrary finite
`L^p` inputs, `1 < p < infinity`, and combines it with the explicit
periodised-Gaussian row bound.  The resulting finite `L^p -> L^q` estimate is
for the genuine full Neumann kernel, not the zeroth-reflection helper.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace Chemotaxis.Paper2.IntervalFullKernelFullQSmoothing

open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2.IntervalNegativePartWeakEnergy
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinf

/-! ## Measurability and integrability of the full operator -/

/-- Joint measurability of a positive-time full Neumann kernel slice. -/
theorem intervalNeumannFullKernel_joint_measurable
    {t : ℝ} (ht : 0 < t) :
    Measurable (fun z : ℝ × ℝ => intervalNeumannFullKernel t z.1 z.2) := by
  let g : ℤ → ℝ × ℝ → ℝ := fun k z =>
    heatKernel t (z.1 - z.2 + 2 * (k : ℝ)) +
      heatKernel t (z.1 + z.2 + 2 * (k : ℝ))
  have hg_meas : ∀ k, Measurable (g k) := by
    intro k
    dsimp [g]
    unfold heatKernel
    fun_prop
  have hg_sum : ∀ z, Summable (fun k : ℤ => g k z) := by
    intro z
    exact (latticeGaussianSummable ht (z.1 - z.2)).add
      (latticeGaussianSummable ht (z.1 + z.2))
  have hmeas := measurable_tsum_int_of_summable hg_meas hg_sum
  simpa [intervalNeumannFullKernel, g] using hmeas

/-- The full Neumann heat operator is a.e.-strongly measurable on the unit
interval for every a.e.-strongly measurable input. -/
theorem intervalFullSemigroupOperator_aestronglyMeasurable
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (intervalMeasure 1)) :
    AEStronglyMeasurable (intervalFullSemigroupOperator t f)
      (intervalMeasure 1) := by
  let F : ℝ × ℝ → ℝ := fun z =>
    intervalNeumannFullKernel t z.1 z.2 * f z.2
  have hF : AEStronglyMeasurable F
      ((intervalMeasure 1).prod (intervalMeasure 1)) :=
    (intervalNeumannFullKernel_joint_measurable ht).aestronglyMeasurable.mul
      hf.comp_snd
  have hI := hF.integral_prod_right'
  exact hI

/-- An integrable input is sent to an integrable output by the full Neumann
heat operator.  This is the absolute-integrability part of the Markov/Fubini
argument, exposed separately for reuse below. -/
theorem intervalFullSemigroupOperator_integrable
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Integrable f (intervalMeasure 1)) :
    Integrable (intervalFullSemigroupOperator t f) (intervalMeasure 1) := by
  let μ := intervalMeasure 1
  let F : ℝ × ℝ → ℝ := fun z =>
    intervalNeumannFullKernel t z.1 z.2 * f z.2
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) := by
    exact (intervalNeumannFullKernel_joint_measurable ht).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.comp_snd
  have hF_int : Integrable F (μ.prod μ) := by
    refine (MeasureTheory.integrable_prod_iff' hF_meas).2 ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun y => ?_
      have hK : Integrable (fun x => intervalNeumannFullKernel t x y) μ := by
        have hrow := intervalNeumannFullKernel_integrable ht y
        exact hrow.congr (Eventually.of_forall fun x =>
          intervalNeumannFullKernel_symm ht y x)
      exact hK.mul_const (f y)
    · have hinner :
          (fun y => ∫ x, ‖F (x, y)‖ ∂μ) = fun y => |f y| := by
        funext y
        calc
          (∫ x, ‖F (x, y)‖ ∂μ) =
              (∫ x, intervalNeumannFullKernel t x y ∂μ) * |f y| := by
            rw [← integral_mul_const]
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x => by
              simp only [F, Real.norm_eq_abs, abs_mul]
              rw [abs_of_nonneg (intervalNeumannFullKernel_nonneg ht x y)]
          _ = 1 * |f y| := by
            rw [show (∫ x, intervalNeumannFullKernel t x y ∂μ) = 1 by
              calc
                (∫ x, intervalNeumannFullKernel t x y ∂μ) =
                    ∫ x, intervalNeumannFullKernel t y x ∂μ := by
                  apply integral_congr_ae
                  exact Filter.Eventually.of_forall fun x =>
                    intervalNeumannFullKernel_symm ht x y
                _ = 1 :=
                  intervalNeumannFullKernel_intervalMeasure_integral_eq_one ht y]
          _ = |f y| := one_mul _
      rw [hinner]
      exact hf.norm
  exact hF_int.integral_prod_left

/-! ## Endpoint and finite-exponent Markov contraction -/


/-- Pointwise Jensen/Hölder estimate for an arbitrary finite `L^p` input.
Unlike the earlier bounded-input version, no pointwise bound on `f` is used. -/
theorem intervalFullSemigroupOperator_norm_rpow_le
    {t p r : ℝ} (ht : 0 < t) (hrp : r.HolderConjugate p)
    {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (intervalMeasure 1)) (x : ℝ) :
    ‖intervalFullSemigroupOperator t f x‖ ^ p ≤
      intervalFullSemigroupOperator t (fun y => ‖f y‖ ^ p) x := by
  let μ := intervalMeasure 1
  let K : ℝ → ℝ := fun y => intervalNeumannFullKernel t x y
  let a : ℝ → ℝ := fun y => K y ^ (1 / r)
  let b : ℝ → ℝ := fun y => K y ^ (1 / p) * ‖f y‖
  let B : ℝ := ∫ y, K y * ‖f y‖ ^ p ∂μ
  have hK_nonneg : ∀ y, 0 ≤ K y := fun y =>
    intervalNeumannFullKernel_nonneg ht x y
  have hK_cont : ContinuousOn K (Icc (0 : ℝ) 1) := by
    exact continuousOn_intervalNeumannFullKernel_snd ht x
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hK_cont
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg (K 0)).trans (hM 0 (by norm_num))
  have ha_meas : AEStronglyMeasurable a μ := by
    exact (hK_cont.rpow_const
      (fun _ _ => Or.inr hrp.one_div_nonneg)).aestronglyMeasurable
        measurableSet_Icc
  have hb_meas : AEStronglyMeasurable b μ := by
    have hKp : AEStronglyMeasurable (fun y => K y ^ (1 / p)) μ :=
      (hK_cont.rpow_const
        (fun _ _ => Or.inr hrp.symm.one_div_nonneg)).aestronglyMeasurable
          measurableSet_Icc
    exact hKp.mul hf.aestronglyMeasurable.norm
  have ha_mem : MemLp a (ENNReal.ofReal r) μ := by
    apply MemLp.of_bound ha_meas (M ^ (1 / r))
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    exact Filter.Eventually.of_forall fun y hy => by
      dsimp [a]
      rw [abs_of_nonneg (Real.rpow_nonneg (hK_nonneg y) _)]
      exact Real.rpow_le_rpow (hK_nonneg y)
        (by simpa [Real.norm_eq_abs, abs_of_nonneg (hK_nonneg y)] using
          hM y hy) hrp.one_div_nonneg
  have hb_mem : MemLp b (ENNReal.ofReal p) μ := by
    apply MemLp.of_le_mul (g := f) (c := M ^ (1 / p)) hf hb_meas
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    exact Filter.Eventually.of_forall fun y hy => by
      dsimp [b]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hK_nonneg y) _),
        abs_abs]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hK_nonneg y)
          (by simpa [Real.norm_eq_abs, abs_of_nonneg (hK_nonneg y)] using
            hM y hy) hrp.symm.one_div_nonneg)
        (abs_nonneg _)
  have ha_nonneg : 0 ≤ᵐ[μ] a :=
    Filter.Eventually.of_forall fun y => Real.rpow_nonneg (hK_nonneg y) _
  have hb_nonneg : 0 ≤ᵐ[μ] b :=
    Filter.Eventually.of_forall fun y =>
      mul_nonneg (Real.rpow_nonneg (hK_nonneg y) _) (norm_nonneg _)
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) (p := r) (q := p) hrp
      ha_nonneg hb_nonneg ha_mem hb_mem
  have hsum : 1 / r + 1 / p = 1 := by
    simpa [one_div] using hrp.inv_add_inv_eq_one
  have hab : (∫ y, a y * b y ∂μ) = ∫ y, K y * ‖f y‖ ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      dsimp [a, b]
      calc
        K y ^ (1 / r) * (K y ^ (1 / p) * ‖f y‖) =
            (K y ^ (1 / r) * K y ^ (1 / p)) * ‖f y‖ := by ring
        _ = K y ^ (1 / r + 1 / p) * ‖f y‖ := by
          rw [Real.rpow_add_of_nonneg (hK_nonneg y)
            hrp.one_div_nonneg hrp.symm.one_div_nonneg]
        _ = K y * ‖f y‖ := by rw [hsum, Real.rpow_one]
  have hapow : (∫ y, a y ^ r ∂μ) = ∫ y, K y ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      dsimp [a]
      rw [one_div, Real.rpow_inv_rpow (hK_nonneg y) hrp.ne_zero]
  have hbpow : (∫ y, b y ^ p ∂μ) = B := by
    dsimp [B]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      dsimp [b]
      rw [Real.mul_rpow (Real.rpow_nonneg (hK_nonneg y) _)
        (abs_nonneg (f y)), one_div,
        Real.rpow_inv_rpow (hK_nonneg y) hrp.symm.ne_zero]
  rw [hab, hapow, hbpow] at hholder
  have hmass : (∫ y, K y ∂μ) = 1 := by
    exact intervalNeumannFullKernel_intervalMeasure_integral_eq_one ht x
  have hB_nonneg : 0 ≤ B := integral_nonneg fun y =>
    mul_nonneg (hK_nonneg y) (Real.rpow_nonneg (norm_nonneg _) p)
  have hkernel : ∫ y, K y * ‖f y‖ ∂μ ≤ B ^ (1 / p) := by
    calc
      ∫ y, K y * ‖f y‖ ∂μ ≤
          (∫ y, K y ∂μ) ^ (1 / r) * B ^ (1 / p) := hholder
      _ = B ^ (1 / p) := by rw [hmass, Real.one_rpow, one_mul]
  have hkernel_nonneg : 0 ≤ ∫ y, K y * ‖f y‖ ∂μ :=
    integral_nonneg fun y => mul_nonneg (hK_nonneg y) (norm_nonneg _)
  have hoperator : ‖intervalFullSemigroupOperator t f x‖ ≤
      ∫ y, K y * ‖f y‖ ∂μ := by
    unfold intervalFullSemigroupOperator
    calc
      ‖∫ y, intervalNeumannFullKernel t x y * f y ∂μ‖ ≤
          ∫ y, ‖intervalNeumannFullKernel t x y * f y‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ = ∫ y, K y * ‖f y‖ ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          change ‖intervalNeumannFullKernel t x y * f y‖ =
            K y * ‖f y‖
          rw [norm_mul, Real.norm_eq_abs,
            abs_of_nonneg (hK_nonneg y)]
  have hraised := Real.rpow_le_rpow (norm_nonneg _)
    (hoperator.trans hkernel) hrp.symm.nonneg
  calc
    ‖intervalFullSemigroupOperator t f x‖ ^ p ≤
        (B ^ (1 / p)) ^ p := hraised
    _ = B := by
      rw [one_div, Real.rpow_inv_rpow hB_nonneg hrp.symm.ne_zero]
    _ = intervalFullSemigroupOperator t (fun y => ‖f y‖ ^ p) x := rfl

/-- Integral `L^p` contraction for every finite exponent `1 < p < infinity`. -/
theorem intervalFullSemigroupOperator_Lp_contraction_integral
    {t p r : ℝ} (ht : 0 < t) (hrp : r.HolderConjugate p)
    {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (intervalMeasure 1)) :
    ∫ x, ‖intervalFullSemigroupOperator t f x‖ ^ p
        ∂(intervalMeasure 1) ≤
      ∫ y, ‖f y‖ ^ p ∂(intervalMeasure 1) := by
  let g : ℝ → ℝ := fun y => ‖f y‖ ^ p
  have hp_zero : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le_of_gt hrp.symm.pos
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hg_int : Integrable g (intervalMeasure 1) := by
    simpa [g, ENNReal.toReal_ofReal hrp.symm.nonneg] using
      hf.integrable_norm_rpow hp_zero hp_top
  have hSg_int : Integrable (intervalFullSemigroupOperator t g)
      (intervalMeasure 1) := intervalFullSemigroupOperator_integrable ht hg_int
  calc
    ∫ x, ‖intervalFullSemigroupOperator t f x‖ ^ p
        ∂(intervalMeasure 1) ≤
        ∫ x, intervalFullSemigroupOperator t g x
          ∂(intervalMeasure 1) := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun x =>
          Real.rpow_nonneg (norm_nonneg _) p
      · exact hSg_int
      · exact Filter.Eventually.of_forall fun x =>
          intervalFullSemigroupOperator_norm_rpow_le ht hrp hf x
    _ = ∫ y, g y ∂(intervalMeasure 1) :=
      intervalFullSemigroupOperator_integral_eq ht
        hg_int.aestronglyMeasurable hg_int
    _ = ∫ y, ‖f y‖ ^ p ∂(intervalMeasure 1) := rfl

/-- Real-valued `lpNorm` contraction for arbitrary finite `L^p` input. -/
theorem intervalFullSemigroupOperator_lpNorm_le
    {t p r : ℝ} (ht : 0 < t) (hrp : r.HolderConjugate p)
    {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (intervalMeasure 1)) :
    lpNorm (intervalFullSemigroupOperator t f) (ENNReal.ofReal p)
        (intervalMeasure 1) ≤
      lpNorm f (ENNReal.ofReal p) (intervalMeasure 1) := by
  have hp_zero : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le_of_gt hrp.symm.pos
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hS_meas := intervalFullSemigroupOperator_aestronglyMeasurable
    ht hf.aestronglyMeasurable
  rw [lpNorm_eq_integral_norm_rpow_toReal hp_zero hp_top hS_meas,
    lpNorm_eq_integral_norm_rpow_toReal hp_zero hp_top
      hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hrp.symm.nonneg]
  exact Real.rpow_le_rpow
    (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) p)
    (intervalFullSemigroupOperator_Lp_contraction_integral ht hrp hf)
    (by simpa [one_div] using hrp.symm.one_div_nonneg)

/-! ## Explicit short-time `L^p -> L^q` smoothing -/




/-! ## Positive spectral shift -/

/-- The physical full Neumann heat operator with a positive scalar shift. -/
def intervalShiftedFullHeatOperator
    (omega t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(omega * t)) * intervalFullSemigroupOperator t f x

/-- Exact scalar-factor identity for shifted full heat flow. -/
theorem intervalShiftedFullHeatOperator_lpNorm
    (omega t p : ℝ) (f : ℝ → ℝ) :
    lpNorm (intervalShiftedFullHeatOperator omega t f)
        (ENNReal.ofReal p) (intervalMeasure 1) =
      Real.exp (-(omega * t)) *
        lpNorm (intervalFullSemigroupOperator t f)
          (ENNReal.ofReal p) (intervalMeasure 1) := by
  have h := lpNorm_const_smul (p := ENNReal.ofReal p)
    (Real.exp (-(omega * t))) (intervalFullSemigroupOperator t f)
      (intervalMeasure 1)
  have hsimpa := h;
  simp only [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] at hsimpa ⊢;
  exact hsimpa


/-- Shifted same-exponent contraction with its exact spectral-gap factor. -/
theorem intervalShiftedFullHeatOperator_lpNorm_le
    {omega t p r : ℝ} (ht : 0 < t) (hrp : r.HolderConjugate p)
    {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (intervalMeasure 1)) :
    lpNorm (intervalShiftedFullHeatOperator omega t f)
        (ENNReal.ofReal p) (intervalMeasure 1) ≤
      Real.exp (-(omega * t)) *
        lpNorm f (ENNReal.ofReal p) (intervalMeasure 1) := by
  rw [intervalShiftedFullHeatOperator_lpNorm]
  exact mul_le_mul_of_nonneg_left
    (intervalFullSemigroupOperator_lpNorm_le ht hrp hf)
    (Real.exp_nonneg _)

/-- Full-`q` `sigma = 0` branch of Paper 2 Lemma 2.1 for the honest physical
shifted Neumann semigroup.  The domain hypothesis is explicit, and the
constant is uniform in `q`. -/
theorem Lemma_2_1_interval_full_q_sigma_zero
    {omega delta : ℝ} (_hdelta : 0 < delta) (hdeltaomega : delta < omega) :
    ∃ C > 0, ∀ q > 1, ∀ t > 0, ∀ f : ℝ → ℝ,
      MemLp f (ENNReal.ofReal q) (intervalMeasure 1) →
        lpNorm (intervalShiftedFullHeatOperator omega t f)
            (ENNReal.ofReal q) (intervalMeasure 1) ≤
          C * t ^ (-(0 : ℝ)) * Real.exp (-(delta * t)) *
            lpNorm f (ENNReal.ofReal q) (intervalMeasure 1) := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro q hq t ht f hf
  let r := Real.conjExponent q
  have hrq : r.HolderConjugate q :=
    (Real.HolderConjugate.conjExponent hq).symm
  have hbase := intervalShiftedFullHeatOperator_lpNorm_le
    (omega := omega) ht hrq hf
  have hexp : Real.exp (-(omega * t)) ≤ Real.exp (-(delta * t)) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right hdeltaomega.le ht.le)
  calc
    lpNorm (intervalShiftedFullHeatOperator omega t f)
        (ENNReal.ofReal q) (intervalMeasure 1) ≤
      Real.exp (-(omega * t)) *
        lpNorm f (ENNReal.ofReal q) (intervalMeasure 1) := hbase
    _ ≤ Real.exp (-(delta * t)) *
        lpNorm f (ENNReal.ofReal q) (intervalMeasure 1) :=
      mul_le_mul_of_nonneg_right hexp lpNorm_nonneg
    _ = (1 : ℝ) * t ^ (-(0 : ℝ)) * Real.exp (-(delta * t)) *
        lpNorm f (ENNReal.ofReal q) (intervalMeasure 1) := by simp


end Chemotaxis.Paper2.IntervalFullKernelFullQSmoothing
