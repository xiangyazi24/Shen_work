import Chemotaxis.Paper1.WholeLineWeightedRegularityChiZeroForcingNatural
import Chemotaxis.Paper1.WholeLineWeightedRegularityNaturalCoreConstruction
import Chemotaxis.Paper1.WholeLineWeightedRegularityRemainderNatural

open Chemotaxis.Paper1

open Filter MeasureTheory Real Set Topology

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Exact weighted energy at zero sensitivity

For `chi = 0` the signal terms disappear from the perturbation energy.
The lower-order source is the weighted logistic reaction difference plus the
scalar conjugation term.  This gives a direct energy estimate without the
resolver factors used in the nonzero-sensitivity proof.
-/

/-- At zero sensitivity, the corrected lower-order remainder is controlled
only by the weighted population.  This is the reaction-only replacement for
the resolver estimate in the nonzero-sensitivity energy producer. -/
theorem correctedRemainderIntegral_le_chi_zero
    (p : CMParams) (hchi : p.χ = 0) {M T eta c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hM : 0 ≤ M)
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (huM : ∀ x, coMovingPath c u t x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |coMovingPath c u t x - U x| ^ 2)) :
    let W := weightedPopulation eta (coMovingPath c u) U t
    let R := correctedRemainderDensity p eta c
      (coMovingPath c u) (coMovingPath c v) U W
      (weightedPopulationX eta (coMovingPath c u) U t)
      (weightedSignal eta (coMovingPath c v) V t)
      (weightedSignalX eta (coMovingPath c v) V t) t
    Integrable R ∧
      (∫ x : ℝ, R x) ≤
        (eta ^ 2 - c * eta + reactionLip p.α M) *
          ∫ x : ℝ, W x ^ 2 := by
  dsimp only
  let W : ℝ → ℝ :=
    weightedPopulation eta (coMovingPath c u) U t
  let F : ℝ → ℝ := weightedGeneratorForcing p eta
    (coMovingPath c u) (coMovingPath c v) U V t
  let R : ℝ → ℝ := correctedRemainderDensity p eta c
    (coMovingPath c u) (coMovingPath c v) U W
    (weightedPopulationX eta (coMovingPath c u) U t)
    (weightedSignal eta (coMovingPath c v) V t)
    (weightedSignalX eta (coMovingPath c v) V t) t
  have huC : IsCUnifBdd (coMovingPath c u t) := by
    refine ⟨hu2.continuous, ⟨M, fun x => ?_⟩⟩
    rw [abs_of_nonneg (huM x).1]
    exact (huM x).2
  have hUC : IsCUnifBdd U := by
    refine ⟨hU2.continuous, ⟨M, fun x => ?_⟩⟩
    rw [abs_of_nonneg (hUM x).1]
    exact (hUM x).2
  have hW2 : Integrable (fun x => W x ^ 2) := by
    dsimp only [W]
    exact weightedPopulation_sq_integrable_of_weighted_difference hclose
  have hF2 : Integrable (fun x => F x ^ 2) := by
    dsimp only [F]
    exact (weightedGeneratorForcing_chi_zero_l2_data
      p hchi hM huC hUC huM hUM hclose).1
  have hWcont : Continuous W := by
    dsimp only [W]
    unfold weightedPopulation
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul
        (hu2.continuous.sub hU2.continuous)
  have hFcont : Continuous F := by
    dsimp only [F]
    exact weightedGeneratorForcing_continuous_of_classical_slices
      p hsol ht0 htT hTW hu2 hv2 hU2 hV2
  have hWF : Integrable (fun x => W x * F x) :=
    integrable_mul_of_sq_integrable_of_continuous
      hWcont hFcont hW2 hF2
  have hgrowth : Integrable (fun x =>
      (eta ^ 2 - c * eta) * W x ^ 2) :=
    hW2.const_mul (eta ^ 2 - c * eta)
  have hR : Integrable R := by
    refine (hWF.add hgrowth).congr (Eventually.of_forall fun x => ?_)
    have hsource :=
      weightedLowerOrderSource_sub_growth_eq_generatorForcing
        p (eta := eta) (c := c) hsol ht0 htT hTW
          (huM x).1 (hTW.U_pos x).le
          (hu2.of_le (by norm_num)) hv2
          (hU2.of_le (by norm_num)) hV2
    change W x * F x + (eta ^ 2 - c * eta) * W x ^ 2 = R x
    rw [show F x =
        weightedLowerOrderSource p eta c
            (coMovingPath c u) (coMovingPath c v) U W
            (weightedPopulationX eta (coMovingPath c u) U t)
            (weightedSignal eta (coMovingPath c v) V t)
            (weightedSignalX eta (coMovingPath c v) V t) t x -
          (eta ^ 2 - c * eta) * W x by
        simpa only [F, W] using hsource.symm]
    rw [show R x = W x * weightedLowerOrderSource p eta c
          (coMovingPath c u) (coMovingPath c v) U W
          (weightedPopulationX eta (coMovingPath c u) U t)
          (weightedSignal eta (coMovingPath c v) V t)
          (weightedSignalX eta (coMovingPath c v) V t) t x by
      simpa only [R] using
        correctedRemainderDensity_eq_population_mul_lowerOrderSource
          p eta c (coMovingPath c u) (coMovingPath c v) U W
            (weightedPopulationX eta (coMovingPath c u) U t)
            (weightedSignal eta (coMovingPath c v) V t)
            (weightedSignalX eta (coMovingPath c v) V t) t x]
    ring
  have hLip : 0 ≤ reactionLip p.α M := reactionLip_nonneg p.hα hM
  have hFpoint : ∀ x, |F x| ≤ reactionLip p.α M * |W x| := by
    intro x
    have hr := reaction_increment_abs_le p.hα hM (hUM x) (huM x)
    rw [show F x = weightedReactionDifference p eta
        (coMovingPath c u t) U x by
      exact weightedGeneratorForcing_eq_weightedReactionDifference_of_chi_zero
        p hchi eta (coMovingPath c u) (coMovingPath c v) U V t x]
    unfold weightedReactionDifference W weightedPopulation
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
      abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (eta * x) *
          |reactionFun p.α (coMovingPath c u t x) - reactionFun p.α (U x)| ≤
        Real.exp (eta * x) *
          (reactionLip p.α M * |coMovingPath c u t x - U x|) :=
        mul_le_mul_of_nonneg_left hr (Real.exp_nonneg _)
      _ = reactionLip p.α M *
          (Real.exp (eta * x) * |coMovingPath c u t x - U x|) := by ring
  have hWFpoint : ∀ x, W x * F x ≤ reactionLip p.α M * W x ^ 2 := by
    intro x
    calc
      W x * F x ≤ |W x * F x| := le_abs_self _
      _ = |W x| * |F x| := abs_mul _ _
      _ ≤ |W x| * (reactionLip p.α M * |W x|) :=
        mul_le_mul_of_nonneg_left (hFpoint x) (abs_nonneg _)
      _ = reactionLip p.α M * W x ^ 2 := by
        rw [← sq_abs]
        ring
  have hpoint : ∀ x, R x ≤
      (eta ^ 2 - c * eta + reactionLip p.α M) * W x ^ 2 := by
    intro x
    have hsource :=
      weightedLowerOrderSource_sub_growth_eq_generatorForcing
        p (eta := eta) (c := c) hsol ht0 htT hTW
          (huM x).1 (hTW.U_pos x).le
          (hu2.of_le (by norm_num)) hv2
          (hU2.of_le (by norm_num)) hV2
    have hReq : R x = W x * F x +
        (eta ^ 2 - c * eta) * W x ^ 2 := by
      rw [show R x = W x * weightedLowerOrderSource p eta c
            (coMovingPath c u) (coMovingPath c v) U W
            (weightedPopulationX eta (coMovingPath c u) U t)
            (weightedSignal eta (coMovingPath c v) V t)
            (weightedSignalX eta (coMovingPath c v) V t) t x by
        simpa only [R] using
          correctedRemainderDensity_eq_population_mul_lowerOrderSource
            p eta c (coMovingPath c u) (coMovingPath c v) U W
              (weightedPopulationX eta (coMovingPath c u) U t)
              (weightedSignal eta (coMovingPath c v) V t)
              (weightedSignalX eta (coMovingPath c v) V t) t x]
      rw [show weightedLowerOrderSource p eta c
            (coMovingPath c u) (coMovingPath c v) U W
            (weightedPopulationX eta (coMovingPath c u) U t)
            (weightedSignal eta (coMovingPath c v) V t)
            (weightedSignalX eta (coMovingPath c v) V t) t x =
          F x + (eta ^ 2 - c * eta) * W x by
        dsimp only [F, W]
        linarith [hsource]]
      ring
    rw [hReq]
    nlinarith [hWFpoint x]
  refine ⟨hR, ?_⟩
  calc
    (∫ x : ℝ, R x) ≤ ∫ x : ℝ,
        (eta ^ 2 - c * eta + reactionLip p.α M) * W x ^ 2 :=
      integral_mono_ae hR
        (hW2.const_mul (eta ^ 2 - c * eta + reactionLip p.α M))
        (Eventually.of_forall hpoint)
    _ = (eta ^ 2 - c * eta + reactionLip p.α M) *
        ∫ x : ℝ, W x ^ 2 := by rw [integral_const_mul]



end Chemotaxis.Paper1
