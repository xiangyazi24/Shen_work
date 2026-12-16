import Chemotaxis.Paper2.IntervalBFormJensenBarrierBypass
import Chemotaxis.PDE.Interval.IntervalDuhamelRegularity
import Chemotaxis.PDE.Interval.IntervalSourceCoefficientTimeC1
import Chemotaxis.Paper2.IntervalPicardLimitK1

import Mathlib.Analysis.Convex.Integral

open Chemotaxis.PDE

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace Chemotaxis.Paper2.Batch1FoundationalLemmas

open Chemotaxis.IntervalDomain (intervalMeasure intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel
  (intervalFullSemigroupOperator intervalNeumannFullKernel)
open Chemotaxis.IntervalDuhamelClosedC2 (DuhamelSourceTimeC1)
open Chemotaxis.IntervalSourceCoefficientTimeC1 (localRestartCoeff)
open Chemotaxis.Paper2.BFormPositiveDatumNegPart (FullKernelJensenInequality)

local notation "λ_" n => unitIntervalCosineEigenvalue n

/-! ## 1. Restart coefficient ODE for the Picard-limit local restart. -/


/-! ## 2. Full-kernel Jensen inequality. -/

/-- Jensen for the positive-time full Neumann heat kernel, under the standard
measurable bounded-input hypotheses needed by the Bochner integral API. -/
theorem fullKernelJensenInequality_of_aestronglyMeasurable_bounded
    {f : ℝ → ℝ} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f (intervalMeasure 1))
    (hf_bdd : ∀ y, |f y| ≤ M) :
    FullKernelJensenInequality f := by
  intro σ x hσ
  let K : ℝ → ℝ := fun y => intervalNeumannFullKernel σ x y
  let Kd : ℝ → ENNReal := fun y => ENNReal.ofReal (K y)
  let μK := (intervalMeasure 1).withDensity Kd
  have hK_nn : ∀ y, 0 ≤ K y := fun y =>
    Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel_nonneg hσ x y
  have hK_int : Integrable K (intervalMeasure 1) := by
    simpa [K] using
      Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel_integrable hσ x
  have hKd_aem : AEMeasurable Kd (intervalMeasure 1) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      hK_int.aestronglyMeasurable.aemeasurable
  have hKd_ae_lt : ∀ᵐ y ∂(intervalMeasure 1), Kd y < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hKd_toReal : ∀ y, (Kd y).toReal = K y := by
    intro y
    simp [Kd, ENNReal.toReal_ofReal (hK_nn y)]
  have hmassK : ∫ y, K y ∂(intervalMeasure 1) = 1 := by
    simpa [K] using
      Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel_intervalMeasure_integral_eq_one
        hσ x
  have hμK_mass : μK Set.univ = 1 := by
    rw [show μK = (intervalMeasure 1).withDensity Kd from rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hK_int
        (Filter.Eventually.of_forall hK_nn)]
    simp [hmassK]
  have : IsProbabilityMeasure μK := ⟨hμK_mass⟩
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (f 0)) (hf_bdd 0)
  have hf2_meas : AEStronglyMeasurable (fun y => f y ^ (2 : ℕ))
      (intervalMeasure 1) := by
    have hsimpa := hf_meas.mul hf_meas; simp only [pow_two] at hsimpa ⊢; exact hsimpa
  have hf2_bdd : ∀ y, |f y ^ (2 : ℕ)| ≤ M ^ (2 : ℕ) := by
    intro y
    have hsq : (f y) ^ (2 : ℕ) ≤ M ^ (2 : ℕ) := by
      rw [sq_le_sq]
      simpa [abs_of_nonneg hM_nonneg] using hf_bdd y
    simpa [abs_of_nonneg (sq_nonneg (f y))] using hsq
  have hKf_int : Integrable (fun y => K y * f y) (intervalMeasure 1) := by
    have hmul : Integrable (fun y => f y * K y) (intervalMeasure 1) :=
      hK_int.bdd_mul hf_meas
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]
          exact hf_bdd y)
    exact hmul.congr (Eventually.of_forall fun y => by ring)
  have hKf2_int : Integrable (fun y => K y * f y ^ (2 : ℕ))
      (intervalMeasure 1) := by
    have hmul : Integrable (fun y => (f y ^ (2 : ℕ)) * K y)
        (intervalMeasure 1) :=
      hK_int.bdd_mul hf2_meas
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]
          exact hf2_bdd y)
    exact hmul.congr (Eventually.of_forall fun y => by ring)
  have hf_int_μK : Integrable f μK := by
    rw [show μK = (intervalMeasure 1).withDensity Kd from rfl,
      integrable_withDensity_iff_integrable_smul₀' hKd_aem hKd_ae_lt,
      show (fun y => (Kd y).toReal • f y) = fun y => K y * f y by
        ext y; simp [hKd_toReal, smul_eq_mul]]
    exact hKf_int
  have hf2_int_μK : Integrable (fun y => f y ^ (2 : ℕ)) μK := by
    rw [show μK = (intervalMeasure 1).withDensity Kd from rfl,
      integrable_withDensity_iff_integrable_smul₀' hKd_aem hKd_ae_lt,
      show (fun y => (Kd y).toReal • f y ^ (2 : ℕ)) =
          fun y => K y * f y ^ (2 : ℕ) by
        ext y; simp [hKd_toReal, smul_eq_mul]]
    exact hKf2_int
  have hint_rel : ∀ g : ℝ → ℝ,
      ∫ y, g y ∂μK = ∫ y, K y * g y ∂(intervalMeasure 1) := by
    intro g
    rw [show μK = (intervalMeasure 1).withDensity Kd from rfl,
      integral_withDensity_eq_integral_toReal_smul₀ hKd_aem hKd_ae_lt]
    congr 1
    ext y
    simp [hKd_toReal, smul_eq_mul]
  have hconv : ConvexOn ℝ (Set.univ : Set ℝ) (fun z : ℝ => z ^ (2 : ℕ)) := by
    simpa using (show Even (2 : ℕ) by norm_num).convexOn_pow (𝕜 := ℝ)
  have hJ := hconv.map_integral_le
    ((continuous_id.pow 2).continuousOn) isClosed_univ
    (Filter.Eventually.of_forall fun y => Set.mem_univ (f y))
    hf_int_μK hf2_int_μK
  rw [hint_rel f, hint_rel (fun y => f y ^ (2 : ℕ))] at hJ
  simpa [intervalFullSemigroupOperator, K] using hJ

/-! ## 3. Discounted mild lower bound from the exact Duhamel lower remainder. -/


/-! ## 4. Summability wrappers. -/




end Chemotaxis.Paper2.Batch1FoundationalLemmas
