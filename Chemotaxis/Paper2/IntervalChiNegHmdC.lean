/-
For negative sensitivity, interchange cosine coefficients and the time integral
under almost-everywhere integrability. Spectral window estimates require 1/2 < σ < 3/2.
-/
import Chemotaxis.Paper2.IntervalSpectralMultiplierBound
import Chemotaxis.Paper2.IntervalHSigmaScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Chemotaxis.Paper2.IntervalDivergenceModeIdentity
import Chemotaxis.PDE.Interval.IntervalCosineSliceRegularity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Chemotaxis.PDE.Interval.IntervalCosineInversion
import Chemotaxis.Paper2.IntervalDomainLemma21
import Chemotaxis.Paper2.IntervalGradientCoeffDuhamel
import Chemotaxis.Paper2.IntervalChiNegCloseBaseSeed
import Chemotaxis.Paper2.IntervalConjugatePicard
import Chemotaxis.PDE.Interval.IntervalDuhamelClosedC2
import Chemotaxis.PDE.Interval.IntervalNeumannFullKernel
import Chemotaxis.Paper2.IntervalConjugateSourceTransferIdentities
import Chemotaxis.Paper2.IntervalMildPicardRegularity
import Chemotaxis.Paper2.IntervalChiNegTrajBanach
import Chemotaxis.Paper2.IntervalConjugatePicardBounds
import Mathlib.Topology.MetricSpace.Contracting
import Chemotaxis.Paper2.IntervalConjugateHmapsToPos
import Chemotaxis.Paper2.IntervalConjugateKernelJointMeas
import Chemotaxis.Paper2.IntervalConjugateFluxDiffBall
import Chemotaxis.Paper2.IntervalConjugateLogisticDiffBall
import Chemotaxis.Paper2.IntervalConjugateBallSupBound
import Chemotaxis.Paper2.IntervalConjugateConePreserved
import Chemotaxis.Paper2.IntervalMildPicardThreshold
import Chemotaxis.Paper2.IntervalPicardIterateRestart
import Chemotaxis.Paper2.IntervalDomainPopulationEquationImplication
import Chemotaxis.Paper2.IntervalReflCircleContinuousOn
import Chemotaxis.Paper2.IntervalMildPicard
import Chemotaxis.PDE.Interval.IntervalResolverPositivity


import Chemotaxis.Paper2.IntervalGradientCoeffDuhamel
import Chemotaxis.Paper2.IntervalMildPicardThreshold

noncomputable section

namespace Chemotaxis.Paper2.IntervalChiNegHmdC

open Set MeasureTheory
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalDomain)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalConjugatePicard (ConjugateMildSolutionData)
open Chemotaxis.IntervalMildPicard (HasContinuousSlices)
open Chemotaxis.Paper2 (PaperPositiveInitialDatum)
open Chemotaxis.Paper2.HSigmaScale (lam MemHSigma)
open Chemotaxis.Paper2.IntervalDivergenceModeIdentity (sineCoeffs)
open Chemotaxis.Paper2.IntervalGradientCoeffDuhamel
  (cosineCoeffs_intervalFullSemigroupOperator_diag)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalMildPicardRegularity
  (cosineCoeffs_abs_le_of_continuous_bounded cosineCoeffs_eq_factor_mul_integral)

/-! ## 1. Source regularity for `uTilde` — DERIVED from landed mild data. -/


/-! ## 4. `cosineCoeffs_integral_swap_ae` — the null-diagonal-tolerant Fubini swap.

The a.e.-Fubini swap the two `hmd` swaps need: it replaces the closed-slab
`ContinuousOn` hypothesis of `cosineCoeffs_integral_swap'` by joint MEASURABILITY +
an L∞ bound (so a Lebesgue-null diagonal discontinuity is tolerated).  Product
integrability comes from boundedness on the finite product measure; the swap from
`MeasureTheory.integral_integral_swap`. -/
theorem cosineCoeffs_integral_swap_ae {t C : ℝ} (ht : 0 ≤ t) (g : ℝ → ℝ → ℝ)
    (hmeas : Measurable (Function.uncurry g))
    (hbnd : ∀ s x, |g s x| ≤ C) (k : ℕ) :
    cosineCoeffs (fun x => ∫ s in (0 : ℝ)..t, g s x) k
      = ∫ s in (0 : ℝ)..t, cosineCoeffs (g s) k := by
  set F : ℝ → ℝ → ℝ := fun s x => Real.cos ((k:ℝ) * Real.pi * x) * g s x with hF
  have hcos : Continuous (fun x : ℝ => Real.cos ((k:ℝ) * Real.pi * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id')
  have hFmeas : Measurable (Function.uncurry F) :=
    (hcos.measurable.comp measurable_snd).mul hmeas
  have hFbnd : ∀ p : ℝ × ℝ, ‖Function.uncurry F p‖ ≤ |C| := by
    intro p
    rw [Real.norm_eq_abs, hF]; simp only [Function.uncurry, abs_mul]
    calc |Real.cos ((k:ℝ) * Real.pi * p.2)| * |g p.1 p.2|
        ≤ 1 * |C| := by
          refine mul_le_mul (Real.abs_cos_le_one _)
            (le_trans (hbnd p.1 p.2) (le_abs_self C)) (abs_nonneg _) (by norm_num)
      _ = |C| := one_mul _
  have hcore : (∫ x in (0 : ℝ)..1,
        Real.cos ((k:ℝ) * Real.pi * x) * (∫ s in (0 : ℝ)..t, g s x))
      = ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1,
          Real.cos ((k:ℝ) * Real.pi * x) * g s x := by
    have hint_prod : Integrable (Function.uncurry F)
        ((volume.restrict (Set.Ioc (0 : ℝ) t)).prod
          (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      refine ⟨hFmeas.aestronglyMeasurable, ?_⟩
      refine (hasFiniteIntegral_const |C|).mono (Filter.Eventually.of_forall ?_)
      intro p; rw [Real.norm_eq_abs (|C|), abs_abs]; exact hFbnd p
    have hswap := MeasureTheory.integral_integral_swap (f := F) hint_prod
    have hLHS : (∫ x in (0 : ℝ)..1,
          Real.cos ((k:ℝ) * Real.pi * x) * (∫ s in (0 : ℝ)..t, g s x))
        = ∫ x, (∫ s, F s x ∂(volume.restrict (Set.Ioc (0 : ℝ) t)))
            ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro x _; simp only
      rw [intervalIntegral.integral_of_le ht, ← MeasureTheory.integral_const_mul]
    have hRHS : (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1,
          Real.cos ((k:ℝ) * Real.pi * x) * g s x)
        = ∫ s, (∫ x, F s x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)))
            ∂(volume.restrict (Set.Ioc (0 : ℝ) t)) := by
      rw [intervalIntegral.integral_of_le ht]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro s _; simp only
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [hLHS, hRHS, hswap]
  rw [cosineCoeffs_eq_factor_mul_integral, hcore]
  rw [show (∫ s in (0 : ℝ)..t, cosineCoeffs (g s) k)
      = ∫ s in (0 : ℝ)..t, (if k = 0 then (1:ℝ) else 2)
          * ∫ x in (0 : ℝ)..1, Real.cos ((k:ℝ) * Real.pi * x) * g s x from by
    apply intervalIntegral.integral_congr; intro s _; simp only
    rw [cosineCoeffs_eq_factor_mul_integral]]
  rw [intervalIntegral.integral_const_mul]

/-! ## 5. `cosineCoeffs_integral_swap_ae_L1` — null-diagonal swap with an integrable
(time-singular) majorant, for the SINGULAR chemotaxis kernel.

The chemotaxis integrand `(s,x) ↦ S_grad(τ−s)(Q s) x` is NOT L∞-bounded near the
diagonal (`intervalConjugateKernelOperator_abs_le` gives a `(τ−s)^{−1/2}` blow-up),
but that blow-up is INTEGRABLE in `s` (`intervalIntegrable_sub_rpow_neg_half`).  So
the swap holds with a per-time integrable majorant `μs` in place of the L∞ bound:
product integrability via `Integrable.mul_prod` of `μs` (in `s`) and `|cos|` (in
`x`). -/
theorem cosineCoeffs_integral_swap_ae_L1 {t : ℝ} (ht : 0 ≤ t) (g : ℝ → ℝ → ℝ)
    (hmeas : Measurable (Function.uncurry g)) {μs : ℝ → ℝ}
    (hμs_int : IntegrableOn μs (Set.Ioc (0 : ℝ) t) volume)
    (hbnd : ∀ s x, |g s x| ≤ μs s) (k : ℕ) :
    cosineCoeffs (fun x => ∫ s in (0 : ℝ)..t, g s x) k
      = ∫ s in (0 : ℝ)..t, cosineCoeffs (g s) k := by
  set F : ℝ → ℝ → ℝ := fun s x => Real.cos ((k:ℝ) * Real.pi * x) * g s x with hF
  have hcos : Continuous (fun x : ℝ => Real.cos ((k:ℝ) * Real.pi * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id')
  have hFmeas : Measurable (Function.uncurry F) :=
    (hcos.measurable.comp measurable_snd).mul hmeas
  have hμs_nonneg : ∀ s, 0 ≤ μs s := fun s => le_trans (abs_nonneg (g s 0)) (hbnd s 0)
  have hcore : (∫ x in (0 : ℝ)..1,
        Real.cos ((k:ℝ) * Real.pi * x) * (∫ s in (0 : ℝ)..t, g s x))
      = ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1,
          Real.cos ((k:ℝ) * Real.pi * x) * g s x := by
    -- integrable majorant `μs(s)·|cos(kπx)|` on the product, via `mul_prod`.
    have hcos_int : IntegrableOn (fun x => |Real.cos ((k:ℝ) * Real.pi * x)|)
        (Set.Ioc (0 : ℝ) 1) volume :=
      (hcos.abs.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hmaj : Integrable (fun p : ℝ × ℝ => μs p.1 * |Real.cos ((k:ℝ) * Real.pi * p.2)|)
        ((volume.restrict (Set.Ioc (0 : ℝ) t)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
      Integrable.mul_prod hμs_int hcos_int
    have hint_prod : Integrable (Function.uncurry F)
        ((volume.restrict (Set.Ioc (0 : ℝ) t)).prod
          (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      refine ⟨hFmeas.aestronglyMeasurable, hmaj.2.mono ?_⟩
      refine Filter.Eventually.of_forall (fun p => ?_)
      rw [Real.norm_eq_abs, hF]; simp only [Function.uncurry, abs_mul]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμs_nonneg p.1), abs_abs]
      calc |Real.cos ((k:ℝ) * Real.pi * p.2)| * |g p.1 p.2|
          ≤ |Real.cos ((k:ℝ) * Real.pi * p.2)| * μs p.1 :=
            mul_le_mul_of_nonneg_left (hbnd p.1 p.2) (abs_nonneg _)
        _ = μs p.1 * |Real.cos ((k:ℝ) * Real.pi * p.2)| := mul_comm _ _
    have hswap := MeasureTheory.integral_integral_swap (f := F) hint_prod
    have hLHS : (∫ x in (0 : ℝ)..1,
          Real.cos ((k:ℝ) * Real.pi * x) * (∫ s in (0 : ℝ)..t, g s x))
        = ∫ x, (∫ s, F s x ∂(volume.restrict (Set.Ioc (0 : ℝ) t)))
            ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro x _; simp only
      rw [intervalIntegral.integral_of_le ht, ← MeasureTheory.integral_const_mul]
    have hRHS : (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1,
          Real.cos ((k:ℝ) * Real.pi * x) * g s x)
        = ∫ s, (∫ x, F s x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)))
            ∂(volume.restrict (Set.Ioc (0 : ℝ) t)) := by
      rw [intervalIntegral.integral_of_le ht]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro s _; simp only
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [hLHS, hRHS, hswap]
  rw [cosineCoeffs_eq_factor_mul_integral, hcore]
  rw [show (∫ s in (0 : ℝ)..t, cosineCoeffs (g s) k)
      = ∫ s in (0 : ℝ)..t, (if k = 0 then (1:ℝ) else 2)
          * ∫ x in (0 : ℝ)..1, Real.cos ((k:ℝ) * Real.pi * x) * g s x from by
    apply intervalIntegral.integral_congr; intro s _; simp only
    rw [cosineCoeffs_eq_factor_mul_integral]]
  rw [intervalIntegral.integral_const_mul]


end Chemotaxis.Paper2.IntervalChiNegHmdC

namespace Chemotaxis.Paper2.IntervalChiNegHmdC
section AxiomAudit
end AxiomAudit

end Chemotaxis.Paper2.IntervalChiNegHmdC
