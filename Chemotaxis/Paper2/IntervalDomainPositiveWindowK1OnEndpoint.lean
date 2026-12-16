import Chemotaxis.Paper2.IntervalDomainLimitSourceRepresentationOn
import Chemotaxis.Paper2.IntervalPicardLimitK1Weak
import Chemotaxis.PDE.Interval.IntervalSourceCoefficientTimeC1
import Chemotaxis.PDE.Interval.IntervalMildTimeDerivContinuity
import Chemotaxis.PDE.Interval.IntervalMildCriterionFromSpectral

open MeasureTheory Filter Topology Set
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalDomain (intervalDomainConstExtend)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalGradientDuhamelMap (intervalGradientDuhamelMap logisticLifted)
open Chemotaxis.IntervalMildPicardRegularity
  (logisticSourceFun logisticLifted_eq_logisticSourceFun_on_Icc
    cosineCoeffs_eq_factor_mul_integral cosineCoeffs_abs_le_of_continuous_bounded)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalPicardLimitRestartBdd (DuhamelSourceBddOn)
open Chemotaxis.IntervalPicardLimitBddConstruction (patchedSource)
open Chemotaxis.IntervalDuhamelSourceTimeC1On (DuhamelSourceTimeC1On)
open Chemotaxis.Paper2 (cosineCoeffs_congr_on_Icc)
open Chemotaxis.Paper2.PicardLimitK1 (slopeSlice sourceDerivSlice adottOf)

noncomputable section

namespace Chemotaxis.IntervalDomainPositiveWindowK1OnEndpoint

-- The compact dominated-convergence proof generates large continuity goals.
/-- A compact-parameter dominated-convergence lemma for cosine coefficients. -/
theorem cosineCoeffs_continuousOn_of_jointContinuousOn_Icc
    {f : ℝ → ℝ → ℝ} {c T : ℝ} (k : ℕ)
    (hf : ContinuousOn (Function.uncurry f)
      (Set.Icc c T ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun σ => cosineCoeffs (f σ) k) (Set.Icc c T) := by
  classical
  set I : Set ℝ := Set.Icc c T with hIdef
  set K : Set (ℝ × ℝ) := I ×ˢ Set.Icc (0 : ℝ) 1 with hKdef
  set F : ℝ → ℝ → ℝ :=
    fun σ x => Real.cos ((k : ℝ) * Real.pi * x) * f σ x with hFdef
  have hfK : ContinuousOn (Function.uncurry f) K := by
    simpa [hIdef, hKdef] using hf
  have hcos_cont :
      Continuous (fun x : ℝ => Real.cos ((k : ℝ) * Real.pi * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id')
  have hFcont : ContinuousOn (Function.uncurry F) K := by
    rw [hFdef]
    exact (hcos_cont.comp continuous_snd).continuousOn.mul hfK
  have hKcompact : IsCompact K := by
    rw [hKdef, hIdef]
    exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hKcompact.bddAbove_image hFcont.norm
  set B' := max B 0 with hB'def
  have hB'nn : 0 ≤ B' := le_max_right _ _
  have hFbd : ∀ σ ∈ I, ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖F σ x‖ ≤ B' := by
    intro σ hσ x hx
    have hmem : (σ, x) ∈ K := by
      rw [hKdef]
      exact Set.mem_prod.mpr ⟨hσ, hx⟩
    have : ‖Function.uncurry F (σ, x)‖ ≤ B :=
      hB (Set.mem_image_of_mem _ hmem)
    have hBle : B ≤ B' := by
      rw [hB'def]
      exact le_max_left _ _
    have hle : ‖Function.uncurry F (σ, x)‖ ≤ B' := le_trans this hBle
    simpa [Function.uncurry] using hle
  have hsec_cont :
      ∀ σ ∈ I, ContinuousOn (F σ) (Set.Icc (0 : ℝ) 1) := by
    intro σ hσ
    have hmaps : Set.MapsTo (fun x : ℝ => ((σ, x) : ℝ × ℝ))
        (Set.Icc (0 : ℝ) 1) K := by
      intro x hx
      rw [hKdef]
      exact Set.mem_prod.mpr ⟨hσ, hx⟩
    have hpair_cont : ContinuousOn (fun x : ℝ => ((σ, x) : ℝ × ℝ))
        (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.prodMk continuousOn_id
    have hcomp : ContinuousOn
        ((Function.uncurry F) ∘ fun x : ℝ => ((σ, x) : ℝ × ℝ))
        (Set.Icc (0 : ℝ) 1) :=
      hFcont.comp hpair_cont hmaps
    simpa [Function.comp_def, Function.uncurry] using hcomp
  intro σ₀ hσ₀
  have hint_cont :
      ContinuousWithinAt (fun σ => ∫ x in (0 : ℝ)..1, F σ x) I σ₀ := by
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun _ => B') ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hcont : ContinuousOn (F σ) (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact hsec_cont σ hσ
      exact (hcont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable
        measurableSet_uIoc
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      refine Filter.Eventually.of_forall (fun x hx => ?_)
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      exact hFbd σ hσ x ⟨hx.1.le, hx.2⟩
    · refine Filter.Eventually.of_forall (fun x hx => ?_)
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
      have hcwa : ContinuousWithinAt (fun σ => F σ x) I σ₀ := by
        have hmaps : Set.MapsTo (fun σ : ℝ => ((σ, x) : ℝ × ℝ)) I K := by
          intro σ hσ
          rw [hKdef]
          exact Set.mem_prod.mpr ⟨hσ, hxIcc⟩
        have hpair_cont : ContinuousOn (fun σ : ℝ => ((σ, x) : ℝ × ℝ)) I :=
          continuousOn_id.prodMk continuousOn_const
        have hcomp : ContinuousOn
            ((Function.uncurry F) ∘ fun σ : ℝ => ((σ, x) : ℝ × ℝ)) I :=
          hFcont.comp hpair_cont hmaps
        simpa [Function.comp_def, Function.uncurry] using
          hcomp.continuousWithinAt hσ₀
      exact hcwa
  have hadeq : ∀ σ, cosineCoeffs (f σ) k =
      (if k = 0 then (1 : ℝ) else 2) * ∫ x in (0 : ℝ)..1, F σ x := by
    intro σ
    rw [hFdef, cosineCoeffs_eq_factor_mul_integral]
  have hfun : (fun σ => cosineCoeffs (f σ) k) =
      fun σ => (if k = 0 then (1 : ℝ) else 2) *
        ∫ x in (0 : ℝ)..1, F σ x := funext hadeq
  rw [hfun]
  exact hint_cont.const_mul _










end Chemotaxis.IntervalDomainPositiveWindowK1OnEndpoint
