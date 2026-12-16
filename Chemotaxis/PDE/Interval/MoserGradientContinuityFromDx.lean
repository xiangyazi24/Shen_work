import Chemotaxis.PDE.Interval.MoserDxJointContinuity
import Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
import Chemotaxis.Paper2.IntervalDomainEnergyStep
import Chemotaxis.Paper2.IntervalDomainLemma21
import Chemotaxis.Paper2.IntervalDomainMoserClosure
import Chemotaxis.PDE.Interval.IntervalDomainAPrioriGlobal
import Chemotaxis.PDE.Interval.MoserEnergyContinuity
import Chemotaxis.Paper2.GlobalExistenceCriteria
import Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Strict-window continuity of the interval-domain Moser gradient energy

This file upgrades the closed-slab joint continuity of `u` and `u_x` on
`(0,T) × [0,1]` to strict-window continuity of the Moser gradient energy.
-/

open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
open scoped Interval Topology

noncomputable section

namespace Chemotaxis.IntervalDomainExistence.MoserGradientIntegrability

local instance : TopologicalSpace intervalDomain.Point :=
  inferInstanceAs (TopologicalSpace intervalDomainPoint)

/-- If an integrand is jointly continuous on `[a,b] × [0,1]`, then its integral
over `[0,1]` is continuous in the parameter on `[a,b]`. -/
lemma continuousOn_intervalIntegral_zero_one_of_continuousOn_Icc_prod
    {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hFcont :
      ContinuousOn (Function.uncurry F)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun s => ∫ y in (0 : ℝ)..1, F s y) (Set.Icc a b) := by
  let I : Set ℝ := Set.Icc a b
  let K : Set (ℝ × ℝ) := I ×ˢ Set.Icc (0 : ℝ) 1
  have hKcompact : IsCompact K := by
    dsimp [K, I]
    exact isCompact_Icc.prod isCompact_Icc
  have hFcontI : ContinuousOn (Function.uncurry F) K := by
    simpa [K, I] using hFcont
  obtain ⟨B, hB⟩ := hKcompact.bddAbove_image hFcontI.norm
  set B' : ℝ := max B 0 with hB'def
  have hFbd : ∀ s ∈ I, ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖F s y‖ ≤ B' := by
    intro s hs y hy
    have hBy : ‖Function.uncurry F (s, y)‖ ≤ B :=
      hB (Set.mem_image_of_mem _ (Set.mem_prod.mpr ⟨hs, hy⟩))
    exact le_trans hBy (le_max_left _ _)
  have hslice_cont : ∀ s ∈ I, ContinuousOn (F s) (Set.Icc (0 : ℝ) 1) := by
    intro s hs
    have hmaps : Set.MapsTo (fun y : ℝ => ((s, y) : ℝ × ℝ))
        (Set.Icc (0 : ℝ) 1) K := by
      intro y hy
      exact Set.mem_prod.mpr ⟨hs, hy⟩
    have hpair_cont : ContinuousOn (fun y : ℝ => ((s, y) : ℝ × ℝ))
        (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.prodMk continuousOn_id
    have hcomp :
        ContinuousOn
          ((Function.uncurry F) ∘ fun y : ℝ => ((s, y) : ℝ × ℝ))
          (Set.Icc (0 : ℝ) 1) :=
      hFcontI.comp hpair_cont hmaps
    simpa [Function.comp_def, Function.uncurry] using hcomp
  have hcontI :
      ContinuousOn (fun s => ∫ y in (0 : ℝ)..1, F s y) I := by
    intro s₀ hs₀
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun _y : ℝ => B') ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs_cont_uIcc : ContinuousOn (F s) (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact hslice_cont s hs
      exact
        (hs_cont_uIcc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable
          measurableSet_uIoc
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine Filter.Eventually.of_forall (fun y hy => ?_)
      rw [Set.uIoc_of_le zero_le_one] at hy
      exact hFbd s hs y ⟨hy.1.le, hy.2⟩
    · refine Filter.Eventually.of_forall (fun y hy => ?_)
      rw [Set.uIoc_of_le zero_le_one] at hy
      have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
      have hparam_cont : ContinuousWithinAt (fun s => F s y) I s₀ := by
        have hmaps : Set.MapsTo (fun s : ℝ => ((s, y) : ℝ × ℝ))
            I K := by
          intro s hs
          exact Set.mem_prod.mpr ⟨hs, hyIcc⟩
        have hpair_cont : ContinuousOn (fun s : ℝ => ((s, y) : ℝ × ℝ)) I :=
          continuousOn_id.prodMk continuousOn_const
        have hcomp :
            ContinuousOn
              ((Function.uncurry F) ∘ fun s : ℝ => ((s, y) : ℝ × ℝ)) I :=
          hFcontI.comp hpair_cont hmaps
        simpa [Function.comp_def, Function.uncurry] using
          hcomp.continuousWithinAt hs₀
      exact hparam_cont
  simpa [I] using hcontI





end Chemotaxis.IntervalDomainExistence.MoserGradientIntegrability

end
