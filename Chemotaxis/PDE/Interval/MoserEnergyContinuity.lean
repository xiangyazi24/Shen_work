import Chemotaxis.PDE.Interval.IntervalDomainAPrioriGlobal
import Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
import Chemotaxis.Paper2.IntervalDomainEnergyStep
import Chemotaxis.Paper2.IntervalDomainLemma21
import Chemotaxis.Paper2.IntervalDomainMoserClosure
import Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
import Chemotaxis.Paper2.IntervalDomainLpTimeLeibniz

/-!
# Energy continuity from classical solution joint continuity

This file proves `ContinuousOn (fun t => intervalDomain.integral (fun x => (u t x) ^ p)) S`
for `S ⊆ Ioo 0 T` from:
- Conjunct (9) of `intervalDomainClassicalRegularity`: joint continuity of
  `(t,x) ↦ intervalDomainLift (u t) x` on `Ioo 0 T ×ˢ Icc 0 1`
- Positivity: `u t x > 0` for interior times

The key Mathlib tool is `intervalIntegral.continuousWithinAt_of_dominated_interval`.
-/

open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
open scoped Interval

noncomputable section

namespace Chemotaxis.IntervalDomainExistence.MoserEnergyContinuity

local instance : TopologicalSpace intervalDomain.Point :=
  inferInstanceAs (TopologicalSpace intervalDomainPoint)










/-- Replace only the stored zero-time slice of a trajectory by the prescribed
initial datum.  Positive-time PDE/classical statements are unaffected. -/
def intervalDomainWithInitialSlice
    (u₀ : intervalDomain.Point → ℝ)
    (u : ℝ → intervalDomain.Point → ℝ) :
    ℝ → intervalDomain.Point → ℝ :=
  fun t x => if t = 0 then u₀ x else u t x






/-- Re-anchoring at `t = 0` preserves global interval-domain classical
solutions. -/
theorem intervalDomain_globalClassical_withInitialSlice
    {params : CM2Params}
    {u₀ : intervalDomain.Point → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomain params u v) :
    IsPaper2GlobalClassicalSolution intervalDomain params
      (intervalDomainWithInitialSlice u₀ u) v := by
  intro T hT
  exact
    (classicalSolutionLocalityUnderIooAgreement_intervalDomain params)
      hT (hglobal.classical hT) (by
        intro t ht0 _htT x
        have ht_ne : t ≠ 0 := ne_of_gt ht0
        simp [intervalDomainWithInitialSlice, ht_ne])


/-- Continuity of the concrete interval-domain lift on `[0,1]` from subtype
continuity.  The full zero extension need not be continuous on all of `ℝ`. -/
theorem intervalDomain_lift_continuousOn_Icc_of_continuous
    {f : intervalDomain.Point → ℝ} (hf : Continuous f) :
    ContinuousOn (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Set.Icc (0 : ℝ) 1).domRestrict (intervalDomainLift f) = f := by
    funext ⟨y, hy⟩
    simp only [Set.domRestrict_apply, intervalDomainLift]
    rw [dif_pos hy]
  rw [heq]
  exact hf

/-- For a bounded slice, the concrete interval-domain sup norm dominates every
pointwise absolute value. -/
theorem intervalDomain_abs_le_supNorm_of_bddAbove
    {f : intervalDomain.Point → ℝ}
    (hbdd : BddAbove (Set.range (fun x : intervalDomain.Point => |f x|))) :
    ∀ x : intervalDomain.Point, |f x| ≤ intervalDomain.supNorm f := by
  intro x
  change |f x| ≤ intervalDomainSupNorm f
  unfold intervalDomainSupNorm
  exact le_csSup hbdd ⟨x, rfl⟩

/-- If the concrete sup norm is strictly below `ε`, then every pointwise
absolute value is strictly below `ε`. -/
theorem intervalDomain_pointwise_abs_lt_of_supNorm_lt
    {f : intervalDomain.Point → ℝ} {ε : ℝ}
    (hbdd : BddAbove (Set.range (fun x : intervalDomain.Point => |f x|)))
    (hsup : intervalDomain.supNorm f < ε) :
    ∀ x : intervalDomain.Point, |f x| < ε := by
  intro x
  exact lt_of_le_of_lt
    (intervalDomain_abs_le_supNorm_of_bddAbove hbdd x) hsup

/-- If two slices are bounded in absolute value, so is their difference. -/
theorem bddAbove_abs_sub_of_bddAbove_abs
    {X : Type*} {f g : X → ℝ}
    (hf : BddAbove (Set.range (fun x : X => |f x|)))
    (hg : BddAbove (Set.range (fun x : X => |g x|))) :
    BddAbove (Set.range (fun x : X => |f x - g x|)) := by
  obtain ⟨Mf, hMf⟩ := hf
  obtain ⟨Mg, hMg⟩ := hg
  refine ⟨Mf + Mg, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hf_le : |f x| ≤ Mf := hMf ⟨x, rfl⟩
  have hg_le : |g x| ≤ Mg := hMg ⟨x, rfl⟩
  calc
    |f x - g x| ≤ |f x| + |g x| := abs_sub _ _
    _ ≤ Mf + Mg := add_le_add hf_le hg_le



















































































end Chemotaxis.IntervalDomainExistence.MoserEnergyContinuity

end
