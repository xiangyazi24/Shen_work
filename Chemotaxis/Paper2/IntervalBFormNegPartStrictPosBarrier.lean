import Chemotaxis.Paper2.IntervalBFormPositiveDatumNegPartCriterion
import Chemotaxis.PDE.Interval.IntervalSemigroupConeAtoms

open Filter Topology Set

open Chemotaxis.IntervalDomain
  (intervalDomain intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalConjugatePicard (conjugatePicardLimit)
open Chemotaxis.IntervalMildToClassical
  (mildChemicalConcentration)
open Chemotaxis.IntervalNeumannFullKernel
  (intervalFullSemigroupOperator)
open Chemotaxis.IntervalMildPicardThreshold
  (unitClip unitClip_continuous unitClip_of_mem)
open Chemotaxis.Paper2

noncomputable section

namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart


/-- Strict positivity of the full Neumann heat semigroup for nonnegative data
that is positive somewhere on `[0,1]`.  This exposes the kernel-positivity
route (`heatKernel_pos` inside `IntervalSemigroupConeAtoms`) in the shape needed
by the lower-barrier argument. -/
theorem intervalFullSemigroupOperator_pos_of_nonneg_nonzero
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hf_nonneg : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f y)
    (hf_pos_somewhere : ∃ y₀ ∈ Set.Icc (0 : ℝ) 1, 0 < f y₀)
    (x : ℝ) :
    0 < intervalFullSemigroupOperator t f x := by
  rcases hf_pos_somewhere with ⟨y₀, hy₀, hy₀_pos⟩
  exact Chemotaxis.IntervalSemigroupConeAtoms.intervalFullSemigroupOperator_pos
    ht hf_cont hf_nonneg hy₀ hy₀_pos x


theorem positiveInitialDatum_intervalDomainLift_nonneg
    {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomain u₀) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ intervalDomainLift u₀ y := by
  have hcont : Continuous u₀ := hu₀.admissible.2
  set f₀ : ℝ → ℝ := fun y => u₀ (unitClip y) with hf₀_def
  have hf₀_cont : Continuous f₀ := hcont.comp unitClip_continuous
  have hf₀_pos : ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 < f₀ y := by
    intro y hy
    have hy' : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
    rw [hf₀_def]
    simp only [unitClip_of_mem hy']
    exact hu₀.pos hy
  have hne0 : (nhdsWithin (0 : ℝ) (Set.Ioo (0 : ℝ) 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact Set.left_mem_Icc.mpr (by norm_num))
  have hne1 : (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact Set.right_mem_Icc.mpr (by norm_num))
  have h0 : 0 ≤ f₀ 0 := by
    have htend : Filter.Tendsto f₀ (nhdsWithin 0 (Set.Ioo (0 : ℝ) 1))
        (nhds (f₀ 0)) :=
      (hf₀_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto htend
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hf₀_pos y hy).le
  have h1 : 0 ≤ f₀ 1 := by
    have htend : Filter.Tendsto f₀ (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1))
        (nhds (f₀ 1)) :=
      (hf₀_cont.tendsto 1).mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto htend
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hf₀_pos y hy).le
  intro y hy
  have hLift_eq : intervalDomainLift u₀ y = f₀ y := by
    simp only [intervalDomainLift, dif_pos hy, hf₀_def, unitClip_of_mem hy]
  rw [hLift_eq]
  rcases lt_or_eq_of_le hy.1 with h0y | h0y
  · rcases lt_or_eq_of_le hy.2 with hy1 | hy1
    · exact (hf₀_pos y ⟨h0y, hy1⟩).le
    · rw [hy1]
      exact h1
  · rw [← h0y]
    exact h0






end Chemotaxis.Paper2.BFormPositiveDatumNegPart
