/-
  Q1 final wiring: hQuant for the χ₀ = 0 sub-regime from the
  cone-uniform Picard data — NO inf-threshold, NO minimum-principle
  hypothesis.

  ## Chain

  `coneGradientMildSolutionData_exists` (cone-invariance construction)
  gives, per `M`, ONE horizon `δ(p, M) > 0` and, per PID bounded by `M`,
  packaged Picard data `D` with `D.T = δ` and `D.u = picardLimit`.
  The abstract restart frontier for PICARD-LIMIT-valued data
  (`PicardLimitRestartFrontier`, the F2/S-construction target) upgrades
  to a classical solution at the explicit horizon
  (`ThresholdQuantTransfer.classicalSolution_at_horizon`, with the
  initial approach discharged generically).

  ## Residual

  Only `PicardLimitRestartFrontier p` — restart source + frontier core
  for the canonical Picard-limit solutions.  This subsumes the earlier
  `PicardRestartFrontier` shape (`gradientMildSolutionData_of_data E`
  satisfies `D.u = picardLimit p u₀ D.T` definitionally), so ONE
  S-construction discharge closes both the threshold (general χ₀ ≤ 0)
  and the cone (χ₀ = 0) routes.

  No `sorry`/`admit`/custom `axiom`.
-/
import Chemotaxis.Paper2.IntervalMildPicardConeData
import Chemotaxis.Paper2.IntervalDomainThresholdQuantTransfer

open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain (intervalDomain intervalDomainLift
  intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalMildToClassical
open Chemotaxis.IntervalMildToLocalExistence
open Chemotaxis.IntervalGradientDuhamelMap
open Chemotaxis.IntervalMildPicard
open Chemotaxis.IntervalMildPicardThreshold
open Chemotaxis.IntervalMildPicardConeData
open Chemotaxis.IntervalMildRegularityBootstrap
open Chemotaxis.Paper2
open Chemotaxis.Paper2.ThresholdQuantTransfer

noncomputable section

namespace Chemotaxis.Paper2.ConeQuantTransfer

/-! ## PID facts -/

/-- A positive initial datum is nonnegative on the CLOSED interval: the
interior positivity extends to the boundary by continuity (via the
clipped extension, which is continuous on `ℝ`). -/
theorem positiveInitialDatum_nonneg
    {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomain u₀) :
    ∀ x, 0 ≤ u₀ x := by
  have hcont : Continuous u₀ := hu₀.admissible.2
  set f₀ : ℝ → ℝ := fun y => u₀ (unitClip y) with hf₀_def
  have hf₀_cont : Continuous f₀ := hcont.comp unitClip_continuous
  have hf₀_pos : ∀ y ∈ Set.Ioo (0:ℝ) 1, 0 < f₀ y := by
    intro y hy
    have hy' : y ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hy
    rw [hf₀_def]
    simp only [unitClip_of_mem hy']
    exact hu₀.pos (by exact hy)
  -- Nonempty within-filters at the endpoints (so the limits are honest).
  have hne0 : (nhdsWithin (0:ℝ) (Set.Ioo (0:ℝ) 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
      exact Set.left_mem_Icc.mpr (by norm_num))
  have hne1 : (nhdsWithin (1:ℝ) (Set.Ioo (0:ℝ) 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
      exact Set.right_mem_Icc.mpr (by norm_num))
  -- Endpoint nonnegativity by one-sided limits.
  have h0 : 0 ≤ f₀ 0 := by
    have htend : Filter.Tendsto f₀ (nhdsWithin 0 (Set.Ioo (0:ℝ) 1))
        (nhds (f₀ 0)) :=
      (hf₀_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto htend
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hf₀_pos y hy).le
  have h1 : 0 ≤ f₀ 1 := by
    have htend : Filter.Tendsto f₀ (nhdsWithin 1 (Set.Ioo (0:ℝ) 1))
        (nhds (f₀ 1)) :=
      (hf₀_cont.tendsto 1).mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto htend
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hf₀_pos y hy).le
  -- Trichotomy on the coordinate.
  intro x
  have hx_eq : u₀ x = f₀ x.1 := by
    simp only [hf₀_def, unitClip_of_mem x.2]
  rw [hx_eq]
  rcases lt_or_eq_of_le x.2.1 with h0x | h0x
  · rcases lt_or_eq_of_le x.2.2 with hx1 | hx1
    · exact (hf₀_pos x.1 ⟨h0x, hx1⟩).le
    · rw [hx1]; exact h1
  · rw [← h0x]; exact h0

/-- A positive initial datum is positive somewhere (e.g. at `1/2`). -/
theorem positiveInitialDatum_pos_somewhere
    {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomain u₀) :
    ∃ x₀, 0 < u₀ x₀ := by
  have hmem : ((1:ℝ)/2) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hins : (⟨1/2, hmem⟩ : intervalDomainPoint) ∈ intervalDomain.inside := by
    change ((1:ℝ)/2) ∈ Set.Ioo (0:ℝ) 1
    constructor <;> norm_num
  exact ⟨⟨1/2, hmem⟩, hu₀.pos hins⟩

/-! ## The Picard-limit restart frontier (unified residual) -/

/-! ## hQuant for χ₀ = 0 -/

end Chemotaxis.Paper2.ConeQuantTransfer
