import Chemotaxis.Paper3.IntervalDomainMMinimalSharpEntropy

/-!
# General-`m` eventual Theorem 2.5 of Part III with the sharp entropy threshold

`intervalDomainM_Theorem_2_5_EventualGlobalStabilityFormula` proves the eventual
form of Part III, Theorem 2.5 on the faithful `u^m`-flux interval domain
(`1 ≤ m < 2`) with the entropy threshold `chiMinimal1EntropyThresholdM`, whose
Poincaré constant is `1`.  Here the sharp Poincaré inequality gives the same
theorem with the first nonzero Neumann eigenvalue `λ* = π²` in the entropy
threshold, `chiMinimal1EntropyThresholdMAt p (π²) …`; every other hypothesis
and the conclusion are those of the existing theorem.
-/

open Filter MeasureTheory Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.PDE.SectorialOperator

namespace Chemotaxis.Paper3

noncomputable section

/-- First minimal branch of eventual Theorem 2.5 on the general-`m` unit
interval (`1 ≤ m < 2`, `χ₀ > 0`, `a = b = 0`) with the sharp entropy
threshold. -/
theorem intervalDomainM_eventuallyGloballyExponentiallyStableMinimal_minimal1M_sharp
    (p : CM2Params) (hN : p.N = 1)
    (hm : 1 ≤ p.m ∧ p.m < 2) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hbeta : 1 ≤ p.β) {uStar : ℝ} (huStar : 0 < uStar)
    (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiMinimal1FormulaMAt p (Real.pi ^ 2) uStar
      (intervalDomainMMinimalEventualBoxConstants p uStar).1
      (intervalDomainMMinimalEventualBoxConstants p uStar).2) :
    EventuallyGloballyExponentiallyStableMinimal intervalDomainM p
      intervalDomainMSectorialStabilityNorms
        (minimalEquilibrium p uStar).1
        (minimalEquilibrium p uStar).2 := by
  have _ := hN
  let eq := minimalEquilibrium p uStar
  let uBar := (intervalDomainMMinimalEventualBoxConstants p uStar).1
  let vLower := (intervalDomainMMinimalEventualBoxConstants p uStar).2
  have heq : Paper3ConstantEquilibrium p eq.1 eq.2 := by
    simpa [eq] using paper3ConstantEquilibrium_minimal p ha0 hb0 uStar huStar
  have hstable : LinearlyStable unitIntervalNeumannSpectrum p eq.1 eq.2 := by
    have hcrit : p.χ₀ <
        paperCriticalSensitivity unitIntervalNeumannSpectrum p
          (minimalEquilibrium p uStar).1
          (minimalEquilibrium p uStar).2 :=
      lt_of_lt_of_le
        (lt_of_lt_of_le hthreshold (min_le_left _ _))
        (paperCriticalSensitivity_minimalEquilibrium_ge_firstNonzero_lower
          unitIntervalNeumannSpectrum p
          unitIntervalNeumannSpectrum_hasNeumannSpectrum huStar)
    simpa [eq] using
      minimalEquilibrium_linearlyStable_of_chi_lt_paperCriticalSensitivity_neumann
        unitIntervalNeumannSpectrum p
        unitIntervalNeumannSpectrum_hasNeumannSpectrum huStar hcrit
  obtain ⟨gap, _hgapPos, hgap⟩ :=
    unitIntervalLinearMassSpectralGap_of_linearlyStable p heq hstable
  have hχent : p.χ₀ < chiMinimal1EntropyThresholdMAt p (Real.pi ^ 2) uStar uBar vLower :=
    lt_of_lt_of_le hthreshold (min_le_right _ _)
  have hbox := intervalDomainMMinimalEventualBoxConstants_spec
    p hm ha0 hb0 hbeta hchi huStar
  change IntervalDomainMMinimalEventualBox p uStar uBar vLower at hbox
  obtain ⟨huBar, hvLower, hboxes⟩ := hbox
  have hproduce : ∀ u v : ℝ → intervalDomainPoint → ℝ,
      PositiveGlobalBoundedSolution intervalDomainM p u v →
      HasEquilibriumMassOnPositiveTimes intervalDomainM u eq.1 →
      ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
        EventualExponentialC1ConvergenceWith
          intervalDomainM intervalDomainMSectorialStabilityNorms
            u v eq.1 eq.2 C rate t₀ := by
    intro u v huv hmass
    obtain ⟨hupper, hfloor⟩ := hboxes u v huv hmass
    refine intervalDomainM_minimal_eventualC1_of_lateSupClose_of_massGap
      p ha0 hb0 heq hgap huv hmass ?_
    intro eps heps
    exact intervalDomainM_minimal1_exists_late_supClose_sharp
      p hm.1 hb0 heq huBar hvLower.le hchi hχent huv hmass hupper hfloor
        (T := (1 : ℝ)) heps
  refine ⟨?_, hproduce⟩
  intro u v huv hmass
  obtain ⟨C, hC, rate, hrate, t₀, ht₀, hbound⟩ := hproduce u v huv hmass
  exact intervalDomainM_uniformConvergesInSup_of_eventualExponentialC1
    hrate hbound

/-- **Part III, Theorem 2.5 (eventual form) on the general-`m` unit interval
(`1 ≤ m < 2`) with the sharp entropy threshold.**  Either minimal disjunct of
the full formula condition, the first one with the first nonzero Neumann
eigenvalue `λ* = π²` of the unit interval, yields mass-constrained global sup
convergence together with orbitwise eventual exponential `C¹` convergence. -/
theorem intervalDomainM_Theorem_2_5_EventualGlobalStabilityFormula_sharp
    (p : CM2Params) (hN : p.N = 1)
    (hm : 1 ≤ p.m ∧ p.m < 2) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hbeta : 1 ≤ p.β) {uStar : ℝ} (huStar : 0 < uStar)
    (hcond : MinimalGlobalStabilityFormulaConditionFullMAt p (Real.pi ^ 2) uStar
      (intervalDomainMMinimalEventualBoxConstants p uStar).1
      (intervalDomainMMinimalEventualBoxConstants p uStar).2) :
    EventuallyGloballyExponentiallyStableMinimal intervalDomainM p
      intervalDomainMSectorialStabilityNorms
        (minimalEquilibrium p uStar).1
        (minimalEquilibrium p uStar).2 := by
  rcases hcond with hcond | hcond
  · exact intervalDomainM_eventuallyGloballyExponentiallyStableMinimal_minimal1M_sharp
      p hN hm ha0 hb0 hbeta huStar hcond.1 hcond.2
  · exact intervalDomainM_Theorem_2_5_minimal2_EventualGlobalStabilityFormula
      p hN hm ha0 hb0 hbeta huStar hcond

end

end Chemotaxis.Paper3
