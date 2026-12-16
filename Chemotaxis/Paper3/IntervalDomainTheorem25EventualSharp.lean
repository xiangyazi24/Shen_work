import Chemotaxis.Paper3.IntervalDomainMinimalSharpEntropy
import Chemotaxis.Paper3.IntervalDomainTheorem25Eventual

/-!
# Eventual Theorem 2.5 of Part III on the unit interval with the printed threshold

Part III, Theorem 2.5(i) uses the first nonzero Neumann eigenvalue `λ*` in the
third entry of `χ_β^{**,1}(u*)`; on the unit interval `λ* = π²`.
`intervalDomain_Theorem_2_5_EventualGlobalStabilityFormula` proves the theorem
with `λ*` replaced by `1`.  Here the sharp Poincaré inequality gives the
statement with `λ* = π²`, in the eventual form required by ERRATA E8; every
other hypothesis and the conclusion are those of the existing theorem.
-/

open Filter Topology Set

namespace Chemotaxis.Paper3

open Chemotaxis.IntervalDomain Chemotaxis.Paper2

noncomputable section

/-- The first minimal formula branch with the sharp third entry, at the
canonical eventual box constants, gives eventual exponential `C¹` convergence
of every bounded orbit with the equilibrium mass. -/
theorem intervalDomain_minimal1_eventualC1_sharp
    (p : CM2Params) (hN : p.N = 1)
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hbeta : 1 ≤ p.β) {uStar : ℝ} (huStar : 0 < uStar)
    (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiMinimal1Formula p (Real.pi ^ 2) uStar
      (intervalDomainMinimalEventualBoxConstants p uStar).1
      (intervalDomainMinimalEventualBoxConstants p uStar).2)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomain u uStar) :
    ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
      EventualExponentialC1ConvergenceWith intervalDomain
        intervalDomainSectorialStabilityNorms u v
          (minimalEquilibrium p uStar).1
          (minimalEquilibrium p uStar).2 C rate t₀ := by
  let eq := minimalEquilibrium p uStar
  let constants := intervalDomainMinimalEventualBoxConstants p uStar
  let uBar := constants.1
  let vLower := constants.2
  have heq : Paper3ConstantEquilibrium p eq.1 eq.2 := by
    simpa [eq] using paper3ConstantEquilibrium_minimal
      p ha0 hb0 uStar huStar
  have hhalf : p.χ₀ < chiBeta p / 2 :=
    hthreshold.trans_le
      ((chiMinimal1Formula_le_min_half_sqrt p (Real.pi ^ 2) uStar
        (intervalDomainMinimalEventualBoxConstants p uStar).1
        (intervalDomainMinimalEventualBoxConstants p uStar).2).trans
        (min_le_left _ _))
  have hchiBeta : p.χ₀ < chiBeta p :=
    chi_lt_chiBeta_of_lt_chiMinimal1Formula p hbeta hthreshold
  have hbox := intervalDomainMinimalEventualBoxConstants_spec
    p hm ha0 hb0 hbeta hchi hchiBeta huStar
  change IntervalDomainMinimalEventualBox p uStar uBar vLower at hbox
  rcases hbox with ⟨huBar, hvLower, hboxes⟩
  have hstable : LinearlyStable unitIntervalNeumannSpectrum p eq.1 eq.2 := by
    simpa [eq] using
      minimalEquilibrium_linearlyStable_of_chi_lt_paperCriticalSensitivity_neumann
        unitIntervalNeumannSpectrum p
        unitIntervalNeumannSpectrum_hasNeumannSpectrum huStar
        (hhalf.trans_le
          (chiBeta_half_le_paperCriticalSensitivity_minimal_unitInterval
            p hN hm hbeta huStar))
  obtain ⟨gap, _hgapPos, hgap⟩ :=
    unitIntervalLinearMassSpectralGap_of_linearlyStable p heq hstable
  obtain ⟨hupper, hfloor⟩ := hboxes u v huv hmass
  let sigma : ℝ := 7 / 8
  have hsigmaStrong : 3 / 4 < sigma := by
    norm_num [sigma]
  have hsigma1 : sigma < 1 := by
    norm_num [sigma]
  let witness := intervalDomainMassSupToStrongBasinEntry
    p hsigmaStrong hsigma1 hm ha0 hb0 heq hgap
  let delta : ℝ := Classical.choose witness
  have hdelta : 0 < delta := (Classical.choose_spec witness).1
  obtain ⟨tau, htauOne, hclose⟩ :=
    intervalDomain_minimal1_exists_late_supClose_sharp
      p hm hb0 heq huBar hvLower.le hchi
        (by (exact hthreshold))
          huv hmass hupper hfloor (T := (1 : ℝ)) hdelta
  have htau : 0 < tau := lt_of_lt_of_le zero_lt_one htauOne
  simpa [eq] using
    (intervalDomain_minimal_eventualC1_of_supCloseSlice_of_massGap
      p hm ha0 hb0 heq hgap huv hmass htau
        (by simpa [sigma, witness, delta] using hclose))

/-- First formula branch of eventual Theorem 2.5 on the concrete
one-dimensional `m = 1` minimal equation, with the sharp third entry
`2 √(μ π²) (1 + v̲₀)^β / (ν Γ_γ)`. -/
theorem
    intervalDomain_eventuallyGloballyExponentiallyStableMinimal_minimal1_sharp
    (p : CM2Params) (hN : p.N = 1)
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hbeta : 1 ≤ p.β) {uStar : ℝ} (huStar : 0 < uStar)
    (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiMinimal1Formula p (Real.pi ^ 2) uStar
      (intervalDomainMinimalEventualBoxConstants p uStar).1
      (intervalDomainMinimalEventualBoxConstants p uStar).2) :
    EventuallyGloballyExponentiallyStableMinimal intervalDomain p
      intervalDomainSectorialStabilityNorms
        (minimalEquilibrium p uStar).1
        (minimalEquilibrium p uStar).2 := by
  have hproduce : ∀ u v : ℝ → intervalDomainPoint → ℝ,
      PositiveGlobalBoundedSolution intervalDomain p u v →
      HasEquilibriumMassOnPositiveTimes intervalDomain u uStar →
      ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
        EventualExponentialC1ConvergenceWith intervalDomain
          intervalDomainSectorialStabilityNorms u v
            (minimalEquilibrium p uStar).1
            (minimalEquilibrium p uStar).2 C rate t₀ := by
    intro u v huv hmass
    exact intervalDomain_minimal1_eventualC1_sharp
      p hN hm ha0 hb0 hbeta huStar hchi hthreshold huv hmass
  refine ⟨?_, hproduce⟩
  intro u v huv hmass
  obtain ⟨C, hC, rate, hrate, t₀, ht₀, hbound⟩ :=
    hproduce u v huv hmass
  exact intervalDomain_uniformConvergesInSup_of_eventualExponentialC1
    hrate hbound

/-- **Part III, Theorem 2.5 (eventual form) on the unit interval, `m = 1`, with
the printed threshold.**  The first nonzero Neumann eigenvalue `λ* = π²` of the
unit interval enters the third entry of the first minimal threshold; the
explicit upper and lower constants are the canonical orbit-independent
producers at each equilibrium mass. -/
theorem intervalDomain_Theorem_2_5_EventualGlobalStabilityFormula_sharp
    (p : CM2Params) (hN : p.N = 1) :
    Theorem_2_5_EventualGlobalStabilityFormulaAt intervalDomain p
      intervalDomainSectorialStabilityNorms (Real.pi ^ 2)
      (fun uStar =>
        (intervalDomainMinimalEventualBoxConstants p uStar).1)
      (fun uStar =>
        (intervalDomainMinimalEventualBoxConstants p uStar).2) := by
  intro ha0 hb0 hm hbeta uStar huStar
  dsimp
  intro hcond
  rcases hcond with hcond | hcond
  · exact
      intervalDomain_eventuallyGloballyExponentiallyStableMinimal_minimal1_sharp
        p hN hm ha0 hb0 hbeta huStar hcond.1 hcond.2
  · exact
      intervalDomain_eventuallyGloballyExponentiallyStableMinimal_minimal2
        p hN hm ha0 hb0 hcond.1 hbeta huStar hcond.2.1 hcond.2.2

end

end Chemotaxis.Paper3
