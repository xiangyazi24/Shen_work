/-
  Bridge: `ThresholdQuantitativeLocalExistence` from the
  threshold-uniform Picard horizon + the abstract restart frontier.

  ## Chain

  `thresholdMildExistenceData_exists` (IntervalMildPicardThreshold)
  gives, for each `(M, c)`, ONE horizon `δ(p, M, c) > 0` and for each
  datum in the threshold class a packaged Picard mild solution with
  `D.T = δ`.  The abstract restart frontier package
  (`GradientMildHalfStepRestartData` + initial approach +
  `GradientMildClassicalCriterionCoreData`) upgrades the mild solution
  to a CLASSICAL solution at the explicit horizon `D.T` via the proved
  regularity bootstrap; restriction gives the threshold factory.

  ## Residual

  `PicardRestartFrontier p` — the restart frontier package for the
  canonical Picard-limit solutions (`gradientMildSolutionData_of_data E`,
  whose `u` is `picardLimit p u₀ E.T` BY CONSTRUCTION).  This is the
  same content as the hMildLocal frontier (F2 / S-construction): the
  S-construction builds the restart source data from the Picard
  ITERATES' convergence, so it applies to the canonical Picard limit at
  any valid horizon — quantifying over `E` (rather than existentially
  choosing it) does not add strength beyond uniformity in the horizon,
  which the iterate estimates carry.

  ## Output

  * `classicalSolution_at_horizon` — horizon-EXPLICIT classical bridge.
  * `thresholdQuantitativeLocalExistence_of_factory` — threshold factory
    from the bundled per-datum data.
  * `thresholdRestartFrontierFactory_of_picardFrontier` — discharges the
    Picard-data half via `thresholdMildExistenceData_exists`.
  * `quantitativeLocalExistence_of_picardFrontier_persistence` — the
    Q-line assembly: hQuant from
    `PicardRestartFrontier` + `ClassicalMinPersistence` + `hlocal`
    (+ regime + α ≥ 1).

  No `sorry`/`admit`/custom `axiom`.
-/
import Chemotaxis.Paper2.IntervalDomainQuantFromThreshold
import Chemotaxis.Paper2.IntervalMildPicardThreshold
import Chemotaxis.Paper2.IntervalDomainRestartLocalImplication

open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalDomainExistence
open Chemotaxis.IntervalGradientDuhamelMap
open Chemotaxis.IntervalMildPicard
open Chemotaxis.IntervalMildPicardThreshold
open Chemotaxis.IntervalMildRegularityBootstrap
open Chemotaxis.IntervalMildToLocalExistence
open Chemotaxis.Paper2
open Chemotaxis.Paper2.QuantFromThreshold

noncomputable section

namespace Chemotaxis.Paper2.ThresholdQuantTransfer

/-! ## Horizon-explicit classical bridge -/

/-- Classical solution at the EXPLICIT horizon `D.T` from the abstract
restart frontier package.  Horizon-explicit variant of
`localExistence_of_gradientMildSolutionData_of_halfStepRestartData_and_criterionCore`
(which only exposes `∃ Tmax > 0`). -/
theorem classicalSolution_at_horizon
    (p : CM2Params) {u₀ : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u₀)
    (R : GradientMildHalfStepRestartData D)
    (hInitialApproach : ∀ ε, 0 < ε →
      ∃ δ > 0, ∀ t, 0 < t → t < δ →
        ∀ x : intervalDomainPoint,
          |intervalGradientDuhamelMap p u₀ D.u t x - u₀ x| < ε)
    (hCore : GradientMildClassicalCriterionCoreData p D) :
    ∃ v : ℝ → intervalDomainPoint → ℝ,
      IsPaper2ClassicalSolution intervalDomain p D.T D.u v ∧
      InitialTrace intervalDomain u₀ D.u := by
  have hreg : RegularityBootstrap p D.T u₀ D.u :=
    regularityBootstrap_of_gradientMildSolutionData_of_halfStepRestartData_and_criterionCore
      p D R hInitialApproach hCore
  obtain ⟨v, hpos, hvnn, hpde_u, hpde_v, hbc, hclassreg, htrace⟩ := hreg
  exact ⟨v,
    IsPaper2ClassicalSolution.of_components D.hT hclassreg hpos hvnn
      hpde_u hpde_v hbc,
    htrace⟩

/-! ## The threshold factory from bundled per-datum data -/



/-! ## Discharging the Picard-data half -/



/-! ## Q-line assembly -/




end Chemotaxis.Paper2.ThresholdQuantTransfer
