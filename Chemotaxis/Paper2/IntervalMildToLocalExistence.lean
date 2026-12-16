/-
  Chemotaxis/Paper2/IntervalMildToLocalExistence.lean

  Bridge from the Picard gradient-form mild solution package to the local
  existence wrappers in `IntervalDomainExistence`.

  The two Duhamel operators are not definitionally identical:
  * `IntervalGradientDuhamelMap.intervalGradientDuhamelMap` is the full
    gradient-divergence mild map with the chemotactic flux term.
  * `IntervalDomainExistence.intervalDuhamelOperator` is the older
    logistic-only helper operator used by `localExistence_of_fp_and_regularity`.

  The bridge below records the exact frontiers needed to identify them: the
  full Neumann semigroup must be identified with the older helper semigroup,
  the logistic Duhamel integrals must agree, and the chemotaxis contribution
  must vanish (for instance in the zero-sensitivity branch).
-/
import Chemotaxis.Paper2.IntervalMildToClassical
import Chemotaxis.PDE.Interval.IntervalSemigroupNeumann

open scoped Topology

namespace Chemotaxis.IntervalMildToLocalExistence

open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalDomainExistence
open Chemotaxis.IntervalGradientDuhamelMap
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalMildPicard
open Chemotaxis.IntervalMildToClassical
open Chemotaxis.IntervalMildRegularityBootstrap
open Chemotaxis.IntervalMildPicardRegularity
open Chemotaxis.IntervalSemigroupNeumann
open Chemotaxis.Paper2









/-- The remaining classical-side core after the restart-cosine bootstrap has
discharged positivity, chemical nonnegativity, the elliptic equation for the
resolver, and the Neumann boundary conditions.

This is intentionally smaller than a full `IsPaper2ClassicalSolution`: the two
fields here are exactly the pieces not supplied by `GradientMildSolutionData`
and the restart-cosine/half-step regularity chain. -/
structure GradientMildClassicalCoreData
    (p : CM2Params) {u0 : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u0) : Prop where
  hpde_u :
    ∀ t x, 0 < t → t < D.T → x ∈ intervalDomain.inside →
      intervalDomain.timeDeriv D.u t x =
        intervalDomain.laplacian (D.u t) x
          - p.χ₀ * intervalDomain.chemotaxisDiv p (D.u t)
              (mildChemicalConcentration p D.u t) x
          + D.u t x * (p.a - p.b * (D.u t x) ^ p.α)
  hclassicalRegularity :
    intervalDomainClassicalRegularity D.T D.u
      (mildChemicalConcentration p D.u)

/-- The remaining classical core after restart-cosine regularity has discharged
the mild solution's closed spatial `C²` and Neumann data.

Compared with `GradientMildClassicalCoreData`, this replaces the full
`intervalDomainClassicalRegularity` assumption by the smaller frontier from
`IntervalMildToClassical`. -/
structure GradientMildClassicalCriterionCoreData
    (p : CM2Params) {u0 : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u0) : Prop where
  hpde_u :
    ∀ t x, 0 < t → t < D.T → x ∈ intervalDomain.inside →
      intervalDomain.timeDeriv D.u t x =
        intervalDomain.laplacian (D.u t) x
          - p.χ₀ * intervalDomain.chemotaxisDiv p (D.u t)
              (mildChemicalConcentration p D.u t) x
          + D.u t x * (p.a - p.b * (D.u t x) ^ p.α)
  hregularityCriterion :
    GradientMildClassicalRegularityCriterionData p D



/-- Half-step restart variant of
`gradientMildClassicalCoreData_of_restartCosineRepresentations_and_frontierCore`. -/
theorem gradientMildClassicalCoreData_of_halfStepRestartData_and_criterionCore
    (p : CM2Params) {u0 : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u0)
    (R : GradientMildHalfStepRestartData D)
    (C : GradientMildClassicalCriterionCoreData p D) :
    GradientMildClassicalCoreData p D where
  hpde_u := C.hpde_u
  hclassicalRegularity :=
    mildSolution_classicalRegularity_of_halfStepRestartData_and_criterion
      p D R C.hregularityCriterion





/-- Assemble `RegularityBootstrap` from the half-step source regularity and
series-agreement package.  The elliptic and Neumann conjuncts are discharged
directly from the half-step closed-C²/Neumann bridge. -/
theorem regularityBootstrap_of_gradientMildSolutionData_of_halfStepRestartData
    (p : CM2Params) {u0 : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u0)
    (R : GradientMildHalfStepRestartData D)
    (hInitialApproach : ∀ ε, 0 < ε →
      ∃ δ > 0, ∀ t, 0 < t → t < δ →
        ∀ x : intervalDomainPoint,
          |intervalGradientDuhamelMap p u0 D.u t x - u0 x| < ε)
    (hclassical : IsPaper2ClassicalSolution intervalDomain p D.T D.u
      (mildChemicalConcentration p D.u)) :
    RegularityBootstrap p D.T u0 D.u := by
  let v : ℝ → intervalDomainPoint → ℝ := mildChemicalConcentration p D.u
  refine ⟨v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x ht0 htT
    exact mildSolution_strictlyPositive p D ht0 (le_of_lt htT) x
  · intro t x ht0 htT
    exact mildChemical_nonneg p D.hnonneg D.hcont ht0 (le_of_lt htT) x
  · simpa [v] using mildSolution_parabolicPDE p D hclassical
  · simpa [v] using
      mildChemical_ellipticPDE_of_gradientMildHalfStepRestartData p D R
  · simpa [v] using
      mildSolution_neumannBC_of_gradientMildHalfStepRestartData p D R
  · simpa [v] using mildSolution_classicalRegularity p D hclassical
  · exact mildSolution_initialTrace p D hInitialApproach






/-- Build the full classical-solution package from the half-step restart data,
using the half-step elliptic and Neumann bridges directly. -/
theorem isPaper2ClassicalSolution_of_gradientMildSolutionData_of_halfStepRestartData
    (p : CM2Params) {u0 : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u0)
    (R : GradientMildHalfStepRestartData D)
    (C : GradientMildClassicalCoreData p D) :
    IsPaper2ClassicalSolution intervalDomain p D.T D.u
      (mildChemicalConcentration p D.u) := by
  refine IsPaper2ClassicalSolution.of_components
    (D := intervalDomain) (p := p) (T := D.T)
    (u := D.u) (v := mildChemicalConcentration p D.u)
    D.hT C.hclassicalRegularity ?hpos ?hv_nonneg ?hpde_u ?hpde_v ?hneumann
  · intro t x ht0 htT
    exact mildSolution_strictlyPositive p D ht0 (le_of_lt htT) x
  · intro t x ht0 htT
    exact mildChemical_nonneg p D.hnonneg D.hcont ht0 (le_of_lt htT) x
  · exact C.hpde_u
  · exact mildChemical_ellipticPDE_of_gradientMildHalfStepRestartData p D R
  · exact mildSolution_neumannBC_of_gradientMildHalfStepRestartData p D R








/-- Half-step restart `RegularityBootstrap` using only the remaining classical
core instead of a full classical-solution hypothesis. -/
theorem regularityBootstrap_of_gradientMildSolutionData_of_halfStepRestartData_and_coreData
    (p : CM2Params) {u0 : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u0)
    (R : GradientMildHalfStepRestartData D)
    (hInitialApproach : ∀ ε, 0 < ε →
      ∃ δ > 0, ∀ t, 0 < t → t < δ →
        ∀ x : intervalDomainPoint,
          |intervalGradientDuhamelMap p u0 D.u t x - u0 x| < ε)
    (C : GradientMildClassicalCoreData p D) :
    RegularityBootstrap p D.T u0 D.u :=
  regularityBootstrap_of_gradientMildSolutionData_of_halfStepRestartData
    p D R hInitialApproach
      (isPaper2ClassicalSolution_of_gradientMildSolutionData_of_halfStepRestartData
        p D R C)




/-- Half-step restart `RegularityBootstrap` from the reduced frontier core. -/
theorem regularityBootstrap_of_gradientMildSolutionData_of_halfStepRestartData_and_criterionCore
    (p : CM2Params) {u0 : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u0)
    (R : GradientMildHalfStepRestartData D)
    (hInitialApproach : ∀ ε, 0 < ε →
      ∃ δ > 0, ∀ t, 0 < t → t < δ →
        ∀ x : intervalDomainPoint,
          |intervalGradientDuhamelMap p u0 D.u t x - u0 x| < ε)
    (C : GradientMildClassicalCriterionCoreData p D) :
    RegularityBootstrap p D.T u0 D.u :=
  regularityBootstrap_of_gradientMildSolutionData_of_halfStepRestartData_and_coreData
    p D R hInitialApproach
      (gradientMildClassicalCoreData_of_halfStepRestartData_and_criterionCore
        p D R C)





/-- Direct local existence from Picard gradient mild data, with restart-cosine
regularity produced from the half-step source and series package. -/
theorem localExistence_of_gradientMildSolutionData_of_halfStepRestartData
    (p : CM2Params) {u0 : intervalDomainPoint → ℝ}
    (hu0 : PositiveInitialDatum intervalDomain u0)
    (D : GradientMildSolutionData p u0)
    (R : GradientMildHalfStepRestartData D)
    (hInitialApproach : ∀ ε, 0 < ε →
      ∃ δ > 0, ∀ t, 0 < t → t < δ →
        ∀ x : intervalDomainPoint,
          |intervalGradientDuhamelMap p u0 D.u t x - u0 x| < ε)
    (hclassical : IsPaper2ClassicalSolution intervalDomain p D.T D.u
      (mildChemicalConcentration p D.u)) :
    ∃ Tmax > 0, ∃ u v : ℝ → intervalDomainPoint → ℝ,
      IsPaper2ClassicalSolution intervalDomain p Tmax u v ∧
      InitialTrace intervalDomain u0 u := by
  have hreg : RegularityBootstrap p D.T u0 D.u :=
    regularityBootstrap_of_gradientMildSolutionData_of_halfStepRestartData
      p D R hInitialApproach hclassical
  exact localExistence_of_regularityBootstrap p u0 hu0 D.hT hreg





/-- Direct local existence from half-step restart Picard gradient mild data using
only the remaining classical core. -/
theorem localExistence_of_gradientMildSolutionData_of_halfStepRestartData_and_coreData
    (p : CM2Params) {u0 : intervalDomainPoint → ℝ}
    (hu0 : PositiveInitialDatum intervalDomain u0)
    (D : GradientMildSolutionData p u0)
    (R : GradientMildHalfStepRestartData D)
    (hInitialApproach : ∀ ε, 0 < ε →
      ∃ δ > 0, ∀ t, 0 < t → t < δ →
        ∀ x : intervalDomainPoint,
          |intervalGradientDuhamelMap p u0 D.u t x - u0 x| < ε)
    (C : GradientMildClassicalCoreData p D) :
    ∃ Tmax > 0, ∃ u v : ℝ → intervalDomainPoint → ℝ,
      IsPaper2ClassicalSolution intervalDomain p Tmax u v ∧
      InitialTrace intervalDomain u0 u := by
  have hclassical :
      IsPaper2ClassicalSolution intervalDomain p D.T D.u
        (mildChemicalConcentration p D.u) :=
    isPaper2ClassicalSolution_of_gradientMildSolutionData_of_halfStepRestartData
      p D R C
  exact localExistence_of_gradientMildSolutionData_of_halfStepRestartData
    p hu0 D R hInitialApproach hclassical




/-- Direct local existence from half-step restart Picard gradient mild data using
only the reduced frontier core. -/
theorem localExistence_of_gradientMildSolutionData_of_halfStepRestartData_and_criterionCore
    (p : CM2Params) {u0 : intervalDomainPoint → ℝ}
    (hu0 : PositiveInitialDatum intervalDomain u0)
    (D : GradientMildSolutionData p u0)
    (R : GradientMildHalfStepRestartData D)
    (hInitialApproach : ∀ ε, 0 < ε →
      ∃ δ > 0, ∀ t, 0 < t → t < δ →
        ∀ x : intervalDomainPoint,
          |intervalGradientDuhamelMap p u0 D.u t x - u0 x| < ε)
    (C : GradientMildClassicalCriterionCoreData p D) :
    ∃ Tmax > 0, ∃ u v : ℝ → intervalDomainPoint → ℝ,
      IsPaper2ClassicalSolution intervalDomain p Tmax u v ∧
      InitialTrace intervalDomain u0 u :=
  localExistence_of_gradientMildSolutionData_of_halfStepRestartData_and_coreData
    p hu0 D R hInitialApproach
      (gradientMildClassicalCoreData_of_halfStepRestartData_and_criterionCore
        p D R C)








































/-! ### Instance-facing mild-to-local-existence wrappers -/
































end Chemotaxis.IntervalMildToLocalExistence
