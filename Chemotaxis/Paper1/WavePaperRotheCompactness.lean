/-
  Adaptive compactness for the whole-line paper Rothe orbit.

  The inner index is selected separately in each orbit, after the outer
  approximate fixed profile has been chosen.  This avoids the false inference
  from pointwise-in-profile orbit convergence to a family-uniform Rothe tail.
  The only analytic input left below is the whole-line Green-step closed graph.
-/
import Chemotaxis.Paper1.WaveRotheConcrete
import Chemotaxis.Paper1.WaveLocalUniformCubeApproximation
import Chemotaxis.Paper1.WaveUniformModulusTrap

open Chemotaxis.Paper1

open Filter Topology Set

noncomputable section

namespace Chemotaxis.Paper1







/-- Whole-line source-tail representation retained by the adaptive Green
closed graph. -/
def PaperGreenSourceTailData (c lam : ℝ) (U : ℝ → ℝ) : Prop :=
  ∃ R : ℝ → ℝ, ∃ B L : ℝ,
    Continuous R ∧ (∀ y, |R y| ≤ B) ∧ Tendsto R atBot (nhds L) ∧
      U = fun x => greenConv c lam R x


namespace PaperGreenRotheAdaptiveStepClosedGraphOnTrap

variable {p : CMParams} {c lam M κ : ℝ}
  {rotheSeq : (ℝ → ℝ) → ℕ → ℝ → ℝ}


end PaperGreenRotheAdaptiveStepClosedGraphOnTrap


section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
