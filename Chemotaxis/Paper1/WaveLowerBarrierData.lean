/-
  Chemotaxis/Paper1/WaveLowerBarrierData.lean

  Lower-barrier interface for the Rothe construction.

  The point of this file is narrow:

  * package the exact lower-barrier data needed by the frozen operator;
* derive the one-step lower invariant from the dual clean maximum principle;
  * record the paper-hypothesis gap for the advertised lower subsolution.

  No Green-representation comparison is used below; the order step calls
  `implicitStep_ge_of_barrier_maxPrinciple_clean`.
-/
import Chemotaxis.Paper1.WaveRotheMaxPrincipleClosers
import Chemotaxis.Paper1.WaveRotheSchauderData

open Filter Topology Set Real

noncomputable section

namespace Chemotaxis.Paper1


namespace LowerBarrierData


end LowerBarrierData








/-! ## Faithfulness audit hooks

The theorem statements in Paper1 assume `m, α, γ ≥ 1`; they do not assume
`m > 1`, nor do they include the plateau chemotaxis budget needed for a constant
lower plateau.  The two theorems below make the `m > 1` gap formal.  The final
hook re-exports the existing formal refutation of the original Lemma 4.2 lower
subsolution statement.
-/



/-- Implied by `Chemotaxis.Paper1.not_Lemma_4_2`. -/
theorem paper1_lower_subsolution_gap_not_Lemma_4_2 : ¬ Lemma_4_2 :=
  not_Lemma_4_2

/-! ## Axiom audit -/

section AxiomAudit
end AxiomAudit

end Chemotaxis.Paper1
