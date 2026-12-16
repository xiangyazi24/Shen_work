/-
  Paper3 generic statement-target assembly.

  This file packages statement-layer branch-data bridges from `Statements`.
  It adds no analytic estimates.
-/
import Chemotaxis.Paper2.GlobalExistenceCriteria
import Chemotaxis.Paper3.PersistenceAndStabilityCriteria

open Chemotaxis.Paper2

namespace Chemotaxis.Paper3

noncomputable section

/-! ## Proposition 1.x targets -/











/-- Bridge Paper2 Theorem 1.3's global bounded branch to Paper3 Proposition
1.3. -/
theorem paper3_Proposition_1_3_of_Paper2_Theorem_1_3
    {D : BoundedDomainData} {p : CM2Params} {C : Paper2Constants p}
    (h13 : Paper2.Theorem_1_3 D p C) :
    Proposition_1_3 D p C := by
  intro ha hb hm hstrong u₀ hu₀
  have hm_pos : 0 < p.m := lt_of_lt_of_le zero_lt_one hm
  exact (h13 ha hb hm_pos hstrong).2 hm u₀ hu₀




/-- Bridge Paper2 Theorem 1.2's `m = 1` global bounded branch to Paper3
Proposition 1.4. -/
theorem paper3_Proposition_1_4_of_Paper2_Theorem_1_2
    {D : BoundedDomainData} {p : CM2Params}
    (h12 : Paper2.Theorem_1_2 D p) :
    Proposition_1_4 D p := by
  intro hm hβ hcase hχ u₀ hu₀
  have ha_nonneg : 0 ≤ p.a := by
    rcases hcase with hzero | hpos
    · simp [hzero.1]
    · exact hpos.1
  have hb_nonneg : 0 ≤ p.b := by
    rcases hcase with hzero | hpos
    · simp [hzero.2]
    · exact hpos.2.le
  exact (h12 ha_nonneg hb_nonneg hβ).2 hm hχ u₀ hu₀







/-! ## Theorem 2.1 persistence targets -/














/-! ## Theorem 2.2 stability-threshold target -/




/-! ## Compactness and regularization targets -/
















/-! ## Theorem 2.3--2.5 stability targets -/










/-! ## Mainline umbrella targets -/














end

end Chemotaxis.Paper3
