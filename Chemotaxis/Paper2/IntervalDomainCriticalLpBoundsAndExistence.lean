import Chemotaxis.Paper2.IntervalDomainTheorem12PositiveCriticalAllExponents
import Chemotaxis.Paper2.IntervalDomainMChiNonposGlobal
import Chemotaxis.Paper2.IntervalDomainMCriticalGlobalLpBootstrap
import Chemotaxis.Paper2.IntervalDomainMCriticalLinfBound
import Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBoundsAndExistence

/-!
# Paper 2 Lp headline assembly

This file joins the positive-sensitivity critical Lp bootstrap to the
nonpositive-sensitivity maximum-principle branch.  It also records the exact
slow-regime residual left after the critical branch is closed.

The legacy theorem statements are retained only behind their necessary
parameter guards.  In particular, the false `a > 0, b = 0` slice is not
reintroduced through an holds wrapper.
-/

open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2

noncomputable section

namespace Chemotaxis.Paper2.IntervalDomainCriticalLpBounds

open Chemotaxis.IntervalDomainExistence
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMChiNonposBound
open Chemotaxis.Paper2.IntervalDomainMChiNonposGlobal

/-- The critical branch of the legacy interval-domain Theorem 1.2, for both
sensitivity signs.  The positive sign is the Lp-bootstrap route; the
nonpositive sign is the maximum-principle route. -/
theorem Theorem_1_2_intervalDomain_critical_branch_of_logistic_guard
    (p : CM2Params) (hguard : p.a = 0 ∨ 0 < p.b) :
    1 ≤ p.β → p.m = 1 → p.χ₀ < chiBeta p →
    ∀ u₀ : intervalDomainPoint → ℝ,
      PaperPositiveInitialDatum intervalDomain u₀ →
        ∃ u v : ℝ → intervalDomainPoint → ℝ,
          IsPaper2GlobalClassicalSolution intervalDomain p u v ∧
          InitialTrace intervalDomain u₀ u ∧
          IsPaper2Bounded intervalDomain u := by
  intro hβ hm hthreshold u₀ hu₀
  by_cases hchi : 0 < p.χ₀
  · exact Theorem_1_2_intervalDomain_positive_critical_branch_of_logistic_guard
      p hguard hchi hβ hm hthreshold u₀ hu₀
  · have hchi' : p.χ₀ ≤ 0 := le_of_not_gt hchi
    have hu₀M : PaperPositiveInitialDatum intervalDomainM u₀ := by
      exact hu₀
    obtain ⟨u, v, hglobalM, htraceM, hboundedM⟩ :=
      globalSolution_chiNonpos_m_one p hguard hchi' hm u₀ hu₀M
    refine ⟨u, v, ?_, ?_, ?_⟩
    · intro T hT
      exact classicalSolution_intervalDomain_of_m_eq_one hm
        (hglobalM.classical hT)
    · exact htraceM
    · exact hboundedM




/-- Legacy slow-branch residual, kept separate from the corrected maximal
continuation formulation. -/
def IntervalDomainTheorem12SlowBranchCondition (p : CM2Params) : Prop :=
  0 < p.m → p.m < 1 →
    ∀ u₀ : intervalDomainPoint → ℝ,
      PaperPositiveInitialDatum intervalDomain u₀ →
        ∃ Tmax > 0, ∃ u v : ℝ → intervalDomainPoint → ℝ,
          IsPaper2ClassicalSolution intervalDomain p Tmax u v ∧
          InitialTrace intervalDomain u₀ u ∧
          IsPaper2BoundedBefore intervalDomain Tmax u

/-- Legacy Theorem 1.2 on its mathematically valid parameter slice.  Besides
the named slow residual, the guard is necessary because the unguarded legacy
statement is refuted when `a > 0` and `b = 0`. -/
theorem Theorem_1_2_intervalDomain_of_slowBranchCondition
    (p : CM2Params) (hguard : p.a = 0 ∨ 0 < p.b)
    (hslow : IntervalDomainTheorem12SlowBranchCondition p) :
    Theorem_1_2 intervalDomain p := by
  intro _ha _hb hβ
  constructor
  · exact hslow
  · exact Theorem_1_2_intervalDomain_critical_branch_of_logistic_guard
      p hguard hβ


end Chemotaxis.Paper2.IntervalDomainCriticalLpBounds

end
