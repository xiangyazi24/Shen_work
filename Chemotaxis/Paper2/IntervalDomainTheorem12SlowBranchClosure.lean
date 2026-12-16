import Chemotaxis.Paper2.IntervalDomainCriticalLpBoundsAndExistence
import Chemotaxis.Paper2.IntervalDomainMTheorem12GlobalBoundsAndExistence

/-!
# Paper 2, Theorem 1.2: honest slow-branch closure

The legacy `intervalDomain` statement asks only for one bounded short-time
solution.  That conclusion follows directly from the positive-cone Picard
construction: its fixed point stays in a uniform pointwise ball on the whole
constructed lifespan.  No slow-diffusion energy estimate is needed for this
weak legacy residual.

The paper-faithful general-`m` model is `intervalDomainM`.  Its corrected
maximal-continuation statement is stronger: every finite or global carrier is
bounded.  That result uses the genuinely slow-specific finite-exponent descent
and restarted `Lp`-to-`Linf` estimate already proved in
`IntervalDomainMSlowLpBound` and `IntervalDomainMSlowLinfBound`.  It does not
assert that a slow carrier is global, because for `0 < m < 1` an upper bound
alone does not exclude collapse of the positive floor at a finite endpoint.
-/

open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2

noncomputable section

namespace Chemotaxis.Paper2.IntervalDomainTheorem12SlowBranchClosure

open Chemotaxis.IntervalConjugatePicard
open Chemotaxis.Paper2.IntervalDomainCriticalLpBounds
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMTheorem12GlobalBounds

private theorem intervalDomain_boundedBefore_of_pointwise_uniform_bound
    {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hpoint : ∃ M, ∀ t, 0 < t → t < T →
      ∀ x : intervalDomainPoint, |u t x| ≤ M) :
    IsPaper2BoundedBefore intervalDomain T u := by
  obtain ⟨M, hM⟩ := hpoint
  refine ⟨M, ?_⟩
  intro t ht0 htT
  have hM_nonneg : 0 ≤ M := by
    let x0 : intervalDomainPoint := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    exact (abs_nonneg (u t x0)).trans (hM t ht0 htT x0)
  change intervalDomainSupNorm (u t) ≤ M
  unfold intervalDomainSupNorm
  exact Real.sSup_le
    (fun _ hy => by obtain ⟨x, rfl⟩ := hy; exact hM t ht0 htT x)
    hM_nonneg


/-- The positive-cone local fixed point is uniformly bounded on its complete
constructed lifespan.  This is stronger than bare local existence and is
independent of the slow/critical parameter split. -/
theorem intervalDomain_localExistence_bounded_allExponents
    (p : CM2Params) :
    ∀ u0 : intervalDomainPoint → ℝ,
      PaperPositiveInitialDatum intervalDomain u0 →
        ∃ T > 0, ∃ u v : ℝ → intervalDomainPoint → ℝ,
          IsPaper2ClassicalSolution intervalDomain p T u v ∧
          InitialTrace intervalDomain u0 u ∧
          IsPaper2BoundedBefore intervalDomain T u := by
  intro u0 hu0
  obtain ⟨D, _⟩ := conjugateMildExistenceFloorData_exists p hu0
  let S : ConjugateMildSolutionData p u0 :=
    conjugateMildSolutionData_of_floorData D
  obtain ⟨v, hsol, htrace⟩ :=
    intervalDomain_classicalSolution_of_floorData_allExponents p hu0 D
  refine ⟨D.T, D.hT, S.u, v, hsol, htrace, ?_⟩
  exact intervalDomain_boundedBefore_of_pointwise_uniform_bound
    ⟨S.M, fun t ht0 htT x => S.hbound t ht0 htT.le x⟩

/-- The exact residual used by the legacy slow-branch wrapper is
holds.  Its weakness is intentional: it asks only for one bounded
local Picard trajectory, not boundedness of a maximal continuation. -/
theorem slowBranchCondition_for_all_parameters
    (p : CM2Params) :
    IntervalDomainTheorem12SlowBranchCondition p := by
  intro _hm_pos _hm_lt u0 hu0
  exact intervalDomain_localExistence_bounded_allExponents p u0 hu0

/-- Closure of the repository's legacy `intervalDomain` Theorem 1.2 on its
necessary parameter slice.  The slow half is the weak local statement above;
the critical half is the already proved holds branch. -/
theorem Theorem_1_2_intervalDomain_of_logistic_guard
    (p : CM2Params) (hguard : p.a = 0 ∨ 0 < p.b) :
    Theorem_1_2 intervalDomain p :=
  Theorem_1_2_intervalDomain_of_slowBranchCondition
    p hguard (slowBranchCondition_for_all_parameters p)



/-- Fully assembled corrected Theorem 1.2 on the paper-faithful general-`m`
interval model.
Implied by
`Chemotaxis.Paper2.IntervalDomainMTheorem12GlobalBounds.correctedTheorem12_intervalDomainM` .
-/
theorem correctedTheorem12_intervalDomainM_model
    (p : CM2Params) :
    CorrectedTheorem_1_2 intervalDomainM p :=
  correctedTheorem12_intervalDomainM p


end Chemotaxis.Paper2.IntervalDomainTheorem12SlowBranchClosure

end
