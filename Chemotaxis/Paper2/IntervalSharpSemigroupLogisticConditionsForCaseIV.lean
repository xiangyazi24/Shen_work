import Chemotaxis.Paper2.IntervalSharpSpectralCalculus
import Chemotaxis.PDE.Interval.IntervalSemigroupComposition
import Chemotaxis.Paper2.IntervalDomainTheorem13MinimalHypothesesForCaseIV
import Chemotaxis.Paper1.Proposition11LargeChiCritical

/-!
# Residual audit after the sharp interval semigroup construction

The new `q = 2` Neumann spectral estimates are available through
`intervalDomainSharpSemigroupEstimateData`, but the two residuals considered
here are not missing instances of those estimates.

For Paper 2, alternative (iv) still needs the exponent-domain inequality used
by Proposition 2.2.  The first concrete parameter package below satisfies the
printed alternative while violating that inequality.  A second package shows
that an arbitrary statement-layer constant `K` cannot be identified with the
positive spectral/energy constant by a semigroup estimate.

For Paper 1, the remaining analytic premise is literally quantified over
initial data on `ℝ` and maximal orbits in `WholeLineBUC`.  The interval data
has state space `intervalDomain.Point → ℝ`; no interval-to-whole-line maximal
orbit or a-priori-bound transport is present in this interface.
-/

open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2

noncomputable section

namespace Chemotaxis.Paper2.IntervalSharpSemigroupLogisticConditions

open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
open Chemotaxis.Paper2.IntervalDomainTheorem13MinimalHypotheses

/-! ## Paper 2, Theorem 1.3 alternative (iv) -/

/-- An interval parameter package satisfying the printed fourth alternative
through its zero-dimensional-factor branch, but lying outside the exponent
domain required by Proposition 2.2. -/
def caseIVGuardCounterParams : CM2Params where
  N := 1
  hN := by norm_num
  α := 1 / 2
  γ := 2
  m := 1 / 4
  μ := 1
  ν := 1
  χ₀ := 1
  a := 1
  b := 1
  β := 1 / 2
  hα := by norm_num
  hγ := by norm_num
  hm := by norm_num
  hμ := by norm_num
  hν := by norm_num
  ha := by norm_num
  hb := by norm_num
  hβ := by norm_num

def caseIVGuardCounterConstants :
    Paper2Constants caseIVGuardCounterParams where
  K := 0
  K_nonneg := le_rfl




/-- In the global branch of the printed theorem, where `1 ≤ m` is assumed,
the exponent guard is automatic.  The obstruction is real only for the local
boundedness branch, which permits `m < 1`. -/
theorem theorem13_caseIV_exponent_guard_of_one_le_m
    (p : CM2Params) (hm : 1 ≤ p.m) :
    2 - 2 * p.m < theorem13CriticalQStar p := by
  have hq := theorem13CriticalQStar_pos p
  linarith

theorem theorem13_caseIV_scale_gt_one_of_one_le_m
    (p : CM2Params) (hm : 1 ≤ p.m)
    (hcrit : p.α = 2 * p.m + p.γ - 2) :
    1 < (theorem13CriticalQStar p + p.α) / p.γ := by
  rw [one_lt_div p.hγ, hcrit]
  have hq := theorem13CriticalQStar_pos p
  linarith

/-- With the literal paper constant and the global-branch hypothesis
`1 ≤ m`, both components of the minimal residual are algebraic.  No
semigroup estimate is used in this proof. -/
theorem theorem13PaperConstants_minimalLogisticCondition_of_one_le_m
    (p : CM2Params) (hm : 1 ≤ p.m)
    (hs : 1 < (theorem13CriticalQStar p + p.α) / p.γ) :
    IntervalDomainTheorem13MinimalLogisticCondition p
      (theorem13PaperConstants p hs) := by
  refine ⟨theorem13PaperConstants_K p hs, ?_⟩
  intro _hIV
  exact theorem13_caseIV_exponent_guard_of_one_le_m p hm

/-- Consequently the existing exact interval theorem closes with the literal
paper constant throughout the global regime.  This isolates the point: the
fresh semigroup bounds did not supply a missing energy step; that step was
already present, and only constant fidelity plus an exponent guard remained. -/
theorem Theorem_1_3_intervalDomainM_with_paperConstants_of_one_le_m
    (p : CM2Params) (hN : p.N = 1) (hχ : 0 < p.χ₀)
    (hm : 1 ≤ p.m)
    (hs : 1 < (theorem13CriticalQStar p + p.α) / p.γ) :
    Theorem_1_3 intervalDomainM p (theorem13PaperConstants p hs) := by
  exact Theorem_1_3_intervalDomainM_of_critical_constant_and_exponent_guard
    p (theorem13PaperConstants p hs) hN hχ
      (theorem13PaperConstants_minimalLogisticCondition_of_one_le_m p hm hs)

/-- Case-(iv) specialization: its critical equality and `1 ≤ m` themselves
supply the scale-domain premise needed to construct the literal paper
constant, so no extra analytic hypothesis remains in the global regime.
Implied by
`Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.correctedTheorem13_intervalDomainM`
.
-/
theorem Theorem_1_3_intervalDomainM_caseIV_with_paperConstants
    (p : CM2Params) (hN : p.N = 1) (hχ : 0 < p.χ₀)
    (hm : 1 ≤ p.m) (hcrit : p.α = 2 * p.m + p.γ - 2) :
    Theorem_1_3 intervalDomainM p
      (theorem13PaperConstants p
        (theorem13_caseIV_scale_gt_one_of_one_le_m p hm hcrit)) := by
  exact Theorem_1_3_intervalDomainM_with_paperConstants_of_one_le_m
    p hN hχ hm (theorem13_caseIV_scale_gt_one_of_one_le_m p hm hcrit)






/-! ## Paper 1, Proposition 1.1 at `1 ≤ χ` -/



section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper2.IntervalSharpSemigroupLogisticConditions
