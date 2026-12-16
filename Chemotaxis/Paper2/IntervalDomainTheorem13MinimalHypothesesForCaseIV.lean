import Chemotaxis.Paper2.IntervalDomainTheorem12SlowBranchClosure
import Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBoundsAndExistence
import Chemotaxis.Paper2.IntervalDomainLemma41
import Chemotaxis.Paper2.IntervalDomainTheorem13
import Chemotaxis.Paper2.IntervalDomainRestartedLpToSupBounds
import Chemotaxis.PDE.Interval.IntervalDomainExistence

/-!
# Paper 2, Theorem 1.3: minimal honest residual

The legacy frontier bundle in `IntervalDomainTheorem13` is not a sound final
interface.  In particular, its `globalExtension` field is false: a pair of
total functions may solve the PDE before one finite horizon and be changed
arbitrarily afterwards.  Canonical maximal continuation must be constructed
instead.

All four finite-horizon strong-logistic energy estimates, the slow/critical
finite-power seeds, the restarted `Lp`-to-`Linf` endpoint, local existence,
overlap uniqueness, continuation, and global boundedness are already proved
on the paper-faithful domain `intervalDomainM`.  What remains at statement
level is only:

* the abstract constant `C.K` must be the concrete interval value of (1.19);
* in printed alternative (iv), the missing exponent-domain guard required by
  Proposition 2.2 must hold.

The first theorem below therefore carries no energy-estimate hypothesis.
-/

open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2

noncomputable section

namespace Chemotaxis.Paper2.IntervalDomainTheorem13MinimalHypotheses

open Chemotaxis.Paper2.IntervalDomainTheorem12SlowBranchClosure
open Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedBoundedness
open Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants

/-! ## Exact obstructions in the legacy frontier -/

open Chemotaxis.IntervalDomainExistence
  (not_intervalDomainTheorem11_globalExtension_equilibrium_bad_tail) in
/-- In the real strong-logistic regime the old bundled frontier cannot be
inhabited.  Its `globalExtension` field wrongly concludes that the *same*
arbitrary total functions solve after a finite horizon; changing their tail
gives the existing clean counterexample. -/
theorem not_IntervalDomainTheorem13CriterionData_of_real_regime
    (p : CM2Params) (C : Paper2Constants p)
    (S : SemigroupEstimateData intervalDomain)
    (ha : 0 < p.a) (hb : 0 < p.b) (hm : 1 ≤ p.m) :
    ¬ IntervalDomainTheorem13.IntervalDomainTheorem13CriterionData p C S := by
  intro hfrontier
  exact
    not_intervalDomainTheorem11_globalExtension_equilibrium_bad_tail
      p ha hb hm hfrontier.globalExtension

/-- The printed fourth strong-logistic alternative, before adding the missing
exponent-domain guard. -/
def PrintedStrongLogisticCaseIV
    (p : CM2Params) (C : Paper2Constants p) : Prop :=
  (1 / 2 : ℝ) ≤ p.β ∧
    p.α = 2 * p.m + p.γ - 2 ∧
    (positivePart ((p.N : ℝ) * p.α - 2) = 0 ∨
      p.χ₀ < Real.sqrt
        (8 * p.b /
          (positivePart ((p.N : ℝ) * p.α - 2) *
            Theta_beta (2 * p.β - 1) * C.K)))

/-- Minimal paper-level correction after the concrete energy estimates have
been discharged.  It identifies the arbitrary statement-layer `K` with the
actual interval constant and adds the missing exponent guard only when the
printed fourth alternative is used. -/
def IntervalDomainTheorem13MinimalLogisticCondition
    (p : CM2Params) (C : Paper2Constants p) : Prop :=
  C.K = theorem13CriticalK p ∧
    (PrintedStrongLogisticCaseIV p C →
      2 - 2 * p.m < theorem13CriticalQStar p)

/-- The minimal residual upgrades the printed disjunction to the corrected
disjunction consumed by the proved interval energy estimates. -/
theorem correctedStrongLogisticCondition_of_minimalLogisticCondition
    (p : CM2Params) (C : Paper2Constants p)
    (hres : IntervalDomainTheorem13MinimalLogisticCondition p C)
    (hstrong : StrongLogisticCondition p C) :
    CorrectedStrongLogisticCondition p := by
  rcases hstrong with hI | hII | hIII | hIV
  · exact Or.inl hI
  · exact Or.inr (Or.inl hII)
  · refine Or.inr (Or.inr (Or.inl ⟨hIII.1, hIII.2.1, ?_⟩))
    rcases hIII.2.2 with hzero | hsmall
    · exact Or.inl hzero
    · exact Or.inr (by simpa [hres.1] using hsmall)
  · refine Or.inr (Or.inr (Or.inr ⟨hIV.1, hIV.2.1, ?_, ?_⟩))
    · exact hres.2 hIV
    · rcases hIV.2.2 with hzero | hsmall
      · exact Or.inl hzero
      · exact Or.inr (by simpa [hres.1] using hsmall)

/-- Exact repository Theorem 1.3 on the paper-faithful general-`m` interval
model.  All analytic/Cauchy fields from the old frontier bundle are gone; the
only residual is the statement correction above. -/
theorem Theorem_1_3_intervalDomainM_of_critical_constant_and_exponent_guard
    (p : CM2Params) (C : Paper2Constants p)
    (hN : p.N = 1) (hχ : 0 < p.χ₀)
    (hres : IntervalDomainTheorem13MinimalLogisticCondition p C) :
    Theorem_1_3 intervalDomainM p C := by
  intro ha hb _hm_pos hstrong
  have hcorrected : CorrectedStrongLogisticCondition p :=
    correctedStrongLogisticCondition_of_minimalLogisticCondition p C hres hstrong
  have hheadline := correctedTheorem13_intervalDomainM p hN ha hb hχ hcorrected
  constructor
  · intro u0 hu0
    exact (hheadline.1 u0 hu0).1
  · intro hm_ge u0 hu0
    have hmax := hheadline.2 hm_ge u0 hu0
    obtain ⟨branch⟩ := hmax.1
    have hbranch := hmax.2 branch
    cases branch with
    | finite T u v hT hsol htrace halt hmge =>
        exact False.elim hbranch.1
    | global u v hglobal htrace =>
        exact ⟨u, v, hglobal, htrace, hbranch.2⟩

/-! ## Compatibility closure for the legacy linear-flux domain -/

/-- Replace only the formal cross-diffusion exponent by one.  The faithful
`intervalDomainM` equation for this parameter record is exactly the legacy
`intervalDomain` equation for the original record. -/
def linearFluxParams (p : CM2Params) : CM2Params :=
  { p with m := 1, hm := zero_lt_one }

@[simp] theorem linearFluxParams_m (p : CM2Params) :
    (linearFluxParams p).m = 1 := rfl

/-- On the legacy domain the solution predicate does not inspect `p.m`; its
flux is hard-coded to the linear power. -/
theorem classicalSolution_intervalDomain_linearFluxParams_iff
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ} :
    IsPaper2ClassicalSolution intervalDomain (linearFluxParams p) T u v ↔
      IsPaper2ClassicalSolution intervalDomain p T u v := by
  rfl

open Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction
  (Proposition_2_5_intervalDomain_of_restarted_affine) in
/-- The exact legacy `hProp25` field is holds for every stored `m`.
The legacy equation is linear-flux, and its exponent threshold is always at
least the threshold for the same parameter record relabelled by `m = 1`. -/
theorem Proposition_2_5_intervalDomain
    (p : CM2Params) : Proposition_2_5 intervalDomain p := by
  intro u0 hu0 T hT u v hsol htrace P hthreshold hLp
  let q : CM2Params := linearFluxParams p
  have hN : (p.N : ℝ) < P :=
    (le_max_left (p.N : ℝ)
      (max (p.m * (p.N : ℝ)) (p.γ * (p.N : ℝ)))).trans_lt hthreshold
  have hgammaN : p.γ * (p.N : ℝ) < P :=
    ((le_max_right (p.m * (p.N : ℝ)) (p.γ * (p.N : ℝ))).trans
      (le_max_right (p.N : ℝ)
        (max (p.m * (p.N : ℝ)) (p.γ * (p.N : ℝ))))).trans_lt hthreshold
  have hthresholdQ :
      max (q.N : ℝ) (max (q.m * (q.N : ℝ)) (q.γ * (q.N : ℝ))) < P := by
    simpa [q, linearFluxParams] using max_lt hN (max_lt hN hgammaN)
  have hsolQ : IsPaper2ClassicalSolution intervalDomain q T u v :=
    classicalSolution_intervalDomain_linearFluxParams_iff.mpr hsol
  exact
    Proposition_2_5_intervalDomain_of_restarted_affine
      (p := q) (by simp [q]) u0 hu0 T hT u v hsolQ htrace P hthresholdQ hLp

end Chemotaxis.Paper2.IntervalDomainTheorem13MinimalHypotheses

end
