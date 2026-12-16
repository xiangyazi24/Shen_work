/-
  Paper1 statement-target assembly.

  This file packages the existing Paper1 statement-layer bridges from
  `Statements` and `Lemma25Helpers`.  It adds no new analytic frontier.
-/
import Chemotaxis.Paper1.Lemma25Estimates
import Chemotaxis.Paper1.Lemma53Full
import Chemotaxis.Paper1.StationaryUpperTail

open Chemotaxis.Paper1

namespace Chemotaxis.Paper1

noncomputable section














/-- Strict comparison with the canonical `MChi` upper barrier implies the
paper-facing positive upper-bound statement.

This is pure normalization: `ShenUpperBoundPositive` stores the constant bound
as `(1 / (1 - p.χ)) ^ (1 / p.α)`, while the construction route naturally uses
`MChi p`. -/
theorem ShenUpperBoundPositive.of_pos_strict_upperBarrier_MChi
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (hχ_nonneg : 0 ≤ p.χ) (hχ_lt : p.χ < 1)
    (hpos : ∀ x, 0 < U x)
    (hstrict : ∀ x, U x < upperBarrier (kappa c) (MChi p) x) :
    ShenUpperBoundPositive p c U := by
  intro x
  refine ⟨hpos x, ?_⟩
  rw [← MChi_eq_rpow_of_chi_nonneg_lt_one p hχ_nonneg hχ_lt]
  simpa [upperBarrier] using hstrict x

/-- Local no-contact facts for the nonsmooth canonical positive upper barrier.

The barrier `upperBarrier (kappa c) (MChi p)` is the minimum of the constant
branch `MChi p` and the exponential branch `exp (-(kappa c) * x)`.  This record
keeps the real analytic work local: rule out contact on each smooth branch and
at the interface. -/
structure PositiveUpperBarrierContactContradictions
    (p : CMParams) (c : ℝ) (U : ℝ → ℝ) : Prop where
  const_branch :
    ∀ x, MChi p < Real.exp (-(kappa c) * x) →
      U x = MChi p → False
  exp_branch :
    ∀ x, Real.exp (-(kappa c) * x) < MChi p →
      U x = Real.exp (-(kappa c) * x) → False
  interface :
    ∀ x, Real.exp (-(kappa c) * x) = MChi p →
      U x = MChi p → False

/-- Pure assembly: the non-strict wave-trap upper bound plus local no-contact
on the constant branch, exponential branch, and interface gives strict
comparison with the nonsmooth `MChi` upper barrier. -/
theorem strict_upperBarrier_MChi_of_contactContradictions
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (htrap : InMonotoneWaveTrapSet (kappa c) (MChi p) U)
    (hno : PositiveUpperBarrierContactContradictions p c U) :
    ∀ x, U x < upperBarrier (kappa c) (MChi p) x := by
  intro x
  have hle : U x ≤ upperBarrier (kappa c) (MChi p) x :=
    htrap.le_upperBarrier x
  by_cases hlt : U x < upperBarrier (kappa c) (MChi p) x
  · exact hlt
  have hcontact_barrier :
      U x = upperBarrier (kappa c) (MChi p) x :=
    le_antisymm hle (le_of_not_gt hlt)
  let e : ℝ := Real.exp (-(kappa c) * x)
  let m : ℝ := MChi p
  rcases lt_trichotomy e m with he_lt_m | he_eq_m | hm_lt_e
  · have hB :
        upperBarrier (kappa c) (MChi p) x =
          Real.exp (-(kappa c) * x) :=
      upperBarrier_eq_exp_of_exp_le (by simpa [e, m] using he_lt_m.le)
    have hcontact : U x = Real.exp (-(kappa c) * x) := by
      simpa [hB] using hcontact_barrier
    exact False.elim (hno.exp_branch x (by simpa [e, m] using he_lt_m) hcontact)
  · have hB :
        upperBarrier (kappa c) (MChi p) x = MChi p :=
      upperBarrier_eq_M_of_le_exp (by simpa [e, m] using he_eq_m.ge)
    have hcontact : U x = MChi p := by
      simpa [hB] using hcontact_barrier
    exact False.elim (hno.interface x (by simpa [e, m] using he_eq_m) hcontact)
  · have hB :
        upperBarrier (kappa c) (MChi p) x = MChi p :=
      upperBarrier_eq_M_of_le_exp (by simpa [e, m] using hm_lt_e.le)
    have hcontact : U x = MChi p := by
      simpa [hB] using hcontact_barrier
    exact False.elim (hno.const_branch x (by simpa [e, m] using hm_lt_e) hcontact)





/-- The positive branch cap appearing in the Paper1 right-tail interval. -/
def positiveBranchTailCap (p : CMParams) (c : ℝ) : ℝ :=
  min ((1 + p.α) * kappa c) (min (p.m * kappa c + 1 / 2) 1)

/-- The positive branch cap is strictly above the leading exponent `kappa c`
for every speed `c > 2`.

This is the scalar fact that lets the lower-barrier exponent be chosen exactly
at the branch cap. -/
theorem kappa_lt_positiveBranchTailCap
    (p : CMParams) {c : ℝ} (hc : 2 < c) :
    kappa c < positiveBranchTailCap p c := by
  have hκpos : 0 < kappa c := kappa_pos_of_two_lt hc
  have hκlt1 : kappa c < 1 := kappa_lt_one_of_two_lt hc
  have hαpos : 0 < p.α := lt_of_lt_of_le zero_lt_one p.hα
  have hcoeff : (1 : ℝ) < 1 + p.α := by linarith
  have hleft : kappa c < (1 + p.α) * kappa c := by
    calc
      kappa c = (1 : ℝ) * kappa c := by ring
      _ < (1 + p.α) * kappa c :=
        mul_lt_mul_of_pos_right hcoeff hκpos
  have hmk : kappa c ≤ p.m * kappa c := by
    calc
      kappa c = (1 : ℝ) * kappa c := by ring
      _ ≤ p.m * kappa c :=
        mul_le_mul_of_nonneg_right p.hm hκpos.le
  have hmid : kappa c < p.m * kappa c + 1 / 2 := by linarith
  simpa [positiveBranchTailCap] using lt_min hleft (lt_min hmid hκlt1)

























/-! ## Lemma 2.5 targets -/


/-- Single-target wrapper for Paper1 Lemma 2.5.
Implied by `Chemotaxis.Paper1.lemma_2_5`. -/
theorem paper1_Lemma_2_5 : Lemma_2_5 :=
  Chemotaxis.Paper1.lemma_2_5



/-! ## Lemma 5.3 target -/

/-- Full arbitrary-profile Section 5 signal-difference estimate.
Implied by `Chemotaxis.Paper1.Lemma_5_3.holds`. -/
theorem paper1_Lemma_5_3 : Lemma_5_3 :=
  Lemma_5_3.holds

section Lemma53AssemblyAxiomAudit
end Lemma53AssemblyAxiomAudit

/-! ## Lemma 5.1 and 5.2 targets -/









/-! ## Proposition 1.x targets -/







/-! ## Combined statement targets -/














end

end Chemotaxis.Paper1
