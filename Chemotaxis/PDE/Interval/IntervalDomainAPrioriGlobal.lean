import Chemotaxis.PDE.Interval.IntervalDomainExistence
import Chemotaxis.PDE.GagliardoNirenberg
import Chemotaxis.Paper2.IntervalDomainL2CrossControl
import Chemotaxis.Paper2.IntervalDomainMass
import Chemotaxis.Paper2.IntervalDomainEnergyStep
import Chemotaxis.Paper2.IntervalDomainLemma21
import Chemotaxis.Paper2.IntervalDomainMoserClosure

open Chemotaxis.Paper2

open Chemotaxis.Paper2 Chemotaxis.IntervalDomain
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity

noncomputable section

namespace Chemotaxis.IntervalDomainExistence









/-!
This file records the global-existence handoff for the a-priori route:

`mass control -> drift control -> Lp energy -> heat smoothing -> uniform L∞`.

The pure logistic maximum bound is not used here.  The final analytic output
consumed by continuation is the uniform pointwise upper bound on every finite
classical branch.
-/














/-- Scalar Young absorption for real powers:
`A x^r` is controlled by an arbitrarily small multiple of `x^s`, up to a
constant, whenever `0 < r < s`. -/
theorem scalar_rpow_young_absorb
    {r s A eps x : ℝ} (hr : 0 < r) (hrs : r < s)
    (hA : 0 ≤ A) (heps : 0 < eps) (hx : 0 ≤ x) :
    A * x ^ r ≤ eps * x ^ s +
      ((A / (eps * (s / r)) ^ (r / s)) ^ (s / (s - r))) /
        (s / (s - r)) := by
  let pExp : ℝ := s / r
  let qExp : ℝ := s / (s - r)
  have hp_gt : 1 < pExp := by
    dsimp [pExp]
    rw [one_lt_div hr]
    exact hrs
  have hq_gt : 1 < qExp := by
    dsimp [qExp]
    have hsr : 0 < s - r := sub_pos.mpr hrs
    rw [one_lt_div hsr]
    linarith
  have hp_pos : 0 < pExp := lt_trans zero_lt_one hp_gt
  have hp_ne : pExp ≠ 0 := ne_of_gt hp_pos
  have hpq : pExp.HolderConjugate qExp := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_gt, ?_⟩
    dsimp [pExp, qExp]
    field_simp [ne_of_gt hr, ne_of_gt (sub_pos.mpr hrs),
      ne_of_gt (lt_trans hr hrs)]
    ring
  let B : ℝ := (eps * pExp) ^ (1 / pExp)
  have hB_pos : 0 < B := by
    dsimp [B]
    exact Real.rpow_pos_of_pos (mul_pos heps hp_pos) _
  have hleft_nonneg : 0 ≤ B * x ^ r :=
    mul_nonneg hB_pos.le (Real.rpow_nonneg hx _)
  have hright_nonneg : 0 ≤ A / B := div_nonneg hA hB_pos.le
  have hY := Real.young_inequality_of_nonneg
    (a := B * x ^ r) (b := A / B) hleft_nonneg hright_nonneg hpq
  have hab : (B * x ^ r) * (A / B) = A * x ^ r := by
    field_simp [ne_of_gt hB_pos]
  have hBp : B ^ pExp = eps * pExp := by
    dsimp [B]
    rw [← Real.rpow_mul (mul_pos heps hp_pos).le]
    have : (1 / pExp) * pExp = 1 := by field_simp [hp_ne]
    rw [this, Real.rpow_one]
  have hxrp : (x ^ r) ^ pExp = x ^ s := by
    rw [← Real.rpow_mul hx]
    dsimp [pExp]
    have : r * (s / r) = s := by field_simp [ne_of_gt hr]
    rw [this]
  have hterm1 : (B * x ^ r) ^ pExp / pExp = eps * x ^ s := by
    rw [Real.mul_rpow hB_pos.le (Real.rpow_nonneg hx _), hBp, hxrp]
    field_simp [ne_of_gt hp_pos]
  calc
    A * x ^ r = (B * x ^ r) * (A / B) := hab.symm
    _ ≤ (B * x ^ r) ^ pExp / pExp + (A / B) ^ qExp / qExp := hY
    _ = eps * x ^ s + (A / B) ^ qExp / qExp := by rw [hterm1]
    _ = eps * x ^ s +
        ((A / (eps * (s / r)) ^ (r / s)) ^ (s / (s - r))) /
          (s / (s - r)) := by
      congr 1
      dsimp [B, pExp, qExp]
      congr 2
      rw [show 1 / (s / r) = r / s by
        field_simp [ne_of_gt hr, ne_of_gt (lt_trans hr hrs)]]



























/-- A classical interval-domain solution has bounded spatial slices on every
interior time, from closed-interval spatial continuity. -/
theorem intervalDomain_solution_slice_abs_bddAbove
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    BddAbove (Set.range (fun x : intervalDomain.Point => |u t x|)) := by
  classical
  have hcont : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
  have hcompact : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨M, hM⟩ := (hcompact.image_of_continuousOn (hcont.abs)).bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hMx := hM ⟨x.1, x.2, rfl⟩
  have hlift : intervalDomainLift (u t) x.1 = u t x :=
    intervalDomainLift_coe_apply (u t) x
  simpa [hlift] using hMx








end Chemotaxis.IntervalDomainExistence

end
