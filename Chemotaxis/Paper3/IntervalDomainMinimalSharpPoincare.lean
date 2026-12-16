import Chemotaxis.PDE.SharpPoincareInequality
import Chemotaxis.Paper3.IntervalDomainMinimalPoincare

/-!
# Sharp Neumann–Poincaré inequality for classical interval slices

The positive classical slices of the interval problem carry the conserved mass
`uStar` and satisfy Neumann conditions.  Applying the sharp inequality
`poincare_unit_interval_sharp` to the clamped continuous representative
`liftRepr` gives

  `π² ∫₀¹ (u(t) - uStar)² ≤ ∫₀¹ u_x(t)²`,

the step `∫|∇u|² ≥ λ* ∫(u - u*)²` of Part III, Section 8.1, with the first
nonzero Neumann eigenvalue `λ* = π²` of the unit interval.
-/

open MeasureTheory Set
open scoped Interval

namespace Chemotaxis.Paper3

open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity
open Chemotaxis.Poincare
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM

noncomputable section

/-- Sharp Neumann Poincaré inequality for one positive classical slice with
mass `uStar`, written in the lifted fields used by the entropy calculation. -/
theorem intervalDomain_classicalSlice_poincare_sharp
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hmass : intervalDomain.integral (u t) = uStar) :
    Real.pi ^ 2 * (∫ x in (0 : ℝ)..1,
        (intervalDomainLift (u t) x - uStar) ^ 2) ≤
      ∫ x in (0 : ℝ)..1,
        (deriv (intervalDomainLift (u t)) x) ^ 2 := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let F : ℝ → ℝ := liftRepr (u t)
  let Ux : ℝ → ℝ := deriv U
  have ht : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hU2 : ContDiffOn ℝ 2 U (Icc (0 : ℝ) 1) := by
    simpa [U] using (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hneu0 : derivWithin U (Icc (0 : ℝ) 1) 0 = 0 := by
    simpa [U] using derivWithin_left_zero hsol ht0 htT u (Or.inl rfl)
  have hneu1 : derivWithin U (Icc (0 : ℝ) 1) 1 = 0 := by
    simpa [U] using derivWithin_right_zero hsol ht0 htT u (Or.inl rfl)
  have hUx1 : ContDiffOn ℝ 1 Ux (Icc (0 : ℝ) 1) := by
    simpa [U, Ux] using deriv_lift_contDiffOn_one_Icc hU2 hneu0 hneu1
  have hFcont : ContinuousOn F (Icc (0 : ℝ) 1) := by
    exact (liftRepr_continuous hU2.continuousOn).continuousOn
  have hFderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt F (Ux x) x := by
    intro x hx
    simpa [F, U, Ux] using liftRepr_hasDerivAt_Icc_of_neumann hU2 hneu0 hneu1 x hx
  have hUxInt : IntervalIntegrable Ux volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hUx1.continuousOn
  have hUxSqInt : IntervalIntegrable (fun x ↦ Ux x ^ 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    have hsimpa := hUx1.continuousOn.pow 2
    simp only [zero_le_one, uIcc_of_le] at hsimpa ⊢; exact hsimpa
  have hp := poincare_unit_interval_sharp hFcont hFderiv hUxInt hUxSqInt
  have hmean : (∫ x in (0 : ℝ)..1, F x) = uStar := by
    calc
      (∫ x in (0 : ℝ)..1, F x) =
          ∫ x in (0 : ℝ)..1, U x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        exact liftRepr_eq_on_Icc hx
      _ = uStar := hmass
  have hL2 : (∫ x in (0 : ℝ)..1, (intervalDomainLift (u t) x - uStar) ^ 2) =
      ∫ x in (0 : ℝ)..1, (F x - uStar) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    change (intervalDomainLift (u t) x - uStar) ^ 2 = (F x - uStar) ^ 2
    rw [show F x = intervalDomainLift (u t) x by
      exact liftRepr_eq_on_Icc hx]
  rw [hL2]
  calc
    Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, (F x - uStar) ^ 2 ≤
        ∫ x in (0 : ℝ)..1, Ux x ^ 2 := by
      simpa [hmean] using hp
    _ = ∫ x in (0 : ℝ)..1,
        (deriv (intervalDomainLift (u t)) x) ^ 2 := by rfl

end

end Chemotaxis.Paper3
