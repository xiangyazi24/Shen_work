import Chemotaxis.Paper2.IntervalDomainL2UEnergyUniform
import Chemotaxis.Paper2.IntervalDomainL2UEnergyCombine
import Chemotaxis.Paper2.IntervalDomainL2HalfEnergyTimeLeibniz
import Chemotaxis.PDE.Interval.IntervalUnderIntegralLeibniz
import Chemotaxis.Paper2.IntervalChiNegH1EnergyDeriv
import Chemotaxis.PDE.Interval.IntervalAgmonInterpolation
import Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
import Chemotaxis.Paper2.IntervalDomainCrossDiffusionBootstrap
import Chemotaxis.Paper2.IntervalDomainLpMonotonicity
import Chemotaxis.PDE.Interval.IntervalDomainAPrioriGlobal
import Chemotaxis.Paper2.IntervalDomainEnergyStep
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Chemotaxis.Paper2.IntervalDomainLemma21
import Chemotaxis.Paper2.IntervalDomainMoserClosure
import Chemotaxis.PDE.Interval.IntervalDomain
import Chemotaxis.Paper2.GlobalExistenceCriteria
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Chemotaxis.Paper2.IntervalChiNegH1EnergyIdentity
import Chemotaxis.Paper2.IntervalChiNegH1ChemDivRepresentative
import Chemotaxis.PDE.Interval.MoserGradientContinuityFromDx
import Chemotaxis.PDE.GagliardoNirenberg
import Chemotaxis.Paper2.IntervalDomainLpEnergyCriteria
import Chemotaxis.Paper2.IntervalChiNegH1LiftDeriv2Transfer
import Chemotaxis.Paper2.IntervalDomainResolverSupQuantitative
import Chemotaxis.PDE.Interval.IntervalResolverSpatialC2

/-!
# Source producers for physical H¹ chem resolver sup data

This file lowers a smaller source-facing residual to the resolver/core package
used by the physical H¹ sqrt route.  It does not produce uniform before-`T`
constants from classical regularity alone.
-/

open MeasureTheory Set
open scoped BigOperators Topology Interval

open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.Paper2

noncomputable section

namespace Chemotaxis.Paper2.IntervalChiNegH1PhysicalResolverSupBounds






/-- For a classical interval solution, the concrete sup norm controls the
closed-interval lift pointwise. -/
theorem intervalDomainLift_le_supNorm_of_classical
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ x : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    intervalDomainLift (u τ) x ≤ intervalDomain.supNorm (u τ) := by
  have hbdd :
      BddAbove (Set.range (fun y : intervalDomainPoint => |u τ y|)) :=
    Chemotaxis.Paper2.classicalSolution_u_range_bddAbove hsol hτ
  have habs :
      |u τ (⟨x, hx⟩ : intervalDomainPoint)| ≤ intervalDomain.supNorm (u τ) := by
    change
      |u τ (⟨x, hx⟩ : intervalDomainPoint)| ≤
        intervalDomainSupNorm (u τ)
    unfold intervalDomainSupNorm
    exact le_csSup hbdd ⟨(⟨x, hx⟩ : intervalDomainPoint), rfl⟩
  have hlift :
      intervalDomainLift (u τ) x = u τ (⟨x, hx⟩ : intervalDomainPoint) := by
    simp [intervalDomainLift, hx]
  rw [hlift]
  exact (le_abs_self _).trans habs

/-- The holds interior elliptic characterization extends to the closed
interval by continuity of the resolver series and of the clamped lift
representative of `v`. -/
theorem solution_v_eq_resolver_pointwise_Icc
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ x : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    intervalNeumannResolverR p (u τ) (⟨x, hx⟩ : intervalDomainPoint) =
      intervalDomainLift (v τ) x := by
  classical
  set R : ℝ → ℝ := fun y : ℝ =>
    ∑' k : ℕ, (intervalNeumannResolverCoeff p (u τ) k).re *
      Chemotaxis.CosineSpectrum.cosineMode k y
    with hRdef
  set V : ℝ → ℝ := liftRepr (v τ) with hVdef
  have hRcont : Continuous R := by
    have hdecay := sourceCoeffQuadraticDecay_of_solution hsol hτ
    simpa [R] using
      (Chemotaxis.IntervalResolverSpatialC2.resolverR_contDiff_two
        (p := p) (u := u τ) hdecay).continuous
  have hVcont : Continuous V := by
    have hcontV : ContinuousOn (intervalDomainLift (v τ)) (Set.Icc (0 : ℝ) 1) :=
      ((hsol.regularity.2.2.2.2.1 τ hτ).2.1).continuousOn
    simpa [V] using liftRepr_continuous hcontV
  have heq : Set.EqOn R V (Set.Ioo (0 : ℝ) 1) := by
    intro y hy
    have hrv :=
      solution_v_eq_resolver_pointwise_of_solution_interior
        (p := p) (T := T) (u := u) (v := v) hsol hτ hy
    have hR_apply :
        intervalNeumannResolverR p (u τ)
            (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) = R y := by
      simpa [R] using
        (Chemotaxis.IntervalResolverSpatialC2.resolverR_eq_cosineSeries
          (p := p) (u := u τ)
          (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint))
    have hV_apply : V y = intervalDomainLift (v τ) y := by
      simpa [V] using liftRepr_eq_on_Icc (Set.Ioo_subset_Icc_self hy)
    exact hR_apply.symm.trans (hrv.trans hV_apply.symm)
  have hclos := heq.closure hRcont hVcont
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hclos
  have hR_apply :
      intervalNeumannResolverR p (u τ) (⟨x, hx⟩ : intervalDomainPoint) = R x := by
    simpa [R] using
      (Chemotaxis.IntervalResolverSpatialC2.resolverR_eq_cosineSeries
        (p := p) (u := u τ) (⟨x, hx⟩ : intervalDomainPoint))
  have hV_apply : V x = intervalDomainLift (v τ) x := by
    simpa [V] using liftRepr_eq_on_Icc hx
  exact hR_apply.symm.trans ((hclos hx).trans hV_apply)










end Chemotaxis.Paper2.IntervalChiNegH1PhysicalResolverSupBounds
