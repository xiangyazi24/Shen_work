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
import Chemotaxis.Paper2.IntervalDomainL2UEnergyUniform
import Chemotaxis.Paper2.IntervalDomainL2UEnergyCombine
import Chemotaxis.PDE.Interval.IntervalDomain
import Chemotaxis.PDE.Interval.IntervalUnderIntegralLeibniz
import Chemotaxis.Paper2.GlobalExistenceCriteria
import Chemotaxis.Paper2.IntervalDomainL2HalfEnergyTimeLeibniz
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Chemotaxis.Paper2.IntervalChiNegH1EnergyIdentity
import Chemotaxis.PDE.Interval.MoserDxJointContinuity

open Chemotaxis.PDE

/-!
# Strict-slab representative transfer for `liftDeriv2`

This file fixes the exact seam shape for producing the H¹ `u_xx` regularity
input: a jointly continuous strict-slab representative plus an `EqOn` proof
against `liftDeriv2`.  Endpoint equality remains an explicit hypothesis.
-/

open MeasureTheory Set
open scoped BigOperators Topology Interval

open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalChiNegH1EnergyIdentity

noncomputable section

namespace Chemotaxis.Paper2.IntervalChiNegH1LiftDeriv2Transfer

/-- Physical strict-slab representative for the `u`-equation solved as
`u_xx = u_t + chi * chemotaxisDiv - reaction`. -/
abbrev liftDeriv2PhysicalRHS (p : CM2Params)
    (u v : ℝ → intervalDomainPoint → ℝ) (t x : ℝ) : ℝ :=
  liftTimeDeriv u t x +
    p.χ₀ *
      intervalDomainLift
        (fun X : intervalDomainPoint =>
          intervalDomain.chemotaxisDiv p (u t) (v t) X) x -
    intervalDomainLift (u t) x *
      (p.a - p.b * (intervalDomainLift (u t) x) ^ p.α)

/-- Physical strict-slab representative with the chemotaxis-divergence term
replaced by a closed-slab continuous representative.  The actual chemotaxis
lift only needs to agree with `chemRep` on the spatial interior for the L¹
route below. -/
abbrev liftDeriv2PhysicalRHSWithChemRep (p : CM2Params)
    (u : ℝ → intervalDomainPoint → ℝ) (chemRep : ℝ → ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  liftTimeDeriv u t x + p.χ₀ * chemRep t x -
    intervalDomainLift (u t) x *
      (p.a - p.b * (intervalDomainLift (u t) x) ^ p.α)


/-- The chem-representative RHS is continuous wherever its time derivative,
chem representative, and reaction components are continuous. -/
theorem liftDeriv2PhysicalRHSWithChemRep_continuousOn_of_components
    {p : CM2Params} {u : ℝ → intervalDomainPoint → ℝ}
    {chemRep : ℝ → ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hTime :
      ContinuousOn (Function.uncurry (fun t x => liftTimeDeriv u t x)) s)
    (hChemRep :
      ContinuousOn (Function.uncurry chemRep) s)
    (hReact :
      ContinuousOn
        (Function.uncurry
          (fun t x =>
            intervalDomainLift (u t) x *
              (p.a - p.b * (intervalDomainLift (u t) x) ^ p.α))) s) :
    ContinuousOn
      (Function.uncurry (liftDeriv2PhysicalRHSWithChemRep p u chemRep)) s := by
  have hsimpa := (hTime.add (hChemRep.const_mul p.χ₀)).sub hReact
  simp only [Function.uncurry] at hsimpa ⊢; exact hsimpa








/-- A classical solution supplies strict-slab continuity of `liftTimeDeriv`. -/
theorem liftTimeDeriv_continuousOn_strictSlab_of_classicalSolution
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ} {T a b : ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ha : 0 < a) (_hab : a ≤ b) (hbT : b < T) :
    ContinuousOn (Function.uncurry (fun t x => liftTimeDeriv u t x))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hTime :
      ContinuousOn (Function.uncurry (fun t x => liftTimeDeriv u t x))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hsol.regularity.2.2.2.2.2.1.1
  refine hTime.mono (Set.prod_mono ?_ (Subset.rfl))
  intro t ht
  exact ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hbT⟩

/-- A classical solution supplies strict-slab continuity of the logistic
reaction component in the physical `u_xx` representative. -/
theorem logisticReaction_continuousOn_strictSlab_of_classicalSolution
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ} {T a b : ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ha : 0 < a) (_hab : a ≤ b) (hbT : b < T) :
    ContinuousOn
      (Function.uncurry
        (fun t x =>
          intervalDomainLift (u t) x *
            (p.a - p.b * (intervalDomainLift (u t) x) ^ p.α)))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hu_all :
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hsol.regularity.2.2.2.2.2.2.1
  have hsub :
      Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 ⊆
        Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 := by
    refine Set.prod_mono ?_ (Subset.rfl)
    intro t ht
    exact ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hbT⟩
  have hu :
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x))
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    hu_all.mono hsub
  have hu_pos :
      ∀ z ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1,
        0 <
          Function.uncurry
            (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x) z := by
    intro z hz
    rcases z with ⟨t, x⟩
    rcases hz with ⟨ht, hx⟩
    simp only [Function.uncurry_apply_pair]
    rw [intervalDomainLift, dif_pos hx]
    exact hsol.u_pos_prime (lt_of_lt_of_le ha ht.1) (lt_of_le_of_lt ht.2 hbT)
  have hupow :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          (Function.uncurry
            (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x) z) ^ p.α)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := by
    exact hu.rpow_const (fun z hz => Or.inl (ne_of_gt (hu_pos z hz)))
  have hsimpa := hu.mul
    ((continuousOn_const (c := p.a)).sub (hupow.const_mul p.b))
  refine hsimpa.congr (fun z _ => ?_)
  simp [Function.uncurry]

/-- On the open spatial interior, the classical `u`-equation identifies the
lifted second derivative with the physical RHS. -/
theorem liftDeriv2_eq_liftDeriv2PhysicalRHS_interior_of_classicalSolution
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ} {T t x : ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    liftDeriv2 u t x = liftDeriv2PhysicalRHS p u v t x := by
  let X : intervalDomainPoint := ⟨x, Set.Ioo_subset_Icc_self hx⟩
  have hXin : X ∈ intervalDomain.inside := by
    change (X.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    exact hx
  have hpde :
      intervalDomain.laplacian (u t) X =
        intervalDomain.timeDeriv u t X
          + p.χ₀ * intervalDomain.chemotaxisDiv p (u t) (v t) X
          - u t X * (p.a - p.b * (u t X) ^ p.α) :=
    intervalDomain_laplacian_u_eq_time_chem_logistic
      (params := p) (T := T) (u := u) (v := v)
      hsol ht.1 ht.2 hXin
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  simpa [liftDeriv2, liftTimeDeriv, liftDeriv2PhysicalRHS,
    intervalDomain, intervalDomainLaplacian, intervalDomainLift, hxIcc, X]
    using hpde








section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper2.IntervalChiNegH1LiftDeriv2Transfer
