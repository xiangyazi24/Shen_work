import Chemotaxis.PDE.Interval.IntervalCoupledClassicalCoreProof
import Chemotaxis.PDE.Interval.IntervalCoupledRegularityBootstrap
import Chemotaxis.PDE.Interval.IntervalSourceCoefficientTimeC1
import Chemotaxis.PDE.Interval.IntervalSemigroupNeumann
import Chemotaxis.Paper2.IntervalMildPicardRegularity
import Chemotaxis.Paper2.IntervalPicardLimitK1
import Chemotaxis.PDE.Interval.IntervalMildTimeDerivContinuity
import Chemotaxis.PDE.Interval.IntervalMildCriterionFromSpectral
import Chemotaxis.PDE.Interval.IntervalProfileBoundaryRegularity
import Chemotaxis.PDE.Interval.IntervalSemigroupNeumann

open MeasureTheory
open scoped Topology

noncomputable section

namespace Chemotaxis.IntervalCoupledRegularityBootstrap

open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalDuhamelClosedC2
open Chemotaxis.IntervalFullKernelRegularity
open Chemotaxis.IntervalFullKernelInterchange
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalSemigroupNeumann
open Chemotaxis.Paper2
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates

/-- The seven explicit conjuncts of `intervalDomainClassicalRegularity`.
This is the PAR decomposition of the `classicalRegularity` field. -/
structure IntervalClassicalRegularityAtoms
    (T : ℝ) (u v : ℝ → intervalDomainPoint → ℝ) : Prop where
  interiorC2 :
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) T →
      ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Ioo (0 : ℝ) 1) ∧
        ContDiffOn ℝ 2 (intervalDomainLift (v t)) (Set.Ioo (0 : ℝ) 1)
  timeC1 :
    ∀ x : intervalDomainPoint, ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) T →
      (DifferentiableAt ℝ (fun s : ℝ => u s x) t ∧
          DifferentiableAt ℝ (fun s : ℝ => v s x) t) ∧
        (ContinuousOn (fun s : ℝ => deriv (fun r : ℝ => u r x) s)
            (Set.Ioo (0 : ℝ) T) ∧
          ContinuousOn (fun s : ℝ => deriv (fun r : ℝ => v r x) s)
            (Set.Ioo (0 : ℝ) T))
  jointTimeDeriv :
    ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) =>
            deriv (fun s : ℝ => intervalDomainLift (u s) x) t))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) 1) ∧
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) =>
            deriv (fun s : ℝ => intervalDomainLift (v s) x) t))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) 1)
  neumannLimits :
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) T →
      (Filter.Tendsto (deriv (intervalDomainLift (u t)))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
        Filter.Tendsto (deriv (intervalDomainLift (u t)))
          (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) ∧
      (Filter.Tendsto (deriv (intervalDomainLift (v t)))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
        Filter.Tendsto (deriv (intervalDomainLift (v t)))
          (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0))
  closedC2 :
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) T →
      (ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) ∧
          deriv (intervalDomainLift (u t)) 0 = 0 ∧
          deriv (intervalDomainLift (u t)) 1 = 0) ∧
        (ContDiffOn ℝ 2 (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) ∧
          deriv (intervalDomainLift (v t)) 0 = 0 ∧
          deriv (intervalDomainLift (v t)) 1 = 0)
  closedJointTimeDeriv :
    ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) =>
            deriv (fun s : ℝ => intervalDomainLift (u s) x) t))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) =>
            deriv (fun s : ℝ => intervalDomainLift (v s) x) t))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1)
  jointValue :
    ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1)

theorem intervalDomainClassicalRegularity_of_atoms
    {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (A : IntervalClassicalRegularityAtoms T u v) :
    intervalDomainClassicalRegularity T u v := by
  exact ⟨A.interiorC2, A.timeC1, A.jointTimeDeriv, A.neumannLimits,
    A.closedC2, A.closedJointTimeDeriv, A.jointValue⟩

theorem coupledDuhamelReducedClassicalCore_of_atoms
    {p : CM2Params} {T : ℝ} {u₀ : intervalDomainPoint → ℝ}
    {u : ℝ → intervalDomainPoint → ℝ}
    (hu_pos : ∀ t x, 0 < t → t < T → 0 < u t x)
    (hpde : ∀ t x, 0 < t → t < T → x ∈ intervalDomain.inside →
      intervalDomain.timeDeriv u t x =
        intervalDomain.laplacian (u t) x
          - p.χ₀ * intervalDomain.chemotaxisDiv p (u t)
              (coupledChemicalConcentration p u t) x
          + u t x * (p.a - p.b * (u t x) ^ p.α))
    (A : IntervalClassicalRegularityAtoms T u (coupledChemicalConcentration p u))
    (htrace : InitialTrace intervalDomain u₀ u) :
    CoupledDuhamelReducedClassicalCore p T u₀ u := by
  refine
    { u_pos := hu_pos
      pde_u := hpde
      classicalRegularity := intervalDomainClassicalRegularity_of_atoms A
      initialTrace := htrace }




end Chemotaxis.IntervalCoupledRegularityBootstrap
