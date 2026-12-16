/-
  Cosine-coefficient realization and `ell^2` estimate for the logistic
  remainder after extracting the full zeroth-mode damping `-a*alpha`.
-/
import Chemotaxis.Paper3.IntervalDomainFullModeDuhamel
import Chemotaxis.Paper3.IntervalDomainEllipticRemainderCoeffs
import Chemotaxis.Paper2.IntervalDomainResolverStrictPos

open Chemotaxis.Paper2

namespace Chemotaxis.Paper3

open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel

noncomputable section

/-- Physical pointwise logistic remainder profile. -/
def paper3IntervalLogisticRemainderProfile
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (x : ℝ) : ℝ :=
  paper3LogisticRemainder p uStar (intervalDomainLift u x)


/-- The modal logistic residual in the full Duhamel equation is exactly the
cosine coefficient of the pointwise Taylor remainder. -/
theorem paper3LogisticRemainderCoeffM_eq_cosine
    (p : CM2Params) (uStar : ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (k : ℕ)
    (hreact : IntervalIntegrable
      (fun x => paper3LogisticReaction p (intervalDomainLift (u t) x))
      volume 0 1)
    (hphi : IntervalIntegrable
      (paper3IntervalPerturbationProfile uStar (u t)) volume 0 1) :
    paper3LogisticRemainderCoeffM p uStar u t k =
      cosineCoeffs
        (paper3IntervalLogisticRemainderProfile p uStar (u t)) k := by
  let reactionProfile : ℝ → ℝ := fun x =>
    paper3LogisticReaction p (intervalDomainLift (u t) x)
  let phi : ℝ → ℝ := paper3IntervalPerturbationProfile uStar (u t)
  let linearProfile : ℝ → ℝ := fun x => p.a * p.α * phi x
  have hlinear : IntervalIntegrable linearProfile volume 0 1 :=
    hphi.const_mul (p.a * p.α)
  have hlogCoeff :
      cosineCoeffs (Chemotaxis.Paper2.IntervalDomainM.logisticLiftedM p (u t)) k =
        cosineCoeffs reactionProfile k := by
    apply paper3_cosineCoeffs_congr_on_Icc
    intro x hx
    have hx' : 0 ≤ x ∧ x ≤ 1 := hx
    simp [Chemotaxis.Paper2.IntervalDomainM.logisticLiftedM,
      reactionProfile, paper3LogisticReaction, intervalDomainLift, hx']
  have hpertCoeff :
      paper3PerturbationCoeffM u uStar t k = cosineCoeffs phi k := by
    rw [paper3PerturbationCoeffM]
    change cosineCoeffs (intervalDomainLift (u t)) k -
        paper3EquilibriumCosineCoeff uStar k = cosineCoeffs phi k
    have hconst :=
      Chemotaxis.IntervalDomainResolverStrictPos.cosineCoeffs_const uStar k
    unfold paper3EquilibriumCosineCoeff
    rw [← hconst]
    have hadd := cosineCoeffs_add_of_intervalIntegrable k hphi
      (intervalIntegrable_const : IntervalIntegrable
        (fun _ : ℝ => uStar) volume 0 1)
    have hsum :
        cosineCoeffs (fun x => phi x + uStar) k =
          cosineCoeffs phi k + cosineCoeffs (fun _ : ℝ => uStar) k := hadd
    have hpoint : ∀ x, phi x + uStar = intervalDomainLift (u t) x := by
      intro x
      simp [phi, paper3IntervalPerturbationProfile]
    rw [show cosineCoeffs (intervalDomainLift (u t)) k =
        cosineCoeffs (fun x => phi x + uStar) k by
      apply congrArg (fun f : ℝ → ℝ => cosineCoeffs f k)
      funext x
      exact (hpoint x).symm]
    rw [hsum]
    ring
  have hlinearCoeff :
      cosineCoeffs linearProfile k =
        p.a * p.α * cosineCoeffs phi k := by
    exact cosineCoeffs_const_mul_of_intervalIntegrable
      (p.a * p.α) k hphi
  have hadd := cosineCoeffs_add_of_intervalIntegrable k hreact hlinear
  rw [paper3LogisticRemainderCoeffM, hlogCoeff, hpertCoeff,
    ← hlinearCoeff, ← hadd]
  apply congrArg (fun f : ℝ → ℝ => cosineCoeffs f k)
  funext x
  simp [linearProfile, phi,
    paper3IntervalLogisticRemainderProfile,
    paper3LogisticRemainder, paper3IntervalPerturbationProfile]




end

end Chemotaxis.Paper3
