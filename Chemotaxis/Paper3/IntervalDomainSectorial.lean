/-
  Paper3 intervalDomain sectorial-semigroup bridge.

  This file does not prove sectoriality of the interval Neumann linearized
  operator.  It records the exact H3.1 hypothesis needed on the concrete
  interval domain and routes it through the existing raw Paper3 stability API.
-/
import Chemotaxis.PDE.Interval.SectorialOperator
import Chemotaxis.PDE.Interval.SpectralDecay
import Chemotaxis.Paper3.EventualExponentialStability
import Chemotaxis.Paper3.IntervalDomainLinearizedSmoothing

namespace Chemotaxis.Paper3

open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.PDE.SpectralDecay

noncomputable section



/-- Concrete `C¹` distance on the interval for the sectorial mainline. -/
def intervalDomainSectorialC1Distance
    (f g : intervalDomain.Point → ℝ) : ℝ :=
  intervalDomain.supNorm (fun x => f x - g x) +
    intervalDomain.supNorm
      (fun x => intervalDomain.gradNorm (fun y => f y - g y) x)

/-- Concrete `X^σ_p` gauge used by the sectorial interval bridge.

At this abstraction level it is the primitive sup-distance gauge; this makes
the `sup`-small to `X^σ_p`-small condition definitional for the concrete
mainline theorem. -/
def intervalDomainSectorialXpSigmaDistance
    (_sigma _pNorm : ℝ) (f g : intervalDomain.Point → ℝ) : ℝ :=
  intervalDomain.supNorm (fun x => f x - g x)

/-- Concrete stability norm package for the interval sectorial bridge. -/
def intervalDomainSectorialStabilityNorms :
    StabilityNorms intervalDomain where
  c1Distance := intervalDomainSectorialC1Distance
  xpSigmaDistance := intervalDomainSectorialXpSigmaDistance

@[simp] theorem intervalDomainSectorialStabilityNorms_c1Distance
    (f g : intervalDomain.Point → ℝ) :
    intervalDomainSectorialStabilityNorms.c1Distance f g =
      intervalDomainSectorialC1Distance f g := rfl





/-- The remaining nonlinear orbit-control input after the concrete
unit-interval analytic-semigroup spectral decay has been separated out.

This is deliberately weaker than assuming `SectorialLocalExponentialRaw`
directly: it asks for a Duhamel/small-data comparison of nonlinear classical
solutions to the concrete Neumann heat semigroup with the constant mode
removed.  The exponential time decay of that semigroup is proved in
`PDE/Interval/SpectralDecay.lean` and is applied below.

Point 17 status: conditional theorem frontier, state ③.  The spectral-decay
subblock is discharged by `unitIntervalNeumannHeatSemigroupP0Compl_opNorm_le`;
the remaining named frontier is the nonlinear orbit comparison encoded here. -/
def IntervalDomainSpectralSemigroupOrbitBoundRaw
    (p : CM2Params) (N : StabilityNorms intervalDomain) : Prop :=
  ∀ sigma pNorm uStar vStar,
    1 / 2 < sigma → sigma < 1 → 1 < pNorm →
    LinearlyStable unitIntervalNeumannSpectrum p uStar vStar →
      ∃ eps > 0, ∃ C > 0,
        ∀ u₀ : intervalDomain.Point → ℝ, PositiveInitialDatum intervalDomain u₀ →
          N.xpSigmaDistance sigma pNorm u₀ (fun _ => uStar) ≤ eps →
            ∀ u v : ℝ → intervalDomain.Point → ℝ,
              IsPaper2GlobalClassicalSolution intervalDomain p u v →
              InitialTrace intervalDomain u₀ u →
                ∀ t, (ht : 0 ≤ t) →
                  N.c1Distance (u t) (fun _ => uStar) +
                    N.c1Distance (v t) (fun _ => vStar) ≤
                      C * ‖unitIntervalNeumannHeatSemigroupP0Compl t ht‖

/-- The rejected all-time existential-rate repair, retained so the formal
zero-time obstruction remains stated against the exact false proposition.

Allowing the rate to depend on the stable equilibrium fixes the mean-mode
rate mismatch, but this version still asks for a uniform `C¹` estimate at
`t = 0` from rough initial data. -/
def IntervalDomainSpectralSemigroupOrbitBoundAllTimeExistentialRate
    (p : CM2Params) (N : StabilityNorms intervalDomain) : Prop :=
  ∀ sigma pNorm uStar vStar,
    1 / 2 < sigma → sigma < 1 → 1 < pNorm →
    LinearlyStable unitIntervalNeumannSpectrum p uStar vStar →
      ∃ eps > 0, ∃ C > 0, ∃ rate > 0,
        ∀ u₀ : intervalDomain.Point → ℝ, PositiveInitialDatum intervalDomain u₀ →
          N.xpSigmaDistance sigma pNorm u₀ (fun _ => uStar) ≤ eps →
            ∀ u v : ℝ → intervalDomain.Point → ℝ,
              IsPaper2GlobalClassicalSolution intervalDomain p u v →
              InitialTrace intervalDomain u₀ u →
                ∀ t, 0 ≤ t →
                  N.c1Distance (u t) (fun _ => uStar) +
                    N.c1Distance (v t) (fun _ => vStar) ≤
                      C * Real.exp (-rate * t)

/-- The eventual-time frontier before requiring the target constants to be an
actual steady state.  It is retained solely to state the corresponding
formal obstruction: spectral stability of nonzero modes alone does not imply
convergence to arbitrary constants. -/
def IntervalDomainSpectralSemigroupOrbitBoundEventualWithoutEquilibrium
    (p : CM2Params) (N : StabilityNorms intervalDomain) : Prop :=
  ∀ sigma pNorm uStar vStar,
    1 / 2 < sigma → sigma < 1 → 1 < pNorm →
    LinearlyStable unitIntervalNeumannSpectrum p uStar vStar →
      ∃ eps > 0, ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
        ∀ u₀ : intervalDomain.Point → ℝ, PositiveInitialDatum intervalDomain u₀ →
          N.xpSigmaDistance sigma pNorm u₀ (fun _ => uStar) ≤ eps →
            ∀ u v : ℝ → intervalDomain.Point → ℝ,
              IsPaper2GlobalClassicalSolution intervalDomain p u v →
              InitialTrace intervalDomain u₀ u →
                ∀ t, t₀ ≤ t →
                  N.c1Distance (u t) (fun _ => uStar) +
                    N.c1Distance (v t) (fun _ => vStar) ≤
                      C * Real.exp (-rate * t)

/-- The valid Stage-B orbit frontier for a positive logistic equilibrium.

The input neighborhood is the physical sup norm, the estimate begins only
after a uniform positive delay, and no mass constraint is imposed.  The proof
uses `unitIntervalFullLinearizedSemigroupCoeff`, whose multiplier is the full
`exp (-d_k t)` for every mode, including `d_0 = a*alpha`; the projected pure
heat semigroup in the old raw frontier is not part of this interface.

The explicit `p.m = 1` condition records that the legacy `intervalDomain`
model has flux `u`, while the general-`m` paper linearization belongs to
`intervalDomainM`. -/
def IntervalDomainSpectralSemigroupOrbitBoundEventualEquilibriumWithoutMass
    (p : CM2Params) (N : StabilityNorms intervalDomain) : Prop :=
  p.m = 1 ∧
  ∀ uStar vStar,
    0 < p.a →
    Paper3ConstantEquilibrium p uStar vStar →
    LinearlyStable unitIntervalNeumannSpectrum p uStar vStar →
      ∃ delta > 0, ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
        ∀ u₀ : intervalDomain.Point → ℝ, PositiveInitialDatum intervalDomain u₀ →
          SupCloseToConstant intervalDomain u₀ uStar delta →
            ∀ u v : ℝ → intervalDomain.Point → ℝ,
              IsPaper2GlobalClassicalSolution intervalDomain p u v →
              InitialTrace intervalDomain u₀ u →
                ∀ t, t₀ ≤ t →
                  N.c1Distance (u t) (fun _ => uStar) +
                    N.c1Distance (v t) (fun _ => vStar) ≤
                      C * Real.exp (-rate * t)




/-- The concrete analytic-semigroup spectral decay discharges the exponential
part of `SectorialLocalExponentialRaw` on `intervalDomain`.

The proof uses the physical `L²(0,1)` estimate
`‖e^{tΔ_N}(I-P₀)‖ ≤ exp(-π² t)` from `PDE/Interval/SpectralDecay.lean`.  What remains
outside this theorem is the genuine nonlinear Duhamel/orbit-control estimate
`IntervalDomainSpectralSemigroupOrbitBoundRaw`; this file does not fake that
as a consequence of linear spectral decay alone. -/
theorem intervalDomain_sectorialLocalExponentialRaw_of_spectralSemigroupOrbitBound
    (p : CM2Params) (N : StabilityNorms intervalDomain)
    (horbit : IntervalDomainSpectralSemigroupOrbitBoundRaw p N) :
    SectorialLocalExponentialRaw intervalDomain p unitIntervalNeumannSpectrum
      N.c1Distance N.xpSigmaDistance := by
  intro sigma pNorm uStar vStar hsigma_low hsigma_high hpNorm hstable
  rcases horbit sigma pNorm uStar vStar
      hsigma_low hsigma_high hpNorm hstable with
    ⟨eps, heps, C, hC, hbound⟩
  refine ⟨eps, heps, C, hC, Real.pi ^ 2, ?_, ?_⟩
  · exact sq_pos_of_ne_zero (ne_of_gt Real.pi_pos)
  · intro u₀ hu₀ hsmall u v hglobal htrace t ht
    have hsemigroup :=
      hbound u₀ hu₀ hsmall u v hglobal htrace t ht
    have hop :
        ‖unitIntervalNeumannHeatSemigroupP0Compl t ht‖ ≤
          Real.exp (-(Real.pi ^ 2) * t) :=
      unitIntervalNeumannHeatSemigroupP0Compl_opNorm_le ht
    have hmul :
        C * ‖unitIntervalNeumannHeatSemigroupP0Compl t ht‖ ≤
          C * Real.exp (-(Real.pi ^ 2) * t) :=
      mul_le_mul_of_nonneg_left hop hC.le
    exact le_trans hsemigroup hmul


/-- Lemma A.1 on the concrete interval once the remaining nonlinear
orbit-comparison frontier has been supplied.

This is the raw-free theorem-level interface used below for Theorem 2.2's
`X^σ_p` local exponential branch.  The proof is definitional after the
spectral-decay discharge above, since `Lemma_A_1` and
`SectorialLocalExponentialRaw` have the same exposed estimate for
`StabilityNorms`. -/
theorem intervalDomain_Lemma_A_1_of_spectralSemigroupOrbitBound
    (p : CM2Params) (N : StabilityNorms intervalDomain)
    (horbit : IntervalDomainSpectralSemigroupOrbitBoundRaw p N) :
    Lemma_A_1 intervalDomain p unitIntervalNeumannSpectrum N :=
  intervalDomain_sectorialLocalExponentialRaw_of_spectralSemigroupOrbitBound
    p N horbit









































































/-! ### Raw-linear Theorem 2.2 sectorial route -/



























































end

end Chemotaxis.Paper3
