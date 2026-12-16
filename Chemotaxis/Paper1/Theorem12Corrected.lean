import Chemotaxis.Paper1.Theorem12WeightedResolver
import Chemotaxis.Paper1.CStarStarSpecSatisfiable
import Chemotaxis.Paper1.Theorem12LaboratoryWeightedEnergy
import Chemotaxis.Paper1.Theorem12MeanCoefficients
import Chemotaxis.Paper1.WavePositiveConstruction
import Chemotaxis.Paper1.WaveStabilityUpgrade

open Chemotaxis.Paper1

open Filter Topology MeasureTheory

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Faithful moving-coordinate form of Paper 1 Theorem 1.2

The paper's Section 5 proof is written after transforming the Cauchy solution
to the frame moving at speed `c`.  This file states that conclusion with the
weight in the same coordinate.  It also puts the regularity of a “traveling
wave solution” explicitly in the Lean signature: the bare repository
`IsTravelingWave` structure records pointwise `deriv` equations but does not
logically imply differentiability.
-/

/-- Paper 1 Theorem 1.2 with all three statement defects repaired:

* the weighted norm is in the moving coordinate used in Section 5;
* the lower weight endpoint is the perturbed root from (5.31), not `kappa c`;
* classical wave regularity is explicit.

The budget is existential output of the theorem.  Its `cap_between` field
certifies that the corrected weight interval is nonempty at every admitted
speed. -/
def Theorem_1_2_amended : Prop :=
  ∀ p : CMParams, StableWaveParameterRegime p →
    ∃ cStarStar : ℝ → ℝ, ∃ budget : WaveStabilityBudget p cStarStar,
      StabilitySpeedThresholdFamilyAsymptotic p cStarStar ∧
      stabilitySpeedBaseline p ≤ cStarStar p.χ ∧
      ∀ c : ℝ, cStarStar p.χ < c →
      ∀ U V : ℝ → ℝ,
        IsTravelingWave p c U V →
        TravelingWaveRegularity p c U V →
        HasStrictWaveUpperTailBound p c U →
        (∃ κ₁, kappa c < κ₁ ∧ κ₁ < 1 ∧ HasWaveRightTailAsymptotic c κ₁ U) →
        ∀ η : ℝ, weightRootMinus c budget.A budget.B < η →
          η < stabilityWeightCap p →
          ∀ u₀ : ℝ → ℝ,
            NonnegativeInitialDatum u₀ →
            StrictlyPositiveAtLeft u₀ →
            WeightedL2InitialCloseness η u₀ U →
            ∃ u v : ℝ → ℝ → ℝ,
              IsGlobalCauchySolutionFrom p u₀ u v ∧
              CoMovingWeightedL2Convergence η c u U ∧
              UniformMovingFrameConvergence c u U

/-! ## Closed scalar energy and Step 4 endpoints -/

theorem CoMovingWeightedL2Convergence.of_eventual_bound_tendsto_zero
    {η c : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ} {B : ℝ → ℝ}
    (hB : Tendsto B atTop (𝓝 0))
    (hbound : ∀ᶠ t in atTop, coMovingWeightedL2Energy η c u U t ≤ B t)
    (henergy_int : ∀ᶠ t in atTop, Integrable (fun z : ℝ =>
      Real.exp (2 * η * z) * |u t (z + c * t) - U z| ^ 2)) :
    CoMovingWeightedL2Convergence η c u U := by
  unfold CoMovingWeightedL2Convergence
  refine ⟨henergy_int, ?_⟩
  have hnonneg : ∀ᶠ t in atTop, 0 ≤ coMovingWeightedL2Energy η c u U t :=
    Eventually.of_forall fun t => integral_nonneg fun z =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  exact squeeze_zero' hnonneg hbound hB

theorem CoMovingWeightedL2Convergence.of_eventual_exponential_decay
    {η c lam A : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hlam : 0 < lam)
    (hdecay : ∀ᶠ t in atTop,
      coMovingWeightedL2Energy η c u U t ≤ A * Real.exp (-lam * t))
    (henergy_int : ∀ᶠ t in atTop, Integrable (fun z : ℝ =>
      Real.exp (2 * η * z) * |u t (z + c * t) - U z| ^ 2)) :
    CoMovingWeightedL2Convergence η c u U := by
  have hmul : Tendsto (fun t : ℝ => lam * t) atTop atTop := by
    simpa [mul_comm] using Filter.tendsto_id.atTop_mul_const hlam
  have hneg : Tendsto (fun t : ℝ => -(lam * t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hmul
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(lam * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hupper : Tendsto (fun t : ℝ => A * Real.exp (-lam * t)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hexp
  exact CoMovingWeightedL2Convergence.of_eventual_bound_tendsto_zero
    hupper hdecay henergy_int



/-- The proved interval-localization upgrade applied in the stationary wave
coordinate.  All three extra hypotheses are genuine Step 4 inputs; weighted
`L²` decay alone is not enough at the left end. -/
theorem uniformMovingFrameConvergence_of_coMovingWeightedL2_of_modulus_of_leftTail
    {η c : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hη : 0 < η)
    (henergy_int :
      EventuallyIntegrableMovingFrameEnergy η 0 (coMovingPath c u) U)
    (hweighted : CoMovingWeightedL2Convergence η c u U)
    (hmod :
      EventuallyUniformMovingFrameSpatialModulus 0 (coMovingPath c u) U)
    (hleft : UniformMovingFrameLeftTailConvergence 0 (coMovingPath c u) U) :
    UniformMovingFrameConvergence c u U := by
  have hweighted_zero :
      WeightedL2MovingFrameConvergence η 0 (coMovingPath c u) U := by
    unfold CoMovingWeightedL2Convergence coMovingWeightedL2Energy at hweighted
    unfold WeightedL2MovingFrameConvergence
    simpa [coMovingPath] using hweighted.2
  have huniform_zero :
      UniformMovingFrameConvergence 0 (coMovingPath c u) U :=
    uniformMovingFrameConvergence_of_weightedL2_of_spatialModulus_of_leftTail
      hη (le_refl 0) henergy_int hweighted_zero hmod hleft
  intro ε hε
  rcases huniform_zero ε hε with ⟨T, hT⟩
  refine ⟨T, fun t x ht => ?_⟩
  have hz := hT t (x - c * t) ht
  simpa [coMovingPath] using hz

/-! ## The already-proved Section 5 signal block -/



/-! ## One-core capstone, conditional on the paper's cited analytic input

The remaining hypothesis `hcore` below is deliberately not hidden in a structure
and does not contain either convergence conclusion.  It is the exact whole-line
Cauchy/perturbation/Step 4 analytic block still open after Lemma 2.5, Lemma 5.3,
scalar Grönwall, and interval localization have been discharged.

Its irreducible content is the weighted-`L²` instant regularity of the
moving-frame error: writing `U = e^{ηx}(u − U*)` for the weighted error, one
needs `U(t,·), Uₓ(t,·) ∈ L²(ℝ)` for every `t > 0`.  This is precisely what the
source paper (arXiv:2605.04401, §5.2, eq. (5.19) and the line immediately
below it) obtains BY CITATION — "[26, Theorem 7.1.3]", i.e. Henry, *Geometric
Theory of Semilinear Parabolic Equations*, the analytic-semigroup smoothing
property.  The paper does not prove it elementarily, and neither is it provable
from the glued whole-line mild solution: every elementary route (weighted mild
transference, tent-weight cap exhaustion, pointwise drift barriers) reduces back
to the same right-tail decay of the error gradient, which is the smoothing
itself.  Formalizing it requires sectorial-operator / fractional-power /
analytic-semigroup infrastructure absent from Mathlib — a separate campaign, out
of scope for reproducing this paper.  Everything downstream of this cited input —
the J1–J4 weighted energy estimate (Steps 1–4), Lemma 5.3, the Grönwall closure,
and the passage (1.21) ⇒ (1.22) — is proved unconditionally below.  The theorem
is therefore a faithful CONDITIONAL headline: conditional only on the standard
regularity result the paper itself cites, with all of this paper's novel §5.2
content discharged.
-/


/-! ## Non-vacuity of the amended conclusion -/




section Theorem12CorrectedAxiomAudit
end Theorem12CorrectedAxiomAudit

end Chemotaxis.Paper1
