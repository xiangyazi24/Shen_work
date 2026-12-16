import Chemotaxis.Paper2.IntervalBFormNegPartStrictPosBarrier

open Filter Topology Set

open Chemotaxis.IntervalDomain
  (intervalDomain intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalConjugatePicard (conjugatePicardLimit)
open Chemotaxis.IntervalMildToClassical
  (mildChemicalConcentration)
open Chemotaxis.IntervalNeumannFullKernel
  (intervalFullSemigroupOperator)
open Chemotaxis.IntervalMildPicardThreshold
  (unitClip unitClip_continuous unitClip_of_mem)
open Chemotaxis.Paper2

noncomputable section

namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart

/-- The squared heat lower barrier
`w(t,x) = exp (-M t) * (S_N(t) f x)^2`. -/
def squareHeatBarrier (M : ℝ) (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (-M * t) * (intervalFullSemigroupOperator t f x) ^ 2

/-- Seed data for the squared heat barrier.  The final field is the initial
comparison `f^2 ≤ u₀`. -/
structure SquareHeatSeed (u₀ f : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn f (Set.Icc (0 : ℝ) 1)
  nonneg : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f y
  pos_somewhere : ∃ y₀ ∈ Set.Icc (0 : ℝ) 1, 0 < f y₀
  square_le_initial : ∀ y ∈ Set.Icc (0 : ℝ) 1, f y ^ 2 ≤ u₀ y





/-- Residual of the linear drift-reaction operator
`∂ₜw - ∂ₓₓw - B ∂ₓw - Cw`. -/
def neumannLinearDriftResidual
    (B C w : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun τ : ℝ => w τ x) t
    - deriv (fun z : ℝ => deriv (fun y : ℝ => w t y) z) x
    - B t x * deriv (fun y : ℝ => w t y) x
    - C t x * w t x

/-- Algebraic core of the squared-barrier residual after using `h_t = h_xx`. -/
def squareHeatResidualCore (M b c h hx : ℝ) : ℝ :=
  -M * h ^ 2 - 2 * hx ^ 2 - 2 * b * h * hx - c * h ^ 2

/-- The completing-the-square estimate:
`-2 hx^2 - 2 b h hx ≤ (A^2 / 2) h^2`, and hence the whole residual core is
nonpositive when `M ≥ A^2/2 + D` and `-c ≤ D`. -/
theorem squareHeatResidualCore_nonpos_of_bounds
    {A D M b c h hx : ℝ}
    (hb : |b| ≤ A) (hc : -c ≤ D) (hM : A ^ 2 / 2 + D ≤ M) :
    squareHeatResidualCore M b c h hx ≤ 0 := by
  unfold squareHeatResidualCore
  have hcross :
      -2 * hx ^ 2 - 2 * b * h * hx ≤ (A ^ 2 / 2) * h ^ 2 := by
    have hcross_b :
        -2 * hx ^ 2 - 2 * b * h * hx ≤ (b ^ 2 / 2) * h ^ 2 := by
      have hsq : 0 ≤ (2 * hx + b * h) ^ 2 :=
        sq_nonneg (2 * hx + b * h)
      nlinarith
    have hA_nonneg : 0 ≤ A := le_trans (abs_nonneg b) hb
    have hb_absA : |b| ≤ |A| := by
      rwa [abs_of_nonneg hA_nonneg]
    have hbsq : b ^ 2 ≤ A ^ 2 := sq_le_sq.mpr hb_absA
    have hh : 0 ≤ h ^ 2 := sq_nonneg h
    have hscale : (b ^ 2 / 2) * h ^ 2 ≤ (A ^ 2 / 2) * h ^ 2 := by
      nlinarith
    linarith
  have hh : 0 ≤ h ^ 2 := sq_nonneg h
  nlinarith












end Chemotaxis.Paper2.BFormPositiveDatumNegPart
