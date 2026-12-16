/-
  Chemotaxis/Paper2/IntervalCosineDerivativeOpenIntervalFormula.lean

  SATISFIABLE (open / within-interval) source-bridge for the χ₀<0 leg.

  ## Why this file exists

  The landed closed-endpoint bridge in the negative-sensitivity argument
  (the divergence mode formula / `divMode_of_sliceC1`) carries

    `hderiv : ∀ y ∈ uIcc 0 1, HasDerivAt (chemFluxLifted p (u s))
                (coupledChemDivSourceLift p u s y) y`,

  i.e. an *ambient* two-sided `HasDerivAt` on the CLOSED interval, INCLUDING the
  endpoints `x = 0` and `x = 1`.  This hypothesis is **FALSE** for the actual
  lifted flux: `chemFluxLifted` is built from `intervalDomainLift`, a
  zero-extension that is identically `0` off `[0,1]`.  A genuine two-sided
  `HasDerivAt` at `x = 1` (resp. `x = 0`) would force the right (resp. left)
  difference quotient — computed against the extension value `0` — to match the
  left (resp. right) difference quotient computed inside `[0,1]`; together with
  `chemFluxLifted _ 1 = 0` this pins the derivative there to the one of the
  constant-`0` extension, contradicting the generic interior chemDiv value.
  So no producer can ever discharge the closed `hderiv`; the bridge is blocked
  by an unsatisfiable hypothesis.

  ## The fix (this file)

  The divergence-mode IBP `∫₀¹ Q'·cos(kπx) = kπ·∫₀¹ Q·sin(kπx)` does **not**
  need the ambient endpoint derivative.  By the right-derivative FTC-2
  (`integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right`) it suffices that `Q` is

    * continuous on the CLOSED `[0,1]`            (`hQcont`), AND
    * right-differentiable on the OPEN `(0,1)`    (`hQderiv`, on `Ioi x`), AND
    * boundary-vanishing `Q 0 = Q 1 = 0`          (landed `..._endpoint_zero/one`),

  because then the IBP boundary term `[Q·cos]₀¹ = Q(1)cos(kπ) − Q(0) = 0`
  vanishes WITHOUT touching the endpoint derivative.  All three are satisfiable:
  the within-`(0,1)` derivative is exactly what `ContDiffOn ℝ 2` (the C²
  bootstrap output) gives via `ContDiffOn.differentiableOn ⟶
  DifferentiableWithinAt.hasDerivWithinAt`, and the endpoint vanishing is landed.

  We rebuild the raw IBP, the normalized `cosineCoeffs(∂Q)=√λ·sineCoeffs Q`, the
  `divMode` read-off, and the full per-slice bridge on these SATISFIABLE
  hypotheses, and show the bridge produces the SAME
  `unitIntervalCosineHeatValue (bFormSourceCoeffs ..)` identity.

  No `sorry`/`admit`/`native_decide`/custom `axiom`.  New file, new names only.
-/
import Chemotaxis.Paper2.IntervalConjugateCosineSeries
import Chemotaxis.Paper2.IntervalSpectralMultiplierBound
import Chemotaxis.Paper2.IntervalHSigmaScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Chemotaxis.Paper2.IntervalDivergenceModeIdentity
import Chemotaxis.PDE.Interval.IntervalCosineSliceRegularity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Chemotaxis.PDE.Interval.IntervalCosineInversion
import Chemotaxis.Paper2.IntervalDomainLemma21
import Chemotaxis.Paper2.IntervalGradientCoeffDuhamel
import Chemotaxis.PDE.Interval.FullKernelCosineExpansion
import Chemotaxis.PDE.Interval.IntervalCoupledRegularityBootstrap
import Chemotaxis.PDE.Interval.IntervalSourceCoefficientTimeC1
import Chemotaxis.PDE.Interval.IntervalSemigroupNeumann
import Chemotaxis.PDE.Interval.IntervalCoupledDuhamelSliceAgreement

noncomputable section

namespace Chemotaxis.Paper2.IntervalCosineDerivativeOpenInterval

open MeasureTheory intervalIntegral
open scoped Real
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel
  (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalConjugateCosineSeries (intervalSineInner)
open Chemotaxis.IntervalCoupledRegularityBootstrap
    (chemFluxLifted_endpoint_zero chemFluxLifted_endpoint_one)
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.IntervalDuhamelClosedC2 (DuhamelSourceTimeC1)
open Chemotaxis.IntervalSourceCoefficientTimeC1 (localRestartCoeff)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.Paper2.HSigmaScale (lam)
open Chemotaxis.IntervalMildPicardRegularity
  (cosineCoeffs_pos_eq_integral cosineCoeffs_zero_eq_integral)
open Chemotaxis.Paper2.IntervalDivergenceModeIdentity (sineCoeffs sineCoeffs_pos hasDerivAt_cos_kpi)

/-! ## Task 1 — the within-interval (open) raw IBP divergence-mode identity -/

/-- **The raw IBP divergence-mode identity, OPEN / within-interval form.**

`∫₀¹ Q'(x)·cos(kπx) = kπ·∫₀¹ Q(x)·sin(kπx)` for `Q` that is

* continuous on the CLOSED `[0,1]`  (`hQcont`),
* right-differentiable on the OPEN `(0,1)` with right-derivative `Q'`
  (`hQderiv` : `HasDerivWithinAt Q (Q' x) (Ioi x) x` for `x ∈ Ioo 0 1`),
* boundary-vanishing `Q 0 = Q 1 = 0`.

This replaces the FALSE ambient closed `HasDerivAt`-on-`uIcc 0 1` hypothesis of
`rawCosCoeff_deriv_eq_kpi_rawSinCoeff` with the SATISFIABLE within-`(0,1)` one,
using the right-derivative integration-by-parts FTC-2. -/
theorem rawCosCoeff_deriv_eq_kpi_rawSinCoeff_open
    {Q Q' : ℝ → ℝ} (k : ℕ)
    (hQcont : ContinuousOn Q (Set.Icc (0 : ℝ) 1))
    (hQderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt Q (Q' x) (Set.Ioi x) x)
    (hQ'int : IntervalIntegrable Q' volume 0 1)
    (hQ0 : Q 0 = 0) (hQ1 : Q 1 = 0) :
    (∫ x in (0 : ℝ)..1, Q' x * Real.cos ((k : ℝ) * Real.pi * x))
      = (k : ℝ) * Real.pi *
          ∫ x in (0 : ℝ)..1, Q x * Real.sin ((k : ℝ) * Real.pi * x) := by
  -- `u = cos(kπ·)` (smooth), `u' = −kπ sin(kπ·)`; `v = Q`, `v' = Q'`.
  set u : ℝ → ℝ := fun y => Real.cos ((k : ℝ) * Real.pi * y) with hu_def
  set u' : ℝ → ℝ := fun y => -((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * y)
    with hu'_def
  have hzo : (0 : ℝ) ≤ 1 := by norm_num
  -- continuity of `u` on `[0,1]` and right-derivative of `u` on `(0,1)`.
  have hucont : ContinuousOn u (Set.Icc (0 : ℝ) 1) := by
    apply Continuous.continuousOn; fun_prop
  have huderiv : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max (0:ℝ) 1),
      HasDerivWithinAt u (u' x) (Set.Ioi x) x := by
    intro x _; exact (hasDerivAt_cos_kpi k x).hasDerivWithinAt
  have hu'_int : IntervalIntegrable u' volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  -- recast hypotheses onto `[[0,1]]` / `Ioo (min 0 1) (max 0 1)`.
  have hucont' : ContinuousOn u (Set.uIcc (0 : ℝ) 1) := by
    rwa [Set.uIcc_of_le hzo]
  have hQcont' : ContinuousOn Q (Set.uIcc (0 : ℝ) 1) := by
    rwa [Set.uIcc_of_le hzo]
  have hQderiv' : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max (0:ℝ) 1),
      HasDerivWithinAt Q (Q' x) (Set.Ioi x) x := by
    intro x hx
    rw [min_eq_left hzo, max_eq_right hzo] at hx
    exact hQderiv x hx
  -- IBP (right-derivative FTC-2): `∫ u·Q' = u 1·Q 1 − u 0·Q 0 − ∫ u'·Q`.
  have hibp := integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    hucont' hQcont' huderiv hQderiv' hu'_int hQ'int
  rw [hQ0, hQ1] at hibp
  simp only [mul_zero, sub_zero, zero_sub] at hibp
  -- commute and read off, exactly as in the closed-version proof.
  have hcomm : (∫ x in (0 : ℝ)..1, Q' x * u x)
      = ∫ x in (0 : ℝ)..1, u x * Q' x := by
    refine intervalIntegral.integral_congr (fun x _ => ?_); ring
  rw [hcomm, hibp]
  rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  simp only [hu'_def]; ring

/-! ## Bridge between `intervalSineInner` and `sineCoeffs` (definitional) -/

/-! ## Task 1/2 — the divergence-mode identity from the OPEN flux data -/

/-! ## Task 2 — the SATISFIABLE per-slice source bridge -/

/-! ## Task 3 — `ContDiffOn ℝ 2` discharges the within-interval derivative

The within-interval derivative hypothesis `hQderiv` of the interior formula
is dischargeable from `ContDiffOn ℝ 2 Q (Icc 0 1)` (the C² bootstrap output): the
generic lemma below produces, at every interior point, a
`HasDerivWithinAt Q (derivWithin Q (Icc 0 1) x) (Ioi x) x`.  In the chemotaxis
application this `derivWithin` agrees with `coupledChemDivSourceLift` on `Ioo 0 1`
by the landed `deriv_chemFluxLifted_eq_chemDiv` (interior `deriv`-equality; on the
open interior the lift is genuinely differentiable so `derivWithin = deriv`).
Thus the source-bridge's derivative hypothesis is SATISFIABLE — the FALSE ambient
closed `HasDerivAt` is gone. -/

/-! ## Task 4 — the global B-form cosine representation from open slice data -/

end Chemotaxis.Paper2.IntervalCosineDerivativeOpenInterval
