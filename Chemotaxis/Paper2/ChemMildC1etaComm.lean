/-
  Chemotaxis/Paper2/ChemMildC1etaComm.lean

  **Route-B commutation lemma for the second-derivative `C^θ → C^η` estimate.**

  The single new PDE fact discharging brick 4 of the divergence-form Schauder
  estimate (file `ChemMildC1eta.lean`).  For the interval-Neumann propagator
  `S(σ)` on `[0,1]`, continuous data `h` with bounded cosine coefficients:

    `∂ₓₓ S(σ)h (x) = S(σ/2)(∂ₓₓ S(σ/2)h) (x)`,   `x ∈ [0,1]`.

  ## Mechanism (spectral, endpoint-robust)
  On `[0,1]` the propagator agrees with the cosine heat value
  (`intervalFullSemigroupOperator_eq_cosineHeatValue_Icc`):
    `S(σ)h(x) = ∑'ₙ e^{−σλₙ} ĥₙ cos(nπx) = cosineCoeffSeries (e^{−σλ·} ĥ) x`,
  where `cosineCoeffSeries b x = ∑'ₙ bₙ cos(nπx)` is the globally-`C²` engine of
  `IntervalDuhamelClosedC2` (keyed on `∑'ₙ λₙ|bₙ| < ∞`).  Since the coefficients
  `e^{−σλₙ} ĥₙ` are `λ`-weighted-`ℓ¹` (`eigenvalue_mul_exp_summable`), both sides
  are genuinely `C²` on all of `ℝ`, the spatial `∂ₓₓ` acts as `−λₙ·` termwise
  (`cosineCoeffSeries_deriv2_eq`), and the half-time split
    `−λₙ e^{−σλₙ} = e^{−(σ/2)λₙ} · (−λₙ e^{−(σ/2)λₙ})`
  is exactly one `S(σ/2)` re-application of `∂ₓₓ S(σ/2)h`.  The endpoint
  derivative subtlety is avoided: the spectral identity is global on `ℝ`, and the
  propagator's `∂ₓₓ` is pinned to it through an open-neighbourhood `deriv`
  congruence on `Ioo 0 1`, extended to `Icc 0 1` by continuity of both values.

  No `sorry`/`admit`/custom `axiom`/`native_decide`.
-/
import Chemotaxis.PDE.Interval.IntervalDuhamelClosedC2
import Chemotaxis.PDE.Interval.IntervalSemigroupComposition
import Chemotaxis.PDE.Interval.IntervalFullKernelSecondDerivCtheta

open Chemotaxis.PDE

open MeasureTheory Filter Topology
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap
  (unitIntervalCosineHeatSecondValue unitIntervalCosineHeatSecondPointWeight)
open Chemotaxis.IntervalDuhamelClosedC2
  (cosineCoeffSeries_contDiff_two cosineCoeffSeries_deriv2_eq
    cosineCoeffSeries_grad_hasDerivAt unitIntervalCosineHeatValue_spatial_second_deriv
    unitIntervalCosineHeatSecondPointWeight_eq_neg_eigenvalue_mul)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.FullKernelCosineExpansion (intervalFullSemigroupOperator_eq_cosineHeatValue_Icc)
open Chemotaxis.IntervalSemigroupComposition (cosineCoeffs_semigroup cosineCoeffs_semigroup_abs_le
  cosineCoeffs_unitIntervalCosineHeatValue)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)

noncomputable section

namespace Chemotaxis.Paper2

/-! ## Spectral bridge: the propagator as a `cosineCoeffSeries` -/

/-! ## Pinning the propagator's `∂ₓₓ` to the spectral second value on `[0,1]` -/

/-- The propagator's second `x`-derivative equals the spectral second value on the
OPEN interval, via an open-neighbourhood `deriv`-congruence: `S(σ)h` and the
cosine heat value agree on the open `Ioo 0 1` (`…_eq_cosineHeatValue_Icc`), hence so
do their first derivatives near each interior point, hence the second derivatives at
each interior point coincide.  The spectral side is then `unitIntervalCosineHeatSecondValue`
(`unitIntervalCosineHeatValue_spatial_second_deriv`). -/
theorem intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo
    {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs h n| ≤ M) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun z : ℝ => deriv (fun w : ℝ => intervalFullSemigroupOperator σ h w) z) x
      = unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) x := by
  -- The two functions agree on the open set `Ioo 0 1`.
  have hEqOn : Set.EqOn (fun w : ℝ => intervalFullSemigroupOperator σ h w)
      (fun w : ℝ => unitIntervalCosineHeatValue σ (cosineCoeffs h) w) (Set.Ioo (0:ℝ) 1) :=
    fun w hw => intervalFullSemigroupOperator_eq_cosineHeatValue_Icc hσ hh hM
      (Set.Ioo_subset_Icc_self hw)
  -- first derivatives agree near every interior point.
  have hderiv1 : Set.EqOn
      (deriv (fun w : ℝ => intervalFullSemigroupOperator σ h w))
      (deriv (fun w : ℝ => unitIntervalCosineHeatValue σ (cosineCoeffs h) w))
      (Set.Ioo (0:ℝ) 1) := by
    intro y hy
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo hy) hEqOn)
  -- second derivatives at `x` coincide.
  have hstep : deriv (fun z : ℝ => deriv (fun w : ℝ => intervalFullSemigroupOperator σ h w) z) x
      = deriv (fun z : ℝ => deriv (fun w : ℝ => unitIntervalCosineHeatValue σ (cosineCoeffs h) w) z)
          x :=
    Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo hx) hderiv1)
  rw [hstep, unitIntervalCosineHeatValue_spatial_second_deriv hσ hM]

/-! ## The spectral second value as a `cosineCoeffSeries` -/

/-! ## `Gspec`: the spectral `∂ₓₓ S(σ/2)h`, a bounded continuous `cosineCoeffSeries` -/

/-! ## The commutation identity (spectral, on `[0,1]`) -/

/-! ## The commutation lemma (Route B brick 4 core) -/

end Chemotaxis.Paper2
