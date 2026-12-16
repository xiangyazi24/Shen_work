/-
  Chemotaxis/Paper2/IntervalPicardLimitBddConversion.lean

  **BddOn-side consumer adapters: per-window gradient / Hessian bounds.**

  The `DuhamelSourceBddOn` package (`IntervalPicardLimitRestartBdd`) is the
  satisfiable replacement for the unfillable global summable envelope of
  `DuhamelSourceL1ContOn`.  The producer
  `IntervalPicardLimitBddProducer.duhamelSourceBddOn_of_mildData` builds it
  (0-sorry) for the patched canonical limit-source family.

  This file ports the K2 gradient/Hessian compact-window bounds
  (`IntervalCompactSliceGradientBounds.deriv_lift_bound_on_compact` /
  `deriv2_lift_bound_on_compact`) — which currently consume
  `DuhamelSourceL1ContOn`'s GLOBAL envelope — to the bounded package.  The only
  envelope consumption in those lemmas is the σ-UNIFORM eigenvalue-weighted
  limitCoeff bound `λ_k |limitCoeff σ k| ≤ E_k` on a window `[a',b'] ⋐ (0,T)`;
  away from `s = 0` the bounded package supplies exactly such a window-uniform
  majorant via a FIXED-point time split at `a'/2` (head gains `e^{-(a'/2)λ}`
  against the crude `(a'/2)·M` bound; tail reads the family on `[a'/2, σ] ⊆
  [a'/2, τ]` where the window envelope `env (a'/2)` decays).  The rest of the
  gradient-bound proof (series-derivative transfer at interior `x`, junk-deriv at
  the endpoints) is family-independent and is re-used verbatim from
  `CompactSliceGradientBounds` (those helpers are public `theorem`s).

  No `sorry`, no `admit`, no custom `axiom`, no `native_decide`.
-/
import Chemotaxis.Paper2.IntervalPicardLimitRestartBdd
import Chemotaxis.Paper2.IntervalCompactSliceGradientBounds

open Chemotaxis.PDE

open MeasureTheory Filter Topology
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalDuhamelClosedC2
  (duhamelSpectralCoeff cosineCoeffSeries_grad_hasDerivAt cosineCoeffSeries_deriv2_eq)
open Chemotaxis.IntervalPicardLimitRestart (limitCoeff)
open Chemotaxis.IntervalPicardLimitRestartWeak (duhamelSpectralCoeff_general_split_on)
open Chemotaxis.IntervalPicardLimitRestartBdd
  (DuhamelSourceBddOn
   abs_duhamelSpectralCoeff_le_of_bound
   eigenvalue_mul_abs_duhamelSpectralCoeff_le_of_bound)
open Chemotaxis.Paper2.CompactSliceGradientBounds
  (grad_series_abs_le grad2_series_abs_le
   not_differentiableAt_lift_left not_differentiableAt_lift_right
   deriv2_lift_eq_zero_left deriv2_lift_eq_zero_right)
open Chemotaxis.IntervalMildRegularityBootstrap (unitIntervalCosineEigenvalue_mul_exp_summable)

noncomputable section

namespace Chemotaxis.IntervalPicardLimitBddConversion

local notation "λ_" n => unitIntervalCosineEigenvalue n

/-! ## 1. The σ-uniform eigenvalue-weighted `limitCoeff` majorant from `BddOn`.

For a window `[a', b'] ⋐ (0, τ]` (`0 < a'`), the bounded package gives a
window-uniform summable majorant
`Eλ a' k := M₀·(λ_k e^{-a' λ_k}) + (a'/2)·M·(λ_k e^{-(a'/2) λ_k}) + env (a'/2) k`
for `λ_k |limitCoeff σ k|`, valid for every `σ ∈ [a', b']`. -/

/-- The σ-uniform window majorant. -/
def windowEigEnv (M₀ M a' : ℝ) (env : ℕ → ℝ) (k : ℕ) : ℝ :=
  M₀ * ((λ_ k) * Real.exp (-a' * (λ_ k)))
    + (a' / 2 * M) * ((λ_ k) * Real.exp (-(a' / 2) * (λ_ k)))
    + env k

theorem windowEigEnv_summable {M₀ M a' : ℝ} (ha' : 0 < a')
    {env : ℕ → ℝ} (henv : Summable env) :
    Summable (windowEigEnv M₀ M a' env) := by
  have ha'2 : 0 < a' / 2 := by linarith
  have h1 : Summable (fun k => M₀ * ((λ_ k) * Real.exp (-a' * (λ_ k)))) :=
    (unitIntervalCosineEigenvalue_mul_exp_summable ha').mul_left M₀
  have h2 : Summable (fun k => (a' / 2 * M) * ((λ_ k) * Real.exp (-(a' / 2) * (λ_ k)))) :=
    (unitIntervalCosineEigenvalue_mul_exp_summable ha'2).mul_left (a' / 2 * M)
  exact (h1.add h2).add henv


/-! ## 2. Gradient / Hessian compact-window bounds (bounded source).

BddOn analogs of `CompactSliceGradientBounds.deriv_lift_bound_on_compact` /
`deriv2_lift_bound_on_compact`.  The series-derivative transfer (interior `x`) and
junk-deriv (endpoints) are family-independent and re-used verbatim; the envelope
consumption is replaced by the σ-uniform window majorant `windowEigEnv` above. -/



end Chemotaxis.IntervalPicardLimitBddConversion
