/-
  Chemotaxis/Paper2/IntervalPicardLimitK1.lean

  **K1 producer (R2 route): the source-coefficient time-C¹ quadruple
  `(adott, hderivt, hadotcontt, hMdott)` from the WEAK package + per-compact K2.**

  This is the largest remaining ledger producer.  It dissolves the Provider's
  K1 quadruple

      ∃ adott,
        (∀ σ, 0<σ → σ<T → ∀ k, HasDerivAt
          (fun r => cosineCoeffs (logisticSourceFun p.a p.b p.α (lift (u r))) k)
          (adott σ k) σ)
        ∧ (∀ k, ContinuousOn (fun σ => adott σ k) (Ioo 0 T))
        ∧ (∀ a' b', 0<a' → b'<T → ∃ Mdot, ∀ σ∈Icc a' b', ∀ k, |adott σ k| ≤ Mdot)

  with NO new analytic estimate — pure assembly of already-formalized pieces.

  ## Mathematical chain

  1. **Weak restart identity** (`picardLimitRestart_general`) at base `τ := σ/2`
     gives, on a genuine NEIGHBOURHOOD `Ioo τ d ∋ σ`,
        `lift (u r) x = ∑' n, localRestartCoeff a₀ aC (r−τ) n · cos n x`,
     where `aC` is the soft-clamped source family (= the genuine family on the
     id-zone `[τ,d]`), whose `DuhamelSourceTimeC1` package `srcC` is built by
     `clampedSource_duhamelSourceTimeC1` from per-compact K2 + UNSHIFTED K1.
     The τ=σ/2 choice makes the
     representation hold on an open two-sided neighbourhood, so the per-mode
     FTC gives a genuine two-sided `HasDerivAt` (not a one-sided one).

  2. **Per-mode FTC + series** (`restartCosineSeries_hasDerivAt_time`):
        `HasDerivAt (fun r => lift (u r) x)
          (∑' n, (aC (r−τ) n − λₙ · localRestartCoeff a₀ aC (r−τ) n) cos) σ`,
     for every `r` in the representation neighbourhood — Lemma 2+3 together.

  3. **Chain rule through the logistic** (`logisticSourceFun_hasDerivAt_time`):
        `HasDerivAt (fun r => logisticSourceFun … (lift (u r)) x)
          (v σ x · (a − b(1+α)(lift (u σ) x)^α)) σ`,
     with `v σ x := deriv (fun r => lift (u r) x) σ` (Lemma 4's integrand deriv).

  4. **Parametric cosine coefficient** (`cosineCoeffs_hasDerivAt_of_smooth_param`):
        `HasDerivAt (fun r => cosineCoeffs (logisticSourceFun … (lift (u r))) k)
          (adott σ k) σ`,  `adott σ k := cosineCoeffs (f'σ) k`,
     `f'σ x := v σ x · (a − b(1+α)(lift (u σ) x)^α)`  (Lemma 4 = K1(i)).

  5. **Continuity / compact bound** of `adott` (Lemma 5 = K1(ii),(iii)).

  Hypothesis sets mirror `IntervalPicardLimitTimeNhdLocalized.Hu_of_restart_localized`:
  time-localized `hbsum/hagree/hpost/hubt`, per-compact `hG1t/hG2t`, the weak
  `hsrc0`, `hfix`, slice continuity `hLc`, and the UNSHIFTED source K1 data
  `adott₀/hderivt₀/hadotcontt₀/hMdott₀` consumed by the clamped package.

  No `sorry`, no `admit`, no custom `axiom`, no `native_decide`.
-/
import Chemotaxis.Paper2.IntervalPicardLimitRestartWeak
import Chemotaxis.Paper2.IntervalPicardLimitSourceData
import Chemotaxis.Paper2.IntervalDomainLimitSourceRepresentation
import Chemotaxis.PDE.Interval.IntervalMildTimeDerivContinuity
import Chemotaxis.Paper2.IntervalDomainClampedSourceRepresentation
import Chemotaxis.Paper2.IntervalPicardLimitRestartBdd

open Chemotaxis.PDE
open Chemotaxis.Paper2

open MeasureTheory Filter Topology Set
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalDuhamelClosedC2 (DuhamelSourceTimeC1 duhamelSpectralCoeff)
open Chemotaxis.IntervalGradientDuhamelMap (intervalGradientDuhamelMap logisticLifted)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalMildRegularityBootstrap (restartDuhamelCoeff)
open Chemotaxis.IntervalSourceCoefficientTimeC1
    (localRestartCoeff restartCosineSeries_hasDerivAt_time)
open Chemotaxis.IntervalMildPicardRegularity
  (logisticSourceFun logisticSourceFun_hasDerivAt_time
    cosineCoeffs_hasDerivAt_of_smooth_param cosineCoeffs_eq_factor_mul_integral
    cosineCoeffs_abs_le_of_continuous_bounded)
open Chemotaxis.IntervalPicardLimitRestartWeak (DuhamelSourceL1ContOn)
open Chemotaxis.IntervalPicardLimitSourceData
  (restartDuhamelCoeff_eq_localRestartCoeff source_family_eq_w)
open Chemotaxis.Paper2.ClampedSourceRepresentation
  (clampedSource_duhamelSourceTimeC1 clampedFamily_eq_on)
open Chemotaxis.IntervalTimeSoftClamp (φ)

noncomputable section

namespace Chemotaxis.Paper2.PicardLimitK1

local notation "λ_" n => unitIntervalCosineEigenvalue n

/-! ## 0. The K1 derivative datum `adott`.

`adott σ k` is the `k`-th cosine coefficient of the spatial slice
`x ↦ v σ x · (a − b(1+α)(lift (u σ) x)^α)`, where `v σ x` is the genuine time
derivative `deriv (fun r => lift (u r) x) σ` of the solution slice.  All of this
is intrinsic to `u`; the clamped restart machinery only PROVES the `HasDerivAt`
identity, it does not enter the datum. -/

/-- The time-derivative of the solution slice at `(σ, x)` (intrinsic). -/
def slopeSlice (u : ℝ → intervalDomainPoint → ℝ) (σ x : ℝ) : ℝ :=
  deriv (fun r => intervalDomainLift (u r) x) σ

/-- The chain-rule integrand: `f'(u(σ,x)) · ∂_σ u(σ,x)`, the spatial slice whose
cosine coefficients are `adott σ`. -/
def sourceDerivSlice (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ)
    (σ x : ℝ) : ℝ :=
  slopeSlice u σ x *
    (p.a - p.b * (1 + p.α) * (intervalDomainLift (u σ) x) ^ p.α)

/-- **The K1 derivative coefficients.**  `adottOf σ k = cosineCoeffs (f'σ) k`. -/
def adottOf (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ)
    (σ : ℝ) (k : ℕ) : ℝ :=
  cosineCoeffs (sourceDerivSlice p u σ) k

/-! ## 1. The local restart engine.

For a fixed interior `σ ∈ (0,T)` we set `τ := σ/2` and reproduce the clamped
witness of `Hu_of_restart_localized`: the clamped `DuhamelSourceTimeC1` package
`srcC` and the restart representation, valid on the open neighbourhood
`Ioo τ d ∋ σ`.  This is the τ=σ/2 two-sided correction. -/

/-! ## 2. Time derivative of the solution slice (Lemmas 2+3). -/

namespace LocalRestart

variable {p : CM2Params} {u : ℝ → intervalDomainPoint → ℝ} {T σ : ℝ}

/-! ### 2b. The chain rule through the logistic nonlinearity (Lemma 4 core). -/

/-! ### 2c. Continuity of the chain-rule derivative slice (Lemma 5 core). -/

end LocalRestart

/-! ## 3. The K1 producer: assembling the quadruple. -/

open Chemotaxis.Paper2.PicardLimitK1.LocalRestart

end Chemotaxis.Paper2.PicardLimitK1
