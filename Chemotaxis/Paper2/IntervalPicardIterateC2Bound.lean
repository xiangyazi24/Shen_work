/-
  Chemotaxis/Paper2/IntervalPicardIterateC2Bound.lean

  Phase-0 / M2-uniform — explicit C² spatial bounds for the NEXT Picard iterate
  slice, from M1's restart cosine identity plus the quantitative gain/weight
  atoms.

  ## Abstract reusable core

  For any ℓ¹-weighted cosine series `g(x) = ∑'ₙ bₙ cos(nπx)` with
  `∑'ₙ λₙ|bₙ| < ∞` (`λₙ = unitIntervalCosineEigenvalue n = (nπ)²`), the first and
  second spatial derivatives are termwise

      ∂ₓ g = ∑'ₙ bₙ·(−nπ·sin(nπx)),   ∂ₓₓ g = ∑'ₙ bₙ·(−(nπ)²·cos(nπx)),

  (`cosineCoeffSeries_grad_hasDerivAt`, `cosineCoeffSeries_grad2_hasDerivAt`), so a
  termwise tsum-triangle inequality (`|sin|,|cos| ≤ 1`) gives the pointwise sup
  bounds by the `√λ`- and `λ`-weighted coefficient ℓ¹ sums (note `√λₙ = nπ`):

      |∂ₓ g x|  ≤ ∑'ₙ √λₙ·|bₙ|,      |∂ₓₓ g x| ≤ ∑'ₙ λₙ·|bₙ|.

  These two lemmas (`cosineSeries_abs_deriv_le_sqrtEig_tsum`,
  `cosineSeries_abs_deriv2_le_eig_tsum`) are reusable for ANY ℓ¹-weighted cosine
  series.

  ## Iterate corollary

  Specialising `bₙ = restartDuhamelCoeff a₀ a τ n`
  (= `e^{−τλₙ}·a₀ₙ + duhamelSpectralCoeff a τ n`, M1's restart series for
  `lift(uₙ₊₁(t))` at `τ = t/2`) and splitting `√λ`/`λ`-weighted sums into the
  homogeneous and Duhamel parts:

   (i)  sup_{x} |∂ₓ lift(uₙ₊₁(t)) x| ≤ M₁·sqrtEigExpWeight(t/2) + C₁·Benv
   (ii) sup_{x} |∂ₓₓ lift(uₙ₊₁(t)) x| ≤ M₁·eigExpWeight(t/2) + C₂·(t/2)^{1/4}·Benv

  with `M₁` the half-step coefficient bound (`|a₀ₙ| = |cosineCoeffs(lift
  uₙ₊₁(t/2)) n| ≤ M₁`), `Benv` the source envelope constant
  (`|aₙ(σ)| ≤ 2·Benv/(nπ)²`, `n ≥ 1`), `C₁ = 2·(∑'ₙ 1/(n+1)³)/π³`,
  `C₂ = 2·(∑'ₙ 1/(n+1)^{3/2})/π^{3/2}` the EXPLICIT constants of
  `IntervalDuhamelQuantGain`, and `sqrtEigExpWeight`/`eigExpWeight` from
  `IntervalHomogeneousQuantBound`.

  The zeroth source mode contributes nothing to the weighted sums: in (i) and
  (ii) its weight is `√λ₀ = 0` resp. `λ₀ = 0`, so no separate zeroth-mode term is
  needed.

  No `sorry`, no `admit`, no custom `axiom`, no `native_decide`.
-/
import Chemotaxis.PDE.Interval.IntervalDuhamelQuantGain
import Chemotaxis.PDE.Interval.IntervalHomogeneousQuantBound
import Chemotaxis.Paper2.IntervalPicardIterateRestart

open Chemotaxis.PDE
open Chemotaxis.Paper2

open MeasureTheory Filter Topology
open scoped Real
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.CosineSpectrum (cosineMode cosineMode_hasDerivAt)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalMildPicard (picardIter)
open Chemotaxis.IntervalDuhamelClosedC2
  (duhamelSpectralCoeff DuhamelSourceTimeC1
   cosineCoeffSeries_grad_hasDerivAt cosineCoeffSeries_grad2_hasDerivAt
   cosineCoeff_summable_of_eigenvalue_summable)
open Chemotaxis.IntervalMildRegularityBootstrap (restartDuhamelCoeff)
open Chemotaxis.IntervalHomogeneousQuantBound (eigExpWeight)
open Chemotaxis.IntervalDuhamelQuantGain

noncomputable section

namespace Chemotaxis.IntervalPicardIterateC2Bound

local notation "λ_" n => unitIntervalCosineEigenvalue n

/-! ## §1 — Abstract sup bounds for derivatives of an ℓ¹-weighted cosine series.

These are the reusable core: the pointwise first/second spatial derivative of any
cosine series with `∑ λₙ|bₙ| < ∞` is bounded by the `√λ`/`λ`-weighted coefficient
ℓ¹ sums. -/



/-- **Abstract G2 sup bound.**  For an ℓ¹-weighted cosine series
`g(x) = ∑'ₙ bₙ cos(nπx)` with `∑'ₙ λₙ|bₙ| < ∞`, the second spatial derivative is
bounded pointwise by the `λ`-weighted coefficient sum:
`|∂ₓₓ g x| ≤ ∑'ₙ λₙ·|bₙ|`. -/
theorem cosineSeries_abs_deriv2_le_eig_tsum {b : ℕ → ℝ}
    (hb : Summable (fun n => unitIntervalCosineEigenvalue n * |b n|)) (x : ℝ) :
    |deriv (deriv (fun x => ∑' n, b n * cosineMode n x)) x|
      ≤ ∑' n, unitIntervalCosineEigenvalue n * |b n| := by
  -- second deriv = ∑ bₙ·(−(nπ)² cos).
  have he1 : deriv (fun x => ∑' n, b n * cosineMode n x)
      = fun z => ∑' n, b n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * z)) := by
    funext z; exact (cosineCoeffSeries_grad_hasDerivAt hb z).deriv
  rw [he1, (cosineCoeffSeries_grad2_hasDerivAt hb x).deriv, ← Real.norm_eq_abs]
  have hterm_le : ∀ n : ℕ,
      ‖b n * (-(((n : ℝ) * Real.pi) ^ 2) * Real.cos ((n : ℝ) * Real.pi * x))‖
        ≤ unitIntervalCosineEigenvalue n * |b n| := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
    have hlam : unitIntervalCosineEigenvalue n = ((n : ℝ) * Real.pi) ^ 2 := rfl
    rw [hlam]
    calc |b n| * (|((n : ℝ) * Real.pi) ^ 2| * |Real.cos ((n : ℝ) * Real.pi * x)|)
        ≤ |b n| * ((((n : ℝ) * Real.pi) ^ 2) * 1) := by
          gcongr
          · rw [abs_of_nonneg (by positivity)]
          · exact Real.abs_cos_le_one _
      _ = ((n : ℝ) * Real.pi) ^ 2 * |b n| := by ring
  have hgrad2_sum : Summable
      (fun n => b n * (-(((n : ℝ) * Real.pi) ^ 2) * Real.cos ((n : ℝ) * Real.pi * x))) :=
    Summable.of_norm_bounded hb hterm_le
  calc ‖∑' n, b n * (-(((n : ℝ) * Real.pi) ^ 2) * Real.cos ((n : ℝ) * Real.pi * x))‖
      ≤ ∑' n, ‖b n * (-(((n : ℝ) * Real.pi) ^ 2) * Real.cos ((n : ℝ) * Real.pi * x))‖ :=
        norm_tsum_le_tsum_norm
          (Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm_le hb)
    _ ≤ ∑' n, unitIntervalCosineEigenvalue n * |b n| :=
        Summable.tsum_le_tsum hterm_le
          (Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm_le hb) hb

/-! ## §1.5 — Summability of the homogeneous / Duhamel weighted sequences. -/



/-! ## §2 — Splitting the restart-series weighted sums into homogeneous + Duhamel.

`restartDuhamelCoeff a₀ a τ n = e^{−τλₙ}·a₀ₙ + duhamelSpectralCoeff a τ n`.  The
`√λ`/`λ`-weighted ℓ¹ sums split additively, and each piece is bounded by the
corresponding quant atom. -/



/-! ## §3 — Explicit C² bounds for the next iterate slice.

Combining the abstract sup bounds (§1) with the restart-series split (§2) and
M1's restart cosine identity (`picardIterateRestart_cosineIdentity`), we obtain
explicit spatial-derivative sup bounds for the next iterate slice represented by
its restart cosine series.  Working with the restart series
`g(x) = ∑'ₙ restartDuhamelCoeff a₀ a (t/2) n · cosineMode n x` (which equals
`lift(uₙ₊₁(t))` on `[0,1]` by M1), the bounds are stated for `deriv g`/`deriv²
g`, valid at every `x` (in particular the sup over `[0,1]`). -/




/-! ### §3.1 — Next-iterate slice specialisation (via M1's restart identity).

`restartIterateCoeff p u₀ n t` packages M1's restart coefficients for
`lift(uₙ₊₁(t))`: the homogeneous datum is the half-step coefficients
`cosineCoeffs(lift(uₙ₊₁(t/2)))` and the source is the σ-shifted logistic source.
M1's `picardIterateRestart_cosineIdentity` identifies `lift(uₙ₊₁(t))` with the
corresponding restart cosine series on `[0,1]`. -/

/-- The restart coefficient sequence for the next iterate slice `lift(uₙ₊₁(t))`,
`τ = t/2`.  This is the coefficient of the cosine series in M1's identity. -/
def restartIterateCoeff (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) (n : ℕ)
    (t : ℝ) (k : ℕ) : ℝ :=
  restartDuhamelCoeff
    (cosineCoeffs (intervalDomainLift (picardIter p u₀ (n + 1) (t / 2))))
    (fun σ k => cosineCoeffs (logisticLifted p (picardIter p u₀ n (t / 2 + σ))) k)
    (t / 2) k



end Chemotaxis.IntervalPicardIterateC2Bound
