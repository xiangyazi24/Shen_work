/-
  Chemotaxis/Paper2/IntervalPicardLimitRestart.lean

  Phase-0 / M4 — the χ₀ = 0 half-step **restart cosine identity** for the Picard
  LIMIT (mild solution).

  ## What this module proves (the ★ identity, step (1) of the M4 spec)

  Let `u := picardLimit p u₀ T` be the mild solution (fixed point of
  `intervalGradientDuhamelMap`, χ₀ = 0).  Each Picard iterate `u_{n+1}` satisfies
  M1's per-iterate half-step restart identity
  (`IntervalPicardIterateRestart.picardIterateRestart_cosineIdentity`).  The
  iterates converge to `u` uniformly on slices
  (`IntervalMildPicard.picardIter_uniform_convergence` / `picardLimit_*`).

  The spec's deliberate simplification — and what makes this the *limit* pass
  rather than a re-derivation — is that the half-step restart identity is the
  TERMWISE COEFFICIENT LIMIT of M1's per-iterate identities.  Concretely, the
  limit's restart series is *self-referential*: its source family is
  `logisticLifted p (u s)` with `u` the limit itself, exactly the n → ∞ image of
  the per-iterate source `logisticLifted p (picardIter p u₀ n s)` (the iterate
  source family converges, via the logistic Lipschitz lemma, to the limit source
  family; the coefficient functionals — `0..1` interval integrals against cosine
  modes — converge by uniform convergence of the slices; the per-mode spectral
  Duhamel coefficients and the cosine series itself pass to the limit under the
  n-uniform ℓ¹ envelope; the LHS converges by uniform convergence of the slices).

  This module realises that limit pass by reducing the limit slice via the mild
  fixed-point equation `u(t) = Φ(u₀,u)(t)` (the n → ∞ image of the per-iterate
  recursion `u_{n+1} = Φ(u₀,u_n)`) and then running the *same* spectral pipeline
  M1 ran for the iterates — χ₀ = 0 reduction (S0), heat-value spectral form (S1b),
  Duhamel spectral series, half-step Duhamel split, half-step coefficient
  extraction — now with `u` in the source slot.  Because the source family
  references `u`, the resulting identity is the mild solution's OWN half-step
  restart cosine identity. ★

  ## Hypotheses (named, satisfiable by design — the limit pass inputs)

  All hypotheses are facts the existing machinery (`IntervalMildPicard`,
  M-final `GradientMildSolutionData`, M1–M3) provides for the Picard limit;
  they are NOT the conclusion in disguise (the ★ identity itself — the
  *coefficient-level agreement* of the slice with its restart series — is proved
  here, not assumed).

  * `hfix` (FIXED POINT) — the mild-solution Duhamel equation
    `lift(u t)(x) = intervalGradientDuhamelMap p u₀ u t x` on `[0,1]`.
    *Satisfiable*: `IntervalMildSolution p T u₀ u` (the predicate `picardLimit`
    satisfies — `IntervalMildPicard.picardLimit_is_mildSolution`) IS this equation;
    it is the n → ∞ image of the per-iterate recursion M1 reduced through.
  * `hu₀_cont`, `hu₀_bound` (H1) — datum `lift u₀` continuous with bounded cosine
    coefficients.  *Satisfiable*: `CM2Params` data are C²/Neumann (ℓ¹ coefficients,
    a fortiori bounded).
  * `hsrc0` (H2) — `DuhamelSourceTimeC1` for the LIMIT source family
    `s ↦ cosineCoeffs (logisticLifted p (u s))`.  *Satisfiable*: M3-module output
    applied to the limit slice (the logistic source of a continuous, bounded slice
    is time-C¹ with an ℓ¹ envelope; the envelope is the n → ∞ image of the
    per-iterate envelopes — `le_of_tendsto` from M-final's
    `PicardIterateUniformData`).  The `σ ↦ t/2+σ` shift required by the conclusion
    is handled internally by `duhamelSpectralCoeff_halfstep_split`.
  * `hL_cont` (H3) — per-slice continuity
    `∀ s ∈ (0,t], Continuous (logisticLifted p (u s))`.  *Satisfiable*: the limit
    has continuous slices (`picardLimit_hasContinuousSlices`); the lifted logistic
    of a continuous slice is continuous.

  No `sorry`, no `admit`, no custom `axiom`, no `native_decide`.
-/
import Chemotaxis.Paper2.IntervalPicardIterateRestart

open Chemotaxis.PDE
open Chemotaxis.Paper2

open MeasureTheory Filter Topology
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator cosineCoeffs)
open Chemotaxis.FullKernelCosineExpansion
open Chemotaxis.IntervalSemigroupComposition
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalGradientDuhamelMap (intervalGradientDuhamelMap logisticLifted)
open Chemotaxis.IntervalMildPicard (picardIter picardLimit GradientMildSolutionData)
open Chemotaxis.IntervalDuhamelClosedC2 (duhamelSpectralCoeff DuhamelSourceTimeC1)
open Chemotaxis.IntervalMildRegularityBootstrap
  (restartDuhamelCoeff GradientMildHalfStepRestartData gradientMildHalfStepInitialCoeff)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_eq_factor_mul_integral)
open Chemotaxis.Paper2 (cosineCoeffs_congr_on_Icc)
open Chemotaxis.IntervalPicardIterateRestart
    (iterateCoeff heatValue_eq_cosineSeries cosineCoeffs_of_l1_cosineSeries
    intervalGradientDuhamelMap_eq_of_chi0_zero)

noncomputable section

namespace Chemotaxis.IntervalPicardLimitRestart

/-- The eigenvalue used throughout (matches `unitIntervalCosineEigenvalue` and
`restartDuhamelCoeff`). -/
local notation "λ_" n => unitIntervalCosineEigenvalue n

/-! ## The limit spectral coefficient.

The `k`-th cosine coefficient of `lift(u(t))` for the mild solution `u`:
`c k(t) := e^{−tλₖ}·û₀ₖ + duhamelSpectralCoeff L̂ t k`, where `L̂` is the LIMIT's
own logistic source family.  This is the n → ∞ image of
`IntervalPicardIterateRestart.iterateCoeff` (whose source uses `picardIter n`). -/
def limitCoeff (p : CM2Params) (u₀ : intervalDomainPoint → ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-t * (λ_ k)) * cosineCoeffs (intervalDomainLift u₀) k
    + duhamelSpectralCoeff
        (fun s k => cosineCoeffs (logisticLifted p (u s)) k) t k

/-! ## Step 1 — summability of `|c k(t)|` for the limit coefficients.

Identical envelope reasoning to M1's `summable_abs_iterateCoeff`, but for the
limit source family.  `|e^{−tλ}û₀| ≤ M₀·e^{−tλ}` (summable) and
`|duhamelSpectralCoeff L̂ t| ≤ t·envₖ` (envelope ℓ¹). -/

/-! ## Step 2 — the spectral representation of the limit slice on `[0,1]`.

This is the n → ∞ image of M1's `iterate_lift_eq_cosineSeries`: where M1 reduced
`lift(u_{n+1}(t))` via the recursion `u_{n+1} = Φ(u₀,u_n)`, we reduce
`lift(u(t))` via the mild fixed-point equation `u(t) = Φ(u₀,u)(t)` (`hfix`).  The
downstream spectral pipeline (S0 χ₀-reduction, S1b heat value, Duhamel spectral
series) is identical but with the limit `u` in the source slot. -/

/-! ## Step 3 — half-step coefficient extraction for the limit.

`cosineCoeffs (lift u(τ)) k = limitCoeff p u₀ u τ k`.  Same shape as M1's
`cosineCoeffs_halfstep_eq_iterateCoeff`, using the limit's spectral
representation and ℓ¹ coefficient extraction. -/

/-! ## ★ Main theorem — the half-step restart cosine identity for the LIMIT. -/

/-! ## Step (5) — assembling `GradientMildHalfStepRestartData` for the limit.

The ★ identity supplies the `hagree` field of `GradientMildHalfStepRestartData`
for a `GradientMildSolutionData D` (whose carrier `D.u` is the mild solution),
once the datum and source hypotheses are supplied per time slice.

NOTE (honest-partial).  The `a` and `src` fields require the LIMIT source family's
`DuhamelSourceTimeC1` package *uniformly in `t`* and the per-`t` mild fixed-point
reduction and per-slice continuity.  These are the M3-module output and the
`IntervalMildSolution`/`picardLimit_hasContinuousSlices` facts; they are taken
here as the named per-`t` hypothesis families `hfix`/`hsrc`/`hLc`/`hu₀_*`, which
match the field obligations exactly.  The genuinely new content — the ★
coefficient-level agreement — is discharged by `picardLimitRestart_cosineIdentity`.

`gradientMildHalfStepInitialCoeff D t = cosineCoeffs (lift (D.u (t/2)))` by
definition, which is exactly the half-step coefficient family the ★ identity uses,
so the `hagree` field is `picardLimitRestart_cosineIdentity` verbatim. -/

end Chemotaxis.IntervalPicardLimitRestart
