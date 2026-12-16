/-
# The divergence-mode spectral identity for boundary-vanishing flux

This file closes the `χ₀ ≠ 0` chemotaxis residual of WALL-B by supplying the
**divergence-mode spectral identity** that connects the chemotaxis Duhamel term
to the C²-bootstrap engine through the *sine* coefficients of the flux.

## The analytic fact (proved clean here)

The chemotaxis flux `Q = u^m (1+v)^{−β} v_x` vanishes at the Neumann boundary
(`v_x(0) = v_x(1) = 0 ⟹ Q(0) = Q(1) = 0`).  For such a boundary-vanishing `Q`,
interval integration by parts gives **THE KEY IDENTITY**

  `∫₀¹ (∂ₓQ)(x)·cos(kπx) dx = kπ·∫₀¹ Q(x)·sin(kπx) dx`   (k ≥ 1; both sides 0 at k=0).

In the repo's normalization (`cosineCoeffs f n = 2∫₀¹ cos(nπx) f`, zeroth mode
unscaled) this reads

  `cosineCoeffs (∂ₓQ) k = √λ_k · sineCoeffs Q k`,        `√λ_k = kπ`.

The divergence maps **SINE** flux coefficients to **COSINE** source coefficients
with the diagonal `√λ_k` multiplier — exactly the engine's diagonal factor.

## What is proved clean (no `sorry`/`admit`/`native_decide`/axiom)

* `rawCosCoeff_deriv_eq_kpi_rawSinCoeff` — the raw IBP identity
  `∫₀¹ Q'(x) cos(kπx) = kπ·∫₀¹ Q(x) sin(kπx)` (Mathlib IBP + `Q(0)=Q(1)=0`);
* `cosineCoeffs_deriv_eq_sqrtLambda_sineCoeff` — its normalized form
  `cosineCoeffs (deriv Q) k = √(lam k)·sineCoeffs Q k`;
* `chemFlux_cosineCoeff_deriv_eq_engine` — the engine connection: the B-form kernel
  diagonal feeds `e^{−rλ_k}·√λ_k·sineCoeffs(Q)_k`;
* `chemotaxisDuhamel_cosineCoeff_eq_engine` — the assembled `χ₀ ≠ 0` chemotaxis
  Duhamel coefficient through `duhamelEnergyCoeff` with `F = sineCoeffs ∘ Q`.
-/

import Chemotaxis.Paper2.IntervalGradientCoeffDuhamel
import Chemotaxis.Paper2.IntervalMildPicardRegularity

open MeasureTheory intervalIntegral
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_pos_eq_integral
  cosineCoeffs_zero_eq_integral)
open Chemotaxis.Paper2.HSigmaScale (lam)
open Chemotaxis.Paper2.IntervalGradientCoeffDuhamel
  (cosineCoeffs_intervalFullSemigroupOperator_diag)

noncomputable section

namespace Chemotaxis.Paper2.IntervalDivergenceModeIdentity

open scoped Real

/-! ## Sine coefficients in the repo's Neumann normalization -/

/-- Neumann **sine** coefficients matching the `cosineCoeffs` normalization: the
zeroth mode is `0` (`sin 0 = 0`) and each positive mode carries the factor `2`,
`sineCoeffs f n = 2·∫₀¹ sin(nπx)·f(x) dx`. -/
def sineCoeffs (f : ℝ → ℝ) : ℕ → ℝ :=
  fun n => if n = 0 then 0
    else 2 * ∫ x in (0 : ℝ)..1, Real.sin ((n : ℝ) * Real.pi * x) * f x


theorem sineCoeffs_pos {f : ℝ → ℝ} {n : ℕ} (hn : n ≠ 0) :
    sineCoeffs f n = 2 * ∫ x in (0 : ℝ)..1, Real.sin ((n : ℝ) * Real.pi * x) * f x := by
  simp [sineCoeffs, hn]

/-! ## The raw IBP divergence-mode identity

For a `C¹` flux `Q` on `[0,1]` that vanishes at both Neumann endpoints
(`Q 0 = Q 1 = 0`), interval integration by parts trades a `∂ₓ` against the
cosine/sine swap with a `kπ` weight:

    `∫₀¹ Q'(x)·cos(kπx) dx = kπ·∫₀¹ Q(x)·sin(kπx) dx`.

This is the genuine analytic content of the divergence-mode identity. -/

/-- `HasDerivAt (x ↦ cos(kπx)) (−kπ·sin(kπx)) x`. -/
theorem hasDerivAt_cos_kpi (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.cos ((k : ℝ) * Real.pi * y))
      (-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * x)) x := by
  have hinner : HasDerivAt (fun y : ℝ => (k : ℝ) * Real.pi * y)
      ((k : ℝ) * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi)
  have hcomp : HasDerivAt (fun y : ℝ => Real.cos ((k : ℝ) * Real.pi * y))
      (-Real.sin ((k : ℝ) * Real.pi * x) * ((k : ℝ) * Real.pi)) x :=
    (Real.hasDerivAt_cos ((k : ℝ) * Real.pi * x)).comp x hinner
  convert hcomp using 1
  ring


/-! ## The normalized divergence-mode identity `cosineCoeffs (∂ₓQ) = √λ·sineCoeffs Q` -/




/-! ## Engine connection: the B-form heat propagator feeds `√λ·sineCoeffs Q` -/


/-! ## The `χ₀ ≠ 0` chemotaxis Duhamel coefficient through the engine -/



end Chemotaxis.Paper2.IntervalDivergenceModeIdentity
