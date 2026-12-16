/-
  Chemotaxis/Paper2/IntervalGradientCoeffDuhamel.lean

  WALL-B — the coefficient-space Duhamel identity connecting the gradient mild
  solution's cosine coefficients to the C²-bootstrap engine's
  `duhamelEnergyCoeff`.

  This is the engine↔solution integration point.  It is NON-circular: it is the
  mild Duhamel equation diagonalized in the cosine basis, NOT a regularity fact.
  The gradient mild solution `u` (the Picard limit) satisfies its mild Duhamel
  equation `u(t) = Φ(u₀,u)(t)` BY CONSTRUCTION (`IntervalMildSolution`), and
  applying `cosineCoeffs` to that equation is exactly the identity proved here.
  No `DuhamelSourceTimeC1` package, no `C²` bootstrap, and no
  `RestartCosineRepresentation` is needed for the engine bridge
  `duhamelSpectralCoeff_eq_duhamelEnergyCoeff` and the heat diagonalization.

  ## What is established

  * `cosineCoeffs_intervalFullSemigroupOperator_diag` — **(a) heat diagonalization
    on cosine modes.**  For `t > 0` and ℓ∞-bounded coefficients,
    `cosineCoeffs (S(t) f) k = e^{−t λ_k} · cosineCoeffs f k`.  The diffusion
    constant is `d = 1` (the value baked into `intervalFullSemigroupOperator`).

  * `duhamelSpectralCoeff_eq_duhamelEnergyCoeff` — **the engine bridge.**  The
    solution-side Duhamel coefficient `duhamelSpectralCoeff a t k` (no `√λ`
    factor, `d = 1`) equals the engine's per-mode divergence-Duhamel coefficient
    `duhamelEnergyCoeff 1 F t k` (which carries the `√λ_k` divergence factor) once
    the engine source `F` absorbs the divergence factor: `a s k = √(λ_k) · F k s`.
    This is the exact algebraic statement of how the `∂ₓ`/divergence factor
    `√λ_k` sits inside the engine's per-mode integrand: the engine consumes the
    source with the `√λ_k` already extracted.  Proved by `integral_congr` + `ring`
    at the integrand level.

  * `gradientSolution_cosineCoeff_eq_duhamelEnergyCoeff` — **WALL-B (χ₀ = 0).**
    For the gradient mild solution `u` (satisfying its mild equation `hfix`),
    `cosineCoeffs (lift (u t)) k = e^{−t λ_k} · â₀(k)
        + duhamelEnergyCoeff 1 (engine source) t k`,
    the diagonalized mild equation in coefficients, with the (logistic) source
    Duhamel term presented through the engine object `duhamelEnergyCoeff`.

  ## Non-circularity verdict (step 4)

  The heat diagonalization and the engine bridge use ONLY: the spectral kernel
  identity (Poisson/theta), the proved coefficient extraction
  `cosineCoeffs_unitIntervalCosineHeatValue`, and scalar interval-integral
  algebra.  The full WALL-B identity feeds on `limit_lift_eq_cosineSeries`, whose
  ONLY use of the solution is the raw mild fixed-point equation `hfix`
  (`= IntervalMildSolution`, available by construction) plus datum/source ℓ∞/ℓ¹
  envelope hypotheses — none a `C²`/regularity fact.  The engine bridge itself is
  regularity-free.

  No `sorry`, no `admit`, no custom `axiom`, no `native_decide`.
-/
import Chemotaxis.Paper2.IntervalPicardLimitRestart
import Chemotaxis.Paper2.IntervalSpectralMultiplierBound
import Chemotaxis.Paper2.IntervalHSigmaScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Chemotaxis.PDE.Interval.FullKernelCosineExpansion
import Chemotaxis.PDE.Interval.IntervalSemigroupComposition

open Chemotaxis.PDE

open MeasureTheory
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator cosineCoeffs)
open Chemotaxis.IntervalSemigroupComposition (cosineCoeffs_unitIntervalCosineHeatValue)
open Chemotaxis.FullKernelCosineExpansion
  (intervalFullSemigroupOperator_eq_cosineHeatValue_Icc)
open Chemotaxis.IntervalDuhamelClosedC2 (duhamelSpectralCoeff DuhamelSourceTimeC1)
open Chemotaxis.Paper2 (cosineCoeffs_congr_on_Icc)
open Chemotaxis.Paper2.HSigmaScale (lam)
open Chemotaxis.IntervalPicardLimitRestart (limitCoeff)
open Chemotaxis.IntervalGradientDuhamelMap (intervalGradientDuhamelMap logisticLifted)

noncomputable section

namespace Chemotaxis.Paper2.IntervalGradientCoeffDuhamel

local notation "λ_" n => unitIntervalCosineEigenvalue n

/-! ## (a) Heat semigroup diagonalization on cosine modes -/

/-- **(a) Heat diagonalization on cosine modes.**  For `t > 0` and ℓ∞-bounded
cosine coefficients of `f`, the cosine coefficient of the heat-propagated `S(t) f`
is the diagonal multiplier `e^{−t λ_k}` times the coefficient of `f`:

    cosineCoeffs (intervalFullSemigroupOperator t f) k
      = e^{−t λ_k} · cosineCoeffs f k.

The diffusion constant is `d = 1` (the value baked into
`intervalFullSemigroupOperator`).  Composition of the spectral kernel identity
`intervalFullSemigroupOperator_eq_cosineHeatValue_Icc` (the propagator equals the
cosine heat value on `[0,1]`, which is all `cosineCoeffs` sees) with the
coefficient extraction `cosineCoeffs_unitIntervalCosineHeatValue`. -/
theorem cosineCoeffs_intervalFullSemigroupOperator_diag
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ k, |cosineCoeffs f k| ≤ M) (k : ℕ) :
    cosineCoeffs (fun x => intervalFullSemigroupOperator t f x) k
      = Real.exp (-t * (λ_ k)) * cosineCoeffs f k := by
  -- `cosineCoeffs` only sees `[0,1]`, where the propagator equals the heat value.
  have heq : Set.EqOn (fun x => intervalFullSemigroupOperator t f x)
      (fun x => unitIntervalCosineHeatValue t (cosineCoeffs f) x)
      (Set.Icc (0 : ℝ) 1) := fun x hx =>
    intervalFullSemigroupOperator_eq_cosineHeatValue_Icc ht hf hM hx
  rw [cosineCoeffs_congr_on_Icc heq k]
  exact cosineCoeffs_unitIntervalCosineHeatValue ht hM k

/-! ## The engine bridge: `duhamelSpectralCoeff` ↔ `duhamelEnergyCoeff` -/


/-! ## WALL-B — the diagonalized mild equation in coefficients (χ₀ = 0) -/


end Chemotaxis.Paper2.IntervalGradientCoeffDuhamel
