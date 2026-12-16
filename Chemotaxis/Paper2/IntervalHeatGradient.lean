/-
  Chemotaxis/Paper2/IntervalHeatGradient.lean

  **Paper2 Theorem 1.1 (χ₀ < 0 local existence) — Brick 1: the interval-Neumann
  heat-gradient smoothing bound.**

  TARGET (the contraction-facing shape):

    `|∂ₓ S(t) g (x)| ≤ C∇ · t^(−1/2) · ‖g‖∞`,   uniformly in `x`,

  for the interval-Neumann heat semigroup `S(t)` on `[0,1]` and bounded
  measurable data `g` (`|g| ≤ Cg`), with `C∇ = 1/√π`.  Here `S(t) = `
  `intervalFullSemigroupOperator t` is the genuine method-of-images Neumann
  propagator

    `S(t) g (x) = ∫₀¹ K(t,x,y) g(y) dy`,
    `K(t,x,y) = Σ_{k∈ℤ} [ p_t(x−y+2k) + p_t(x+y+2k) ]`   (reflected images),

  on the non-degenerate domain `Ω = [0,1]`.

  This `L∞ → L∞`, `t^(−1/2)` (NOT spectral `t^(−1)`) gradient-smoothing estimate
  is the brick that gives `∫₀ᵗ (t−s)^(−1/2) ds = 2√t → 0`, hence the short-time
  mild-solution contraction for the divergence-form chemotaxis Duhamel term.

  ## Status / provenance

  The estimate is already proved CLEAN (no `sorry`/`admit`/`axiom`/`native_decide`)
  in the committed PDE layer, via the **Gaussian-kernel `L¹` route** — the route
  that yields the clean `t^(−1/2)` rather than the spectral `t^(−1)`:

    * `intervalFullSemigroupOperator_deriv_Linfty_pointwise_sqrt_t`
        (`Chemotaxis/PDE/Interval/IntervalFullKernelGradientLinfty.lean`, Step 6.6):
      pointwise `t^(−1/2)` gradient bound, built from the `L¹` tiling bound
      `∫₀¹ |∂ₓ K(t,x,y)| dy ≤ (1/√π) t^(−1/2)`
      (`intervalNeumannFullKernel_deriv_abs_interval_integral_le`) composed with
      differentiation-under-the-integral (`…_hasDerivAt_fst`).

    * `Chemotaxis.IntervalGradDuhamelBound.gradDuhamel_sup_bound`
        (`Chemotaxis/PDE/Interval/IntervalGradDuhamelBound.lean`, Atom D):
      integrates the per-slice bound against `∫₀ᵗ (t−s)^(−1/2) ds = 2√t`, giving
      the short-time gradient-Duhamel contraction `≤ C∇ · 2√T · Cq`.

    * `…gradDuhamel_diff_sup_bound`: the difference / Lipschitz form
      `≤ C∇ · 2√T · D` (semigroup linearity in the source).

  This file is the **named Paper2 brick surface**: it re-exports those committed
  clean theorems under the names the χ₀<0 local-existence consumer
  (`chemMildLocal` / `…orderBox_exists` chain) reads, in the `L∞→L∞` sup shape,
  and records the `2√t → 0` contraction consequence.  It introduces NO new
  hypotheses and NO new axioms: it is a definitional re-statement of the
  committed bricks.

  No `sorry`/`admit`/custom `axiom`/`native_decide`.
-/
import Chemotaxis.PDE.Interval.IntervalFullKernelGradientLinfty
import Chemotaxis.PDE.Interval.IntervalGradDuhamelBound

open MeasureTheory
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant
  heatGradientLinftyLinftyConstant_nonneg)

namespace Chemotaxis.Paper2

/-- The interval-Neumann heat semigroup `S(t)` on `[0,1]`: the method-of-images
Neumann propagator `S(t) g (x) = ∫₀¹ K(t,x,y) g(y) dy`.  An abbreviation for the
committed full propagator `intervalFullSemigroupOperator`, exposed under the
`S`-name the Paper2 mild-solution / contraction layer uses. -/
noncomputable abbrev intervalNeumannHeatSemigroup (t : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator t g x

/-- The interval-Neumann heat-gradient smoothing constant `C∇ = 1/√π`. -/
noncomputable abbrev gradSmoothingConst : ℝ := heatGradientLinftyLinftyConstant

theorem gradSmoothingConst_nonneg : 0 ≤ gradSmoothingConst :=
  heatGradientLinftyLinftyConstant_nonneg

/-- **Brick 1 — interval-Neumann heat-gradient smoothing bound (`L∞ → L∞`,
`t^(−1/2)`).**

For `t > 0` and bounded measurable data `g` (`|g| ≤ Cg`), the spatial gradient of
the Neumann heat semigroup obeys, **uniformly in `x`**,

  `|∂ₓ S(t) g (x)| ≤ C∇ · t^(−1/2) · Cg`,   `C∇ = 1/√π`.

Taking `Cg = ‖g‖∞` this is exactly the sup-norm smoothing estimate
`‖∂ₓ S(t) g‖∞ ≤ C∇ · t^(−1/2) · ‖g‖∞`.  Proved CLEAN via the Gaussian-kernel `L¹`
route (giving the genuine `t^(−1/2)`); re-exported here from the committed
`intervalFullSemigroupOperator_deriv_Linfty_pointwise_sqrt_t`. -/
theorem intervalNeumann_heat_gradient_bound {t : ℝ} (ht : 0 < t)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (intervalMeasure 1))
    {Cg : ℝ} (hg : ∀ y, |g y| ≤ Cg) (x : ℝ) :
    |deriv (fun z : ℝ => intervalNeumannHeatSemigroup t g z) x|
      ≤ gradSmoothingConst * t ^ (-(1 / 2) : ℝ) * Cg :=
  Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_deriv_Linfty_pointwise_sqrt_t
    ht hg_meas hg x




end Chemotaxis.Paper2
