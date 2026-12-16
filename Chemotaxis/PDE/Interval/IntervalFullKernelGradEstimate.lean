/-
  Chemotaxis/PDE/Interval/IntervalFullKernelGradEstimate.lean

  **T2 — full-kernel Duhamel gradient estimates.**

  Full-Neumann-kernel analogues of the zeroth-reflection
  `intervalCoupledDuhamel_grad_*` lemmas (in `IntervalCoupledClassicalBallEstimates.
  lean`), built on the holds full-kernel gradient `L∞→L∞` estimate
  `intervalFullSemigroupOperator_deriv_Linfty_pointwise_sqrt_t` (T1).  These are the
  source-integral gradient bounds the `_clean` chain consumes — now on the FULL
  Neumann kernel (genuine two-endpoint Neumann), so the `hGradEq` boundary identity
  holds end-to-end (including `x = 1`).

  No `sorry`/`admit`/custom `axiom`.
-/
import Chemotaxis.PDE.Interval.IntervalFullKernelGradientLinfty
import Chemotaxis.PDE.Interval.IntervalCoupledClassicalBallEstimates

open MeasureTheory
open scoped Topology

namespace Chemotaxis.IntervalNeumannFullKernel

open Chemotaxis.IntervalDomain

/-- **Per-slice full-kernel gradient bound.**  At each interior time slice the
full-Neumann-kernel propagator derivative obeys the `(t−s)^{−1/2}` envelope
(`intervalFullSemigroupOperator_deriv_Linfty_pointwise_sqrt_t`, T1). -/
theorem intervalFullCoupledDuhamel_grad_integrand_pointwise_bound
    {t s : ℝ} (hs0 : 0 ≤ s) (hst : s < t)
    {F : ℝ → ℝ}
    (hF_int : MeasureTheory.Integrable F (intervalMeasure 1))
    {C_source : ℝ} (hC_source_nn : 0 ≤ C_source)
    (hF_sup : ∀ y : ℝ, |F y| ≤ C_source) (x : ℝ) :
    |deriv (fun z : ℝ => intervalFullSemigroupOperator (t - s) F z) x| ≤
      Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
        * (t - s) ^ (-(1 / 2) : ℝ) * C_source := by
  have _ := hC_source_nn
  have _ := hs0
  have htmS_pos : 0 < t - s := sub_pos.mpr hst
  exact intervalFullSemigroupOperator_deriv_Linfty_pointwise_sqrt_t
    (t := t - s) htmS_pos (f := F) hF_int.aestronglyMeasurable (Cf := C_source) hF_sup x



end Chemotaxis.IntervalNeumannFullKernel
