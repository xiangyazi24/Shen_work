/-
Second derivatives of the zero extension agree with interior derivatives on (0,1)
and vanish off the closed interval. Bounds at the two endpoints are separate.
-/
import Chemotaxis.Paper2.IntervalPicardIterateUniform
import Chemotaxis.PDE.Interval.FullKernelCosineExpansion

open MeasureTheory Filter Topology
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalDuhamelClosedC2 (DuhamelSourceTimeC1)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalMildPicard (picardIter)
open Chemotaxis.IntervalHomogeneousQuantBound (eigExpWeight homogeneous_eigenvalue_tsum_le)
open Chemotaxis.IntervalPicardIterateTimeC1 (duhamelGainConst duhamelGainConst_nonneg
  eigExpWeight_antitone)
open Chemotaxis.IntervalPicardIterateSourceC1 (iterateSourceEnvelopeConst)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.FullKernelCosineExpansion (intervalFullSemigroupOperator_eq_cosineHeatValue_Icc)
open Chemotaxis.IntervalPicardIterateRestart (heatValue_eq_cosineSeries)
open Chemotaxis.IntervalPicardIterateC2Bound
    (cosineSeries_abs_deriv2_le_eig_tsum restartIterateCoeff)
open Chemotaxis.IntervalPicardIterateUniform
    (CL G1profile G2profile Benv homWeightBound GateCondition g2_step_closes g1_kernel_bound)

noncomputable section

namespace Chemotaxis.IntervalPicardUniformImplication

/-! ## §0 — Geometry of the zero-extended lift: exterior and endpoint helpers. -/

/-- The complement of `Icc 0 1` is open and the lift vanishes there, so the lift
is `EventuallyEq 0` near any exterior point.  Consequently both its first and
second derivatives vanish at such a point. -/
theorem lift_deriv2_eq_zero_of_not_mem
    (f : intervalDomainPoint → ℝ) {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    deriv (deriv (intervalDomainLift f)) x = 0 := by
  -- the lift agrees with the constant `0` on the open complement of `Icc 0 1`.
  have hopen : IsOpen (Set.Icc (0 : ℝ) 1)ᶜ := isOpen_compl_iff.2 isClosed_Icc
  have hmem : (Set.Icc (0 : ℝ) 1)ᶜ ∈ nhds x := hopen.mem_nhds hx
  -- lift =ᶠ 0 near x ⇒ deriv lift =ᶠ deriv 0 = 0 near x ⇒ deriv (deriv lift) x = 0.
  have hEq0 : intervalDomainLift f =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hmem] with z hz
    have hzn : z ∉ Set.Icc (0 : ℝ) 1 := hz
    simp [intervalDomainLift, hzn]
  -- first derivative is eventually 0 near x.
  have hderiv_eq : deriv (intervalDomainLift f) =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hmem] with z hz
    have hzmem : (Set.Icc (0 : ℝ) 1)ᶜ ∈ nhds z := hopen.mem_nhds hz
    have hEqz : intervalDomainLift f =ᶠ[nhds z] (fun _ => (0 : ℝ)) := by
      filter_upwards [hzmem] with w hw
      have hwn : w ∉ Set.Icc (0 : ℝ) 1 := hw
      simp [intervalDomainLift, hwn]
    rw [hEqz.deriv_eq]; simp
  rw [hderiv_eq.deriv_eq]; simp

/-- **Interior G2 transport.**  If the lift agrees, on the open interior
`Ioo 0 1`, with a function `g` whose second derivative is bounded by `B` at `x`,
then `|deriv (deriv lift) x| ≤ B` for `x ∈ Ioo 0 1`.  (Both `deriv`s transport via
`Filter.EventuallyEq.deriv_eq` on the open set.) -/
theorem lift_deriv2_abs_le_of_eqOn_Ioo
    {f : intervalDomainPoint → ℝ} {g : ℝ → ℝ}
    (hEq : Set.EqOn (intervalDomainLift f) g (Set.Ioo (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {B : ℝ}
    (hg : |deriv (deriv g) x| ≤ B) :
    |deriv (deriv (intervalDomainLift f)) x| ≤ B := by
  -- agreement on the open `Ioo 0 1` ⇒ `EventuallyEq` at every interior point ⇒
  -- the first derivatives agree on a neighbourhood ⇒ second derivatives agree.
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhds x := isOpen_Ioo.mem_nhds hx
  have hEqf : intervalDomainLift f =ᶠ[nhds x] g :=
    Filter.eventuallyEq_of_mem hmem hEq
  have hd1 : deriv (intervalDomainLift f) =ᶠ[nhds x] deriv g := by
    -- agreement is local around every point of the open `Ioo`, so first derivs agree there.
    filter_upwards [hmem] with z hz
    have hmemz : Set.Ioo (0 : ℝ) 1 ∈ nhds z := isOpen_Ioo.mem_nhds hz
    exact (Filter.eventuallyEq_of_mem hmemz hEq).deriv_eq
  rw [hd1.deriv_eq]
  exact hg

/-! ## §1 — `hG2base` discharge.

`picardIter p u₀ 0 t` is the homogeneous heat value `S(t)(lift u₀)`.  On `Ioo 0 1`
its lift equals the damped cosine series, whose `∂ₓ²` is `≤ 2M·eigExpWeight t`,
which the GATE absorbs into `A₂/t²`.  Carried endpoint facts: the two-point
second-derivative bound at `x ∈ {0,1}`. -/

/-! ## §2 — `hG2step` discharge.

For `n+1`, M1's `picardIterateRestart_cosineIdentity` identifies `lift(uₙ₊₁(t))`
with the restart cosine series `∑'ₖ restartIterateCoeff p u₀ n t k · cosineMode k x`
on `Icc 0 1`, and M2-uniform's `iterate_abs_deriv2_le` bounds that series'
`∂ₓ²` by `M₁·eigExpWeight(t/2) + Cgain·(t/2)^{1/4}·Benv(t)` (UNCONDITIONAL on the
series).  The interior transport gives the field budget; endpoints are carried. -/

/-! ## §3 — `hG1all` discharge.

M-final's `g1_kernel_bound` bounds `|∂ₓ(value)|` by `G1profile` once the spatial
derivative splits as `∂ₓS(t)(lift u₀) + ∫₀ᵗ ∂ₓS(t−s)Lₙ(s)`, with `|lift u₀| ≤ M`,
`sup|Lₙ| ≤ CL`, and the two atoms' honest integrability prerequisites.  We package
the per-level discharge from exactly those named inputs. -/


end Chemotaxis.IntervalPicardUniformImplication
