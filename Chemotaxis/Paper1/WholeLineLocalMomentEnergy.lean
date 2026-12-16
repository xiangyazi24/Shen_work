import Chemotaxis.Paper1.WholeLineLocalMoment
import Chemotaxis.Paper1.Proposition11PositiveErrata
import Chemotaxis.Paper1.WholeLineDiffusionIBPDecay
import Chemotaxis.Paper1.WholeLineChemotaxisIBP
import Mathlib.Analysis.Calculus.ParametricIntegral

open Chemotaxis.Paper1

/-!
# The weighted local-moment energy identity on the whole line

This file formalizes the calculation on pp. 17--18 of Paper 1.  At a fixed
time, the parabolic equation is tested against `u^(P-1) ψ`; the chemotaxis
term is integrated by parts a second time and `vₓₓ = v - u^γ` is substituted.

`IsClassicalSolution` records the pointwise PDE but does not itself contain
the global integrability, decay, second-spatial-derivative, or dominated
time-differentiation facts needed for a whole-line energy calculation.  The
structure below therefore exposes those analytic hypotheses explicitly.  Its
fields are primitive regularity/integrability/decay statements, not the IBP
identities proved from them in this file.
-/

open Filter MeasureTheory Real Set Topology
open scoped Topology

noncomputable section

namespace Chemotaxis.Paper1

/-! ## Exponent and energy densities -/


/-- The coefficient of the top chemotaxis power after the second IBP. -/
def wholeLineLocalChemotaxisCoefficient (p : CMParams) (P : ℝ) : ℝ :=
  p.χ * (P - 1) / (P + p.m - 1)

theorem wholeLineLocalChemotaxisCoefficient_lt_one
    (p : CMParams) {P : ℝ} (hP : 1 < P)
    (hadm : p.χ * (P - 1) < P + p.m - 1) :
    wholeLineLocalChemotaxisCoefficient p P < 1 := by
  unfold wholeLineLocalChemotaxisCoefficient
  rw [div_lt_one (by linarith [p.hm] : 0 < P + p.m - 1)]
  exact hadm

/-- The test function `u^(P-1) ψ`. -/
def wholeLineLocalLpTest
    (P κ : ℝ) (u : ℝ → ℝ → ℝ) (t x₀ x : ℝ) : ℝ :=
  (u t x) ^ (P - 1) * localizingWeightAt κ x₀ x

/-- Its displayed spatial derivative. -/
def wholeLineLocalLpTestDeriv
    (P κ : ℝ) (u : ℝ → ℝ → ℝ) (t x₀ x : ℝ) : ℝ :=
  (P - 1) * (u t x) ^ (P - 2) * deriv (u t) x *
      localizingWeightAt κ x₀ x +
    (u t x) ^ (P - 1) * deriv (localizingWeightAt κ x₀) x

/-- The physical chemotaxis flux `u^m vₓ` at a fixed time. -/
def wholeLineLocalChemotaxisFlux
    (p : CMParams) (u v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (u t x) ^ p.m * deriv (v t) x

/-- The diffusion dissipation in the form printed in (3.5). -/
def wholeLineLocalLpDiffusionDissipation
    (P κ : ℝ) (u : ℝ → ℝ → ℝ) (t x₀ : ℝ) : ℝ :=
  ∫ x : ℝ, (u t x) ^ (P - 2) * (deriv (u t) x) ^ 2 *
    localizingWeightAt κ x₀ x

/-- The same dissipation written as the gradient of `u^(P/2)`. -/
def wholeLineLocalLpHalfPowerGradient
    (P κ : ℝ) (u : ℝ → ℝ → ℝ) (t x₀ : ℝ) : ℝ :=
  ∫ x : ℝ, (deriv (fun y : ℝ => (u t y) ^ (P / 2)) x) ^ 2 *
    localizingWeightAt κ x₀ x

/-- The weight-derivative cross term left by diffusion IBP. -/
def wholeLineLocalLpDiffusionWeightCross
    (P κ : ℝ) (u : ℝ → ℝ → ℝ) (t x₀ : ℝ) : ℝ :=
  ∫ x : ℝ, (u t x) ^ (P - 1) * deriv (u t) x *
    deriv (localizingWeightAt κ x₀) x

/-- The first chemotaxis cross term after moving the flux divergence. -/
def wholeLineLocalLpChemotaxisFirstCross
    (p : CMParams) (P κ : ℝ) (u v : ℝ → ℝ → ℝ)
    (t x₀ : ℝ) : ℝ :=
  ∫ x : ℝ, (u t x) ^ (P + p.m - 2) * deriv (u t) x *
    deriv (v t) x * localizingWeightAt κ x₀ x

/-- The `vₓ ψₓ` term after the second chemotaxis IBP. -/
def wholeLineLocalLpChemotaxisWeightCross
    (p : CMParams) (P κ : ℝ) (u v : ℝ → ℝ → ℝ)
    (t x₀ : ℝ) : ℝ :=
  ∫ x : ℝ, (u t x) ^ (P + p.m - 1) * deriv (v t) x *
    deriv (localizingWeightAt κ x₀) x

/-- The nonnegative signal term discarded in the upper energy inequality. -/
def wholeLineLocalLpSignalTerm
    (p : CMParams) (P κ : ℝ) (u v : ℝ → ℝ → ℝ)
    (t x₀ : ℝ) : ℝ :=
  ∫ x : ℝ, (u t x) ^ (P + p.m - 1) * v t x *
    localizingWeightAt κ x₀ x

/-- The absolute-gradient moment used to dominate `vₓ ψₓ`. -/
def wholeLineLocalLpSignalGradientAbs
    (p : CMParams) (P κ : ℝ) (u v : ℝ → ℝ → ℝ)
    (t x₀ : ℝ) : ℝ :=
  ∫ x : ℝ, (u t x) ^ (P + p.m - 1) * |deriv (v t) x| *
    localizingWeightAt κ x₀ x


/-! ## Pointwise derivative formulas -/




theorem hasDerivAt_signalGradient_mul_localizingWeightAt
    {κ t x₀ x : ℝ} {v : ℝ → ℝ → ℝ}
    (hv₂ : HasDerivAt (deriv (v t)) (iteratedDeriv 2 (v t) x) x) :
    HasDerivAt
      (fun y : ℝ => deriv (v t) y * localizingWeightAt κ x₀ y)
      (iteratedDeriv 2 (v t) x * localizingWeightAt κ x₀ x +
        deriv (v t) x * deriv (localizingWeightAt κ x₀) x) x := by
  have hprod := hv₂.mul (hasDerivAt_localizingWeightAt κ x₀ x)
  convert hprod using 1 <;> (try rfl)
  rw [deriv_localizingWeightAt]

/-! ## Dominated time differentiation and raw whole-line IBP data -/

/-- Differentiation in time of a translated weighted local moment, under an
explicit local dominated-differentiation package. -/
theorem wholeLineLocalLpMoment_hasDerivAt_of_dominated
    {P κ t x₀ δ : ℝ} {u u_t : ℝ → ℝ → ℝ} {bound : ℝ → ℝ}
    (hP : 1 < P)
    (hδ : 0 < δ)
    (hF_meas :
      ∀ᶠ s in 𝓝 t,
        AEStronglyMeasurable
          (fun x : ℝ =>
            (u s x) ^ P * localizingWeightAt κ x₀ x) volume)
    (hF_int :
      Integrable
        (fun x : ℝ =>
          (u t x) ^ P * localizingWeightAt κ x₀ x) volume)
    (hF'_meas :
      AEStronglyMeasurable
        (fun x : ℝ =>
          P * ((u t x) ^ (P - 1) * u_t t x *
            localizingWeightAt κ x₀ x)) volume)
    (h_bound :
      ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball t δ,
        ‖P * ((u s x) ^ (P - 1) * u_t s x *
          localizingWeightAt κ x₀ x)‖ ≤ bound x)
    (hbound_int : Integrable bound volume)
    (hu_hasDeriv :
      ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball t δ,
        HasDerivAt (fun r : ℝ => u r x) (u_t s x) s) :
    HasDerivAt
      (fun s : ℝ => wholeLineLocalLpMoment P κ u s x₀)
      (P * ∫ x : ℝ,
        (u t x) ^ (P - 1) * u_t t x *
          localizingWeightAt κ x₀ x) t := by
  let F : ℝ → ℝ → ℝ := fun s x =>
    (u s x) ^ P * localizingWeightAt κ x₀ x
  let F' : ℝ → ℝ → ℝ := fun s x =>
    P * ((u s x) ^ (P - 1) * u_t s x *
      localizingWeightAt κ x₀ x)
  have h_diff :
      ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball t δ,
        HasDerivAt (fun r : ℝ => F r x) (F' s x) s := by
    filter_upwards [hu_hasDeriv] with x hx_deriv s hs
    have hrpow :=
      (hx_deriv s hs).rpow_const (p := P) (Or.inr hP.le)
    have hmul := hrpow.mul_const (localizingWeightAt κ x₀ x)
    convert hmul using 1 <;> (try rfl)
    simp only [F']
    ring
  have hmain :
      HasDerivAt
        (fun s : ℝ => ∫ x : ℝ, F s x)
        (∫ x : ℝ, F' t x) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (bound := bound) (F := F) (F' := F')
      (x₀ := t) (s := Metric.ball t δ)
      (Metric.ball_mem_nhds t hδ) hF_meas hF_int hF'_meas
      h_bound hbound_int h_diff).2
  have hderiv :
      (∫ x : ℝ, F' t x) =
        P * ∫ x : ℝ,
          (u t x) ^ (P - 1) * u_t t x *
            localizingWeightAt κ x₀ x := by
    simp only [F']
    rw [integral_const_mul]
  rw [hderiv] at hmain
  simpa only [F, wholeLineLocalLpMoment] using hmain

/-- Primitive hypotheses for differentiating a local moment in time. -/
structure WholeLineLocalMomentTimeData
    (P κ t x₀ : ℝ) (u u_t : ℝ → ℝ → ℝ) where
  δ : ℝ
  bound : ℝ → ℝ
  hδ : 0 < δ
  integrand_aeStronglyMeasurable :
    ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable
        (fun x : ℝ =>
          (u s x) ^ P * localizingWeightAt κ x₀ x) volume
  integrand_integrable :
    Integrable
      (fun x : ℝ =>
        (u t x) ^ P * localizingWeightAt κ x₀ x) volume
  derivative_aeStronglyMeasurable :
    AEStronglyMeasurable
      (fun x : ℝ =>
        P * ((u t x) ^ (P - 1) * u_t t x *
          localizingWeightAt κ x₀ x)) volume
  derivative_bound :
    ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball t δ,
      ‖P * ((u s x) ^ (P - 1) * u_t s x *
        localizingWeightAt κ x₀ x)‖ ≤ bound x
  bound_integrable : Integrable bound volume
  hasDerivAt_u :
    ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball t δ,
      HasDerivAt (fun r : ℝ => u r x) (u_t s x) s

theorem WholeLineLocalMomentTimeData.hasDerivAt
    {P κ t x₀ : ℝ} {u u_t : ℝ → ℝ → ℝ}
    (H : WholeLineLocalMomentTimeData P κ t x₀ u u_t)
    (hP : 1 < P) :
    HasDerivAt
      (fun s : ℝ => wholeLineLocalLpMoment P κ u s x₀)
      (P * ∫ x : ℝ,
        (u t x) ^ (P - 1) * u_t t x *
          localizingWeightAt κ x₀ x) t :=
  wholeLineLocalLpMoment_hasDerivAt_of_dominated hP H.hδ
    H.integrand_aeStronglyMeasurable H.integrand_integrable
    H.derivative_aeStronglyMeasurable H.derivative_bound
    H.bound_integrable H.hasDerivAt_u

/-- The raw hypotheses of one whole-line integration by parts.  This packages
only derivative, integrability, and boundary-decay data, not its conclusion. -/
structure WholeLineIBPData (f fx g gx : ℝ → ℝ) : Prop where
  hasDerivAt_left : ∀ x ∈ tsupport g, HasDerivAt f (fx x) x
  hasDerivAt_right : ∀ x ∈ tsupport f, HasDerivAt g (gx x) x
  left_integrable : Integrable (fun x : ℝ => f x * gx x)
  right_integrable : Integrable (fun x : ℝ => fx x * g x)
  decay_atBot : Tendsto (fun x : ℝ => f x * g x) atBot (𝓝 0)
  decay_atTop : Tendsto (fun x : ℝ => f x * g x) atTop (𝓝 0)

theorem WholeLineIBPData.integral_mul_deriv
    {f fx g gx : ℝ → ℝ} (H : WholeLineIBPData f fx g gx) :
    (∫ x : ℝ, f x * gx x) = -∫ x : ℝ, fx x * g x :=
  Chemotaxis.Paper1.wholeLine_chemotaxis_postIBP_with_derivatives
    f fx g gx H.hasDerivAt_left H.hasDerivAt_right
    H.left_integrable H.right_integrable H.decay_atBot H.decay_atTop

/-! ## The fixed-time energy package -/

/-- The normalized local energy `(1/P) ∫ u^P ψ`. -/
def wholeLineLocalLpEnergy
    (P κ : ℝ) (u : ℝ → ℝ → ℝ) (t x₀ : ℝ) : ℝ :=
  (1 / P) * wholeLineLocalLpMoment P κ u t x₀

/-- The term `(1/P) ∫ u^P ψₓₓ` obtained by integrating the diffusion
weight-cross term once more. -/
def wholeLineLocalLpWeightSecond
    (P κ : ℝ) (u : ℝ → ℝ → ℝ) (t x₀ : ℝ) : ℝ :=
  ∫ x : ℝ, (u t x) ^ P *
    iteratedDeriv 2 (localizingWeightAt κ x₀) x


/-! ## Diffusion calculation -/







/-! ## Chemotaxis calculation -/






/-! ## Testing the PDE and the exact local energy identity -/





/-! ## The weighted local-energy inequality -/

theorem wholeLineLocalChemotaxisCoefficient_nonneg
    (p : CMParams) {P : ℝ} (hχ : 0 ≤ p.χ) (hP : 1 < P) :
    0 ≤ wholeLineLocalChemotaxisCoefficient p P := by
  unfold wholeLineLocalChemotaxisCoefficient
  exact div_nonneg
    (mul_nonneg hχ (sub_nonneg.mpr hP.le))
    (by linarith [p.hm] : 0 ≤ P + p.m - 1)


theorem wholeLineLocalCriticalAbsorptionCoefficient_pos
    (p : CMParams) {P : ℝ} (hP : 1 < P)
    (hadm : p.χ * (P - 1) < P + p.m - 1) :
    0 < 1 - wholeLineLocalChemotaxisCoefficient p P := by
  linarith [wholeLineLocalChemotaxisCoefficient_lt_one p hP hadm]








end Chemotaxis.Paper1
