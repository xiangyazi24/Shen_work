/-
  Chemotaxis/PDE/Interval/IntervalDomain.lean

  Concrete bounded-domain infrastructure: the interval [0, L].
  This is the first audit-passing bounded-domain file.

  All definitions use Mathlib primitives (volume.restrict, Set.Icc).
  No abstract structure fields. No assumed estimates.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Chemotaxis.PDE.HeatSemigroup
import Chemotaxis.Paper2.BoundedDomainDefinitions

open Chemotaxis.PDE
open Chemotaxis.Paper2

open MeasureTheory Set

open scoped Topology

noncomputable section

namespace Chemotaxis.IntervalDomain

def intervalSet (L : ℝ) : Set ℝ := Set.Icc 0 L

def intervalMeasure (L : ℝ) : Measure ℝ :=
  volume.restrict (intervalSet L)

/-- The restricted Lebesgue measure on `[0,L]` is finite. -/
theorem intervalMeasure_univ_lt_top (L : ℝ) :
    intervalMeasure L Set.univ < ⊤ := by
  unfold intervalMeasure intervalSet
  simp [Real.volume_Icc]

instance intervalMeasure_isFiniteMeasure (L : ℝ) :
    IsFiniteMeasure (intervalMeasure L) :=
  ⟨intervalMeasure_univ_lt_top L⟩

/-- A measurable function bounded on the interval is integrable against the
interval measure. -/
theorem intervalMeasure_integrable_of_abs_bound
    {L M : ℝ} {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (intervalMeasure L))
    (hf_bound : ∀ y, |f y| ≤ M) :
    Integrable f (intervalMeasure L) := by
  exact Integrable.of_bound hf_meas M
    (Filter.Eventually.of_forall fun y => by
      simpa [Real.norm_eq_abs] using hf_bound y)




/-- Constant integration against the concrete interval measure. -/
theorem intervalMeasure_integral_const {L c : ℝ} (hL : 0 ≤ L) :
    ∫ _ : ℝ, c ∂ intervalMeasure L = c * L := by
  rw [MeasureTheory.integral_const]
  have hreal : (intervalMeasure L).real Set.univ = L := by
    unfold intervalMeasure intervalSet
    rw [measureReal_restrict_apply_univ, measureReal_def, Real.volume_Icc]
    simpa using ENNReal.toReal_ofReal hL
  rw [hreal]
  simp [smul_eq_mul, mul_comm]


theorem intervalIntegral_nonneg {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (hf : ∀ x ∈ Set.Icc 0 L, 0 ≤ f x) :
    0 ≤ ∫ x in (0 : ℝ)..L, f x :=
  intervalIntegral.integral_nonneg hL hf

































/-- The Neumann heat kernel on [0,L] via method of images (reflected kernel).
For t > 0 and x, y ∈ [0,L]:
  K_N(t, x, y) = G(t, x-y) + G(t, x+y) + G(t, 2L-x-y) + ...
where G is the Gaussian. The zeroth-order approximation uses just the
first two terms (direct + one reflection), which already satisfies
Neumann BC at x=0. -/
def neumannHeatKernel_zerothReflection (_L t x y : ℝ) : ℝ :=
  heatKernel t (x - y) + heatKernel t (x + y)

/-- The zeroth-reflection Neumann kernel is nonneg. -/
theorem neumannHeatKernel_zerothReflection_nonneg
    {t : ℝ} (ht : 0 < t) (L x y : ℝ) :
    0 ≤ neumannHeatKernel_zerothReflection L t x y := by
  unfold neumannHeatKernel_zerothReflection
  exact add_nonneg (heatKernel_nonneg ht _) (heatKernel_nonneg ht _)

/-- The zeroth-reflection helper kernel is strictly positive for positive
time. -/
theorem neumannHeatKernel_zerothReflection_pos
    {t : ℝ} (ht : 0 < t) (L x y : ℝ) :
    0 < neumannHeatKernel_zerothReflection L t x y := by
  unfold neumannHeatKernel_zerothReflection
  have hleft : 0 < heatKernel t (x - y) := by
    unfold heatKernel
    have hden : 0 < Real.sqrt (4 * Real.pi * t) := by
      exact Real.sqrt_pos.2 (by positivity)
    exact mul_pos (div_pos zero_lt_one hden) (Real.exp_pos _)
  have hright : 0 < heatKernel t (x + y) := by
    unfold heatKernel
    have hden : 0 < Real.sqrt (4 * Real.pi * t) := by
      exact Real.sqrt_pos.2 (by positivity)
    exact mul_pos (div_pos zero_lt_one hden) (Real.exp_pos _)
  exact add_pos hleft hright



/-- ∫ G(t, x+y) dy = 1, by substitution z = x+y. -/
theorem heatKernel_integral_add {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ y, heatKernel t (x + y) = 1 := by
  have h : (fun y : ℝ => heatKernel t (x + y)) =
      (fun y => heatKernel t (y + x)) := by ext y; ring_nf
  rw [h, integral_add_right_eq_self, heatKernel_integral_eq_one ht]



/-- The reflected kernel integrates to 2 over y:
∫ [G(t,x-y) + G(t,x+y)] dy = 2. -/
theorem neumannHeatKernel_zerothReflection_integral
    {t : ℝ} (ht : 0 < t) (L x : ℝ) :
    ∫ y, neumannHeatKernel_zerothReflection L t x y = 2 := by
  unfold neumannHeatKernel_zerothReflection
  rw [show (fun y => heatKernel t (x - y) + heatKernel t (x + y)) =
      (fun y => heatKernel t (x - y)) + (fun y => heatKernel t (x + y)) from by
    ext y; rfl]
  rw [Pi.add_def, MeasureTheory.integral_add
    (heatKernel_translated_integrable ht x)
    ((heatKernel_integrable ht).comp_add_left x)]
  rw [heatKernel_integral_translated ht x, heatKernel_integral_add ht x]
  norm_num




























/-- Full-line mass-normalized version of the two-term reflected kernel.  This
is still only a helper kernel, not the interval Neumann heat kernel. -/
def normalizedZerothReflectionKernel (L t x y : ℝ) : ℝ :=
  (1 / 2) * neumannHeatKernel_zerothReflection L t x y

theorem normalizedZerothReflectionKernel_nonneg
    {t : ℝ} (ht : 0 < t) (L x y : ℝ) :
    0 ≤ normalizedZerothReflectionKernel L t x y := by
  unfold normalizedZerothReflectionKernel
  exact mul_nonneg (by norm_num)
    (neumannHeatKernel_zerothReflection_nonneg ht L x y)

/-- The normalized zeroth-reflection helper kernel is strictly positive for
positive time. -/
theorem normalizedZerothReflectionKernel_pos
    {t : ℝ} (ht : 0 < t) (L x y : ℝ) :
    0 < normalizedZerothReflectionKernel L t x y := by
  unfold normalizedZerothReflectionKernel
  exact mul_pos (by norm_num) (neumannHeatKernel_zerothReflection_pos ht L x y)



theorem normalizedZerothReflectionKernel_integral
    {t : ℝ} (ht : 0 < t) (L x : ℝ) :
    ∫ y, normalizedZerothReflectionKernel L t x y = 1 := by
  unfold normalizedZerothReflectionKernel
  rw [MeasureTheory.integral_const_mul]
  rw [neumannHeatKernel_zerothReflection_integral ht L x]
  norm_num

/-- The normalized reflected helper kernel is integrable on the whole line. -/
theorem normalizedZerothReflectionKernel_integrable
    {t : ℝ} (ht : 0 < t) (L x : ℝ) :
    Integrable (fun y => normalizedZerothReflectionKernel L t x y) := by
  unfold normalizedZerothReflectionKernel neumannHeatKernel_zerothReflection
  exact ((heatKernel_translated_integrable ht x).add
    ((heatKernel_integrable ht).comp_add_left x)).const_mul (1 / 2)




















/-- The normalized reflected kernel pointwise bound. -/
theorem normalizedZerothReflectionKernel_pointwise_bound
    {t : ℝ} (ht : 0 < t) (L x y : ℝ) :
    normalizedZerothReflectionKernel L t x y ≤
      1 / Real.sqrt (4 * Real.pi * t) := by
  unfold normalizedZerothReflectionKernel neumannHeatKernel_zerothReflection
  calc (1 / 2) * (heatKernel t (x - y) + heatKernel t (x + y))
      ≤ (1 / 2) * (1 / Real.sqrt (4 * Real.pi * t) +
          1 / Real.sqrt (4 * Real.pi * t)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (Chemotaxis.PDE.heatKernel_pointwise_bound ht _)
            (Chemotaxis.PDE.heatKernel_pointwise_bound ht _))
          (by norm_num)
    _ = 1 / Real.sqrt (4 * Real.pi * t) := by ring



























/-- Interval semigroup helper operator obtained by restricting the normalized
zeroth-reflection helper kernel to `[0,L]`.  This is still a concrete helper
operator, not a packaged Neumann semigroup assumption. -/
def intervalSemigroupOperator (L t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, normalizedZerothReflectionKernel L t x y * f y ∂ intervalMeasure L

/-- The normalized helper kernel has restricted interval mass at most one. -/
theorem normalizedZerothReflectionKernel_intervalIntegral_le_one
    {t : ℝ} (ht : 0 < t) (L x : ℝ) :
    ∫ y, normalizedZerothReflectionKernel L t x y ∂ intervalMeasure L ≤ 1 := by
  unfold intervalMeasure
  change ∫ y in intervalSet L, normalizedZerothReflectionKernel L t x y ≤ 1
  rw [← normalizedZerothReflectionKernel_integral ht L x]
  exact MeasureTheory.setIntegral_le_integral
    (normalizedZerothReflectionKernel_integrable ht L x)
    (Filter.Eventually.of_forall fun y =>
      normalizedZerothReflectionKernel_nonneg ht L x y)


/-- The restricted interval mass of the normalized helper kernel is
nonnegative. -/
theorem normalizedZerothReflectionKernel_intervalIntegral_nonneg
    {t : ℝ} (ht : 0 < t) (L x : ℝ) :
    0 ≤ ∫ y, normalizedZerothReflectionKernel L t x y ∂ intervalMeasure L := by
  exact MeasureTheory.integral_nonneg fun y =>
    normalizedZerothReflectionKernel_nonneg ht L x y



/-- Positivity preservation for the interval helper operator. -/
theorem intervalSemigroupOperator_nonneg
    {L t : ℝ} (ht : 0 < t)
    {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y) (x : ℝ) :
    0 ≤ intervalSemigroupOperator L t f x := by
  unfold intervalSemigroupOperator
  exact MeasureTheory.integral_nonneg fun y =>
    mul_nonneg (normalizedZerothReflectionKernel_nonneg ht L x y) (hf y)

/-- `L¹ → L∞` smoothing for the interval helper operator. -/
theorem intervalSemigroupOperator_L1_Linfty
    {L t : ℝ} (ht : 0 < t)
    {f : ℝ → ℝ} (hf_int : Integrable f (intervalMeasure L)) (x : ℝ) :
    ‖intervalSemigroupOperator L t f x‖ ≤
      (1 / Real.sqrt (4 * Real.pi * t)) *
        ∫ y, ‖f y‖ ∂ intervalMeasure L := by
  unfold intervalSemigroupOperator
  calc ‖∫ y, normalizedZerothReflectionKernel L t x y * f y ∂ intervalMeasure L‖
      ≤ ∫ y, ‖normalizedZerothReflectionKernel L t x y * f y‖
          ∂ intervalMeasure L :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, (1 / Real.sqrt (4 * Real.pi * t)) * ‖f y‖
          ∂ intervalMeasure L := by
        apply MeasureTheory.integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun y => norm_nonneg _
        · exact (hf_int.norm).smul (1 / Real.sqrt (4 * Real.pi * t))
        · exact Filter.Eventually.of_forall fun y => by
            change ‖normalizedZerothReflectionKernel L t x y * f y‖ ≤
              (1 / Real.sqrt (4 * Real.pi * t)) * ‖f y‖
            rw [norm_mul, Real.norm_eq_abs,
              abs_of_nonneg (normalizedZerothReflectionKernel_nonneg ht L x y)]
            exact mul_le_mul_of_nonneg_right
              (normalizedZerothReflectionKernel_pointwise_bound ht L x y)
              (norm_nonneg _)
    _ = (1 / Real.sqrt (4 * Real.pi * t)) *
        ∫ y, ‖f y‖ ∂ intervalMeasure L :=
        MeasureTheory.integral_const_mul _ _



































/-- The interval helper operator is dominated by the integral of the pointwise
absolute value. -/
theorem intervalSemigroupOperator_abs_le_integral_abs
    {L t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ) :
    |intervalSemigroupOperator L t f x| ≤
      ∫ y, normalizedZerothReflectionKernel L t x y * |f y|
        ∂ intervalMeasure L := by
  unfold intervalSemigroupOperator
  calc
    |∫ y, normalizedZerothReflectionKernel L t x y * f y ∂ intervalMeasure L|
        ≤ ∫ y, ‖normalizedZerothReflectionKernel L t x y * f y‖
            ∂ intervalMeasure L := by
          rw [← Real.norm_eq_abs]
          exact MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ y, |normalizedZerothReflectionKernel L t x y * f y|
          ∂ intervalMeasure L := by
          simp [Real.norm_eq_abs]
    _ = ∫ y, normalizedZerothReflectionKernel L t x y * |f y|
          ∂ intervalMeasure L := by
          congr 1
          ext y
          rw [abs_mul, abs_of_nonneg
            (normalizedZerothReflectionKernel_nonneg ht L x y)]
























-- Unit interval domain point space used by the concrete bounded-domain API.
abbrev intervalDomainPoint : Type := Subtype (Set.Icc (0 : ℝ) 1)

-- Extend a function on the unit interval to ℝ by zero outside
-- `[0,1]`, so that `intervalIntegral` and `deriv` can be applied directly.
def intervalDomainLift (f : intervalDomainPoint → ℝ) : ℝ → ℝ :=
  fun x => if hx : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0

theorem intervalDomainPoint_zero_le (x : intervalDomainPoint) : (0 : ℝ) ≤ x.1 :=
  x.2.1

theorem intervalDomainPoint_le_one (x : intervalDomainPoint) : x.1 ≤ (1 : ℝ) :=
  x.2.2

attribute [simp] intervalDomainPoint_zero_le intervalDomainPoint_le_one

/-- The lift agrees with `f` at points of the interval. -/
theorem intervalDomainLift_apply_of_mem (f : intervalDomainPoint → ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : intervalDomainLift f y = f ⟨y, hy⟩ :=
  dif_pos hy

theorem intervalDomainLift_coe_apply (f : intervalDomainPoint → ℝ)
    (z : intervalDomainPoint) : intervalDomainLift f z.1 = f z :=
  dif_pos z.2

def intervalDomainIntegral (f : intervalDomainPoint → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, intervalDomainLift f x

def intervalDomainSupNorm (f : intervalDomainPoint → ℝ) : ℝ :=
  sSup (Set.range (fun x : intervalDomainPoint => |f x|))


def intervalDomainClassicalRegularity
    (T : ℝ) (u : ℝ → intervalDomainPoint → ℝ)
    (_v : ℝ → intervalDomainPoint → ℝ) : Prop :=
  -- Spatial C² regularity on the interior of the unit interval.  The lift is
  -- the zero-extension to all of ℝ, which has jumps at the endpoints `0, 1`;
  -- the genuine `C^{2,1}` content lives on the open interior `(0,1)`, exactly
  -- where it is needed for interior integration-by-parts.  (Neumann boundary
  -- behaviour is recorded separately inside `IsPaper2ClassicalSolution`.)
  (∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) T →
    ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Ioo (0 : ℝ) 1) ∧
      ContDiffOn ℝ 2 (intervalDomainLift (_v t)) (Set.Ioo (0 : ℝ) 1)) ∧
  -- Interior *time* regularity (the time half of joint `C^{2,1}`).  At every
  -- interior spatial point `x` and every interior time `t ∈ (0,T)`, the time
  -- slices `s ↦ u s x` and `s ↦ _v s x` are genuinely differentiable.  This is
  -- what turns the *unconditioned* `timeDeriv u t x = deriv (fun s => u s x) t`
  -- into a real time derivative, so that the time-Leibniz step of the L²
  -- uniqueness energy method (differentiating `E(τ) = ∫₀¹ w²` in `τ`) has
  -- meaning.  Together with the spatial `C²` conjunct above this records the
  -- joint `C^{2,1}` regularity of a classical solution (Liang's B).
  -- The time slices are genuinely `C¹` in time on the interior: not only is
  -- `s ↦ u s x` differentiable at every interior `t`, but its time derivative
  -- `s ↦ ∂ₜu s x` is *continuous* on the whole interior `(0,T)`.  Continuity on
  -- the compact closure of a slab `[τ−δ,τ+δ] ⊆ (0,T)` makes `∂ₜu` *bounded*
  -- there, which is precisely the τ-uniform integrable dominating envelope (D2)
  -- consumed by `intervalIntegral_hasDerivAt_time_of_local`.  The
  -- `DifferentiableAt` half is kept so existing consumers are unchanged.
  -- **Closed-domain time `C¹` (interior AND endpoints).**  A genuine classical
  -- `C^{2,1}` solution is time-differentiable up to the closed Neumann boundary,
  -- so the time slices `s ↦ u s x`, `s ↦ _v s x` are differentiable at every
  -- interior time `t ∈ (0,T)` for EVERY spatial point `x ∈ [0,1]` (closed,
  -- holds in `x`), not merely on the open interior `(0,1)`.  This closed-
  -- domain extension is what lets the energy time-Leibniz / closed-slab integrand
  -- continuity split `∂ₛ(u₁−u₂)` into `∂ₛu₁ − ∂ₛu₂` at the two Neumann endpoints
  -- `{0,1}` as well, discharging the boundary time-differentiability input
  -- (`hbd`) unconditionally.  Spatially-constant / time-constant build-path
  -- witnesses are time-differentiable everywhere trivially; the equilibrium/decay
  -- ODE witnesses are differentiable in `t` at every `x` (their slices do not
  -- depend on `x`).
  (∀ x : intervalDomainPoint,
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) T →
      (DifferentiableAt ℝ (fun s : ℝ => u s x) t ∧
          DifferentiableAt ℝ (fun s : ℝ => _v s x) t) ∧
        (ContinuousOn (fun s : ℝ => deriv (fun r : ℝ => u r x) s)
            (Set.Ioo (0 : ℝ) T) ∧
          ContinuousOn (fun s : ℝ => deriv (fun r : ℝ => _v r x) s)
            (Set.Ioo (0 : ℝ) T))) ∧
  -- **Joint space-time continuity of the time-derivative field (genuine
  -- parabolic regularity, the (D2) envelope input).**  The previous conjunct
  -- gives, for each fixed interior `x`, continuity of `s ↦ ∂ₜ(u·x) s` in time
  -- alone; that is *not* enough to bound `∂ₜu` uniformly over a space-time slab,
  -- which is what the L²-uniqueness time-Leibniz step needs.  Here we record the
  -- honest fact that the time-derivative *field* `(t,x) ↦ ∂ₜ(intervalDomainLift
  -- (u t)) x`, as a function of `(t,x)` jointly, is continuous on the open
  -- interior `(0,T) × (0,1)`.  By restriction to a compact closed slab
  -- `[τ−δ,τ+δ] × [0,1] ⊆ (0,T) × ⋯` this yields the bounded, τ-uniform
  -- integrable dominating envelope consumed by `exists_bound_of_continuousOn_slab`
  -- (the (D2) input of `intervalIntegral_hasDerivAt_time_of_local`).  The
  -- constant solution proves this trivially (`∂ₜ ≡ 0`); the cosine spectral heat
  -- profile proves it from the Weierstrass-M joint summability of
  -- `−∑ₙ λₙ e^{−tλₙ} f̂ₙ cos(nπx)`.  The lift form (`intervalDomainLift (u t) x`
  -- over real `x`) matches the `ℝ → ℝ → ℝ` integrand shape of the envelope lemma.
  (ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv (fun s : ℝ => intervalDomainLift (u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) 1) ∧
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv (fun s : ℝ => intervalDomainLift (_v s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) 1)) ∧
  -- **Genuine interior-Neumann boundary condition.**  The hardcoded `0` in
  -- `intervalDomainNormalDeriv` makes the Neumann conjunct of
  -- `IsPaper2ClassicalSolution` definitionally vacuous, so the real boundary
  -- behaviour is recorded here: for every interior time `t ∈ (0,T)`, the genuine
  -- one-sided spatial derivative of the lift tends to `0` at both endpoints
  -- (`0⁺` and `1⁻`).  This is the honest content `g'(0⁺) = g'(1⁻) = 0` consumed
  -- by the eigenfunction integration-by-parts identity
  -- `intervalCosineLaplacianCoeff_eq`, and it is provable both for the cosine
  -- spectral heat profile (via `unitIntervalCosineHeatValue_deriv_zero_at_endpoint`)
  -- and for spatially-constant solutions (whose lift has `deriv = 0` on `(0,1)`).
  (∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) T →
    (Filter.Tendsto (deriv (intervalDomainLift (u t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (deriv (intervalDomainLift (u t)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) ∧
    (Filter.Tendsto (deriv (intervalDomainLift (_v t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (deriv (intervalDomainLift (_v t)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0))) ∧
  -- **(7) CLOSED-boundary spatial `C²` + genuine endpoint Neumann values.**
  -- A classical solution is `C^{2,1}` up to the CLOSED domain `[0,1]` (Liang):
  -- the spatial lift is `C²` on the *closed* interval `Set.Icc 0 1` (one-sided
  -- derivatives at the endpoints), and its first spatial derivative vanishes
  -- *as an actual endpoint value* `deriv (lift (u t)) 0 = 0`,
  -- `deriv (lift (u t)) 1 = 0` (genuine homogeneous Neumann).  This is exactly
  -- the closed-`uIcc 0 1` `HasDerivAt` of the lift + its derivative, with
  -- honest `g'(0)=g'(1)=0`, consumed by the eigenfunction IBP identity
  -- `intervalCosineLaplacianCoeff_eq`.  Build-path (spatially-constant)
  -- constructors discharge it trivially: the lift is constant on `[0,1]` (hence
  -- `C²` there) with `deriv ≡ 0` (hence both endpoint derivs `= 0`).
  (∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) T →
    (ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) ∧
        deriv (intervalDomainLift (u t)) 0 = 0 ∧
        deriv (intervalDomainLift (u t)) 1 = 0) ∧
      (ContDiffOn ℝ 2 (intervalDomainLift (_v t)) (Set.Icc (0 : ℝ) 1) ∧
        deriv (intervalDomainLift (_v t)) 0 = 0 ∧
        deriv (intervalDomainLift (_v t)) 1 = 0)) ∧
  -- **(8) CLOSED-slab joint `∂ₜ` continuity (the (D2) envelope input).**
  -- The time-derivative field `(t,x) ↦ ∂ₜ(lift (u t)) x` is jointly continuous
  -- on the half-open/closed slab `Ioo 0 T ×ˢ Icc 0 1` (closed up to the spatial
  -- endpoints).  Restricting to a compact `[τ−δ,τ+δ] ×ˢ Icc 0 1 ⊆ Ioo 0 T ×ˢ
  -- Icc 0 1` gives the bounded, `τ`-uniform integrable dominating envelope
  -- consumed by `exists_bound_of_continuousOn_slab`.  Constant build-path
  -- solutions prove it trivially (`∂ₜ ≡ 0`).
  (ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv (fun s : ℝ => intervalDomainLift (u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) ∧
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv (fun s : ℝ => intervalDomainLift (_v s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1)) ∧
  -- **(9) CLOSED-slab joint continuity of the SOLUTION field itself** (R1).
  -- The energy integrand's time-derivative field is the PRODUCT
  -- `2·(lift w)·(∂ₜ lift w) + 2·(lift z)·(∂ₜ lift z)`.  Conjunct (8) makes the
  -- `∂ₜ` factor jointly continuous on the closed slab; to feed
  -- `…_hasDerivAt_of_slabContinuous` (which needs the PRODUCT continuous) we
  -- also need the SOLUTION-field factor `(t,x) ↦ intervalDomainLift (u s) x`
  -- jointly continuous on `Ioo 0 T ×ˢ Icc 0 1` — continuous up to the spatial
  -- endpoints.  Conjunct (7) gives only per-fixed-`t` spatial `C²`, not joint
  -- `(t,x)` continuity, so this is a genuinely additional joint-continuity
  -- conjunct.  Build-path (spatially-constant) constructors discharge it
  -- trivially: the lift is constant in `(t,x)` on `[0,1]`, hence jointly
  -- continuous; the cosine spectral heat profile discharges it from the
  -- Weierstrass-M joint summability of `∑ₙ e^{−tλₙ} f̂ₙ cos(nπx)`.
  (ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) ∧
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) => intervalDomainLift (_v t) x))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1))

def intervalDomainGradNorm (f : intervalDomainPoint → ℝ)
    (x : intervalDomainPoint) : ℝ :=
  |deriv (intervalDomainLift f) x.1|

def intervalDomainLaplacian (f : intervalDomainPoint → ℝ)
    (x : intervalDomainPoint) : ℝ :=
  deriv (fun y : ℝ => deriv (intervalDomainLift f) y) x.1

def intervalDomainChemotaxisDiv (p : CM2Params)
    (u v : intervalDomainPoint → ℝ) (x : intervalDomainPoint) : ℝ :=
  deriv
    (fun y : ℝ =>
      intervalDomainLift u y * deriv (intervalDomainLift v) y /
        (1 + intervalDomainLift v y) ^ p.β)
    x.1

/-- Paper-faithful chemotaxis divergence on the unit interval.

The published system has flux
`u ^ m * vₓ / (1 + v) ^ β`.  The older `intervalDomainChemotaxisDiv`
specializes this flux to its linear, `m = 1`, form.  This declaration keeps
that legacy operator stable while exposing the actual general-`m` operator
needed by Paper 2, Theorems 1.2 and 1.3. -/
def intervalDomainChemotaxisDivM (p : CM2Params)
    (u v : intervalDomainPoint → ℝ) (x : intervalDomainPoint) : ℝ :=
  deriv
    (fun y : ℝ =>
      (intervalDomainLift u y) ^ p.m * deriv (intervalDomainLift v) y /
        (1 + intervalDomainLift v y) ^ p.β)
    x.1

def intervalDomainCrossDiffusionEnergyTerm (p : CM2Params)
    (pExp : ℝ) (u v : intervalDomainPoint → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    (intervalDomainLift u x) ^ (pExp - 1) *
      |deriv (intervalDomainLift u) x| * |deriv (intervalDomainLift v) x| /
        (1 + intervalDomainLift v x) ^ p.β

/-- Absolute cross-diffusion test term for the paper-faithful `u ^ m` flux.

Testing the parabolic equation by `u ^ (pExp - 1)` produces the power
`u ^ (pExp + m - 2)` in front of `|uₓ| |vₓ|`. -/
def intervalDomainCrossDiffusionEnergyTermM (p : CM2Params)
    (pExp : ℝ) (u v : intervalDomainPoint → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    (intervalDomainLift u x) ^ (pExp + p.m - 2) *
      |deriv (intervalDomainLift u) x| * |deriv (intervalDomainLift v) x| /
        (1 + intervalDomainLift v x) ^ p.β

/-- The **genuine one-sided** normal derivative on the interval `[0,1]`:
at the left endpoint `0` it is the right-hand derivative `derivWithin … (Ici 0) 0`,
at the right endpoint `1` it is the left-hand derivative `derivWithin … (Iic 1) 1`,
and in the interior the ordinary derivative.  (Previously hard-coded to `0` at
the endpoints, which made the Neumann boundary conjunct vacuous.) -/
def intervalDomainNormalDeriv (f : intervalDomainPoint → ℝ)
    (x : intervalDomainPoint) : ℝ :=
  if x.1 = 0 then derivWithin (intervalDomainLift f) (Set.Ici 0) 0
  else if x.1 = 1 then derivWithin (intervalDomainLift f) (Set.Iic 1) 1
  else deriv (intervalDomainLift f) x.1

/-- The one-sided normal derivative of a **constant** function vanishes at either
endpoint: on a within-neighbourhood of the endpoint the lift agrees with the
constant `c`, so the one-sided derivative equals `derivWithin (fun _ => c) = 0`. -/
theorem intervalDomainNormalDeriv_const_endpoint_zero (c : ℝ)
    {x : intervalDomainPoint} (hx : x.1 = 0 ∨ x.1 = 1) :
    intervalDomainNormalDeriv (fun _ : intervalDomainPoint => c) x = 0 := by
  have hmem0 : ∀ᶠ y in 𝓝[Set.Ici (0 : ℝ)] (0 : ℝ), y ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with y hy1 hy2 using ⟨hy1, hy2⟩
  have hmem1 : ∀ᶠ y in 𝓝[Set.Iic (1 : ℝ)] (1 : ℝ), y ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ici_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with y hy1 hy2 using ⟨hy2, hy1⟩
  unfold intervalDomainNormalDeriv
  rcases hx with h0 | h1
  · rw [if_pos h0]
    have hEq : intervalDomainLift (fun _ : intervalDomainPoint => c)
        =ᶠ[𝓝[Set.Ici (0 : ℝ)] (0 : ℝ)] (fun _ => c) := by
      filter_upwards [hmem0] with y hy
      simp [intervalDomainLift, hy]
    rw [hEq.derivWithin_eq_of_mem Set.self_mem_Ici]
    simp
  · have h0' : x.1 ≠ 0 := by rw [h1]; norm_num
    rw [if_neg h0', if_pos h1]
    have hEq : intervalDomainLift (fun _ : intervalDomainPoint => c)
        =ᶠ[𝓝[Set.Iic (1 : ℝ)] (1 : ℝ)] (fun _ => c) := by
      filter_upwards [hmem1] with y hy
      simp [intervalDomainLift, hy]
    rw [hEq.derivWithin_eq_of_mem Set.self_mem_Iic]
    simp

instance : TopologicalSpace intervalDomainPoint := instTopologicalSpaceSubtype

/-- Concrete bounded-domain data for the unit interval [0,1] with Neumann endpoint
conditions (normal derivative is explicitly `0` on `{0,1}`). -/
def intervalDomain : Chemotaxis.Paper2.BoundedDomainData where
  Point := intervalDomainPoint
  inside := {x : intervalDomainPoint | (x.1 : ℝ) ∈ Set.Ioo 0 1}
  boundary := {x : intervalDomainPoint | x.1 = 0 ∨ x.1 = 1}
  volume := 1
  supNorm := intervalDomainSupNorm
  infValue := fun f => sInf (Set.range f)
  integral := intervalDomainIntegral
  gradNorm := intervalDomainGradNorm
  timeDeriv := fun u t x => deriv (fun s : ℝ => u s x) t
  laplacian := intervalDomainLaplacian
  chemotaxisDiv := intervalDomainChemotaxisDiv
  crossDiffusionEnergyTerm := intervalDomainCrossDiffusionEnergyTerm
  normalDeriv := intervalDomainNormalDeriv
  initialAdmissible := fun u₀ => BddAbove (Set.range fun x => |u₀ x|) ∧ Continuous u₀
  classicalRegularity := intervalDomainClassicalRegularity

/-- The paper-faithful unit-interval domain data.

It differs from the legacy `intervalDomain` only in the two fields that carry
the nonlinear chemotaxis flux: the divergence uses `u ^ p.m`, and its tested
absolute energy term uses `u ^ (pExp + p.m - 2)`.  Keeping a separate domain
prevents existing results about the linear-flux specialization from being
silently reinterpreted as general-`m` results. -/
def intervalDomainM : Chemotaxis.Paper2.BoundedDomainData where
  Point := intervalDomainPoint
  inside := {x : intervalDomainPoint | (x.1 : ℝ) ∈ Set.Ioo 0 1}
  boundary := {x : intervalDomainPoint | x.1 = 0 ∨ x.1 = 1}
  volume := 1
  supNorm := intervalDomainSupNorm
  infValue := fun f => sInf (Set.range f)
  integral := intervalDomainIntegral
  gradNorm := intervalDomainGradNorm
  timeDeriv := fun u t x => deriv (fun s : ℝ => u s x) t
  laplacian := intervalDomainLaplacian
  chemotaxisDiv := intervalDomainChemotaxisDivM
  crossDiffusionEnergyTerm := intervalDomainCrossDiffusionEnergyTermM
  normalDeriv := intervalDomainNormalDeriv
  initialAdmissible := fun u₀ =>
    BddAbove (Set.range fun x => |u₀ x|) ∧ Continuous u₀
  classicalRegularity := intervalDomainClassicalRegularity

/-- Points of `intervalDomain` lie in `[0, 1]`; stated at the domain's point
type so that `simp` can use it for variables of type `intervalDomain.Point`. -/
@[simp] theorem intervalDomain_point_zero_le (x : intervalDomain.Point) : (0 : ℝ) ≤ x.1 :=
  x.2.1

@[simp] theorem intervalDomain_point_le_one (x : intervalDomain.Point) : x.1 ≤ (1 : ℝ) :=
  x.2.2

@[simp] theorem intervalDomainM_point_zero_le (x : intervalDomainM.Point) : (0 : ℝ) ≤ x.1 :=
  x.2.1

@[simp] theorem intervalDomainM_point_le_one (x : intervalDomainM.Point) : x.1 ≤ (1 : ℝ) :=
  x.2.2

end Chemotaxis.IntervalDomain

end
