/-
  Chemotaxis/Paper2/IntervalDomainLemma21.lean

  Paper 2 Lemma 2.1 on intervalDomain: concrete heat-semigroup bridge.

  This file connects the already proved unit-interval heat estimates to the
  Paper2 interval-domain function interface.  The concrete
  `intervalDomainSemigroupEstimateData` below uses the real interval `Lp`
  seminorm, the restricted interval heat helper, and its spatial derivative.

  The field-level H0.1/H0.2 estimates are holds.  The current
  interval-domain bootstrap files do not unfold the sharp `Lemma_2_3` or
  `Lemma_2_4` factors; they only pass `Lemma_2_1` as an assembly parameter.
  Consequently the route below exposes the nonsharp estimates that are
  currently available from H0.1/H0.2 and keeps the exact statement-layer
  frontiers separate: exponential damping in `Lemma_2_1`, a fractional graph
  norm compatible with `S(t)-I`, a genuine Sobolev embedding norm for the
  first branch of `Lemma_2_2`, and the sharp `t^{-1/2}` divergence singularity
  in `Lemma_2_3`/`Lemma_2_4`.
-/
import Chemotaxis.Paper2.GlobalExistenceCriteria
import Chemotaxis.PDE.Interval.HeatKernelGradientEstimates

open Chemotaxis.PDE

open MeasureTheory
open scoped ENNReal lp

noncomputable section

namespace Chemotaxis.Paper2.IntervalDomainLemma21

open Chemotaxis.IntervalDomain
open Chemotaxis.HeatKernelGradientEstimates

/-! ### Concrete interval-domain heat-semigroup interface -/

/-- The `LpSeminorm` used for interval-domain functions through the concrete
zero-extension `intervalDomainLift`. -/
def intervalDomainLpNorm (q : ℝ) (u : intervalDomain.Point → ℝ) : ℝ :=
  lpNorm (intervalDomainLift u) (ENNReal.ofReal q) (intervalMeasure 1)

/-- The restricted reflected heat operator as an interval-domain point
function.  This is the H0.1 helper operator on the unit interval. -/
def intervalDomainHeatSemigroup
    (t : ℝ) (u : intervalDomain.Point → ℝ) :
    intervalDomain.Point → ℝ :=
  fun x => intervalSemigroupOperator 1 t (intervalDomainLift u) x.1

/-- Real-valued `lpNorm` respects almost-everywhere equality.  Mathlib has the
corresponding theorem for `eLpNorm`; this is the `toReal` wrapper needed by the
statement-layer real norms. -/
theorem lpNorm_congr_ae_real
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {p : ℝ≥0∞} {μ : Measure α} {f g : α → E}
    (hfg : f =ᵐ[μ] g) :
    lpNorm f p μ = lpNorm g p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · have hg : AEStronglyMeasurable g μ :=
      (aestronglyMeasurable_congr hfg).mp hf
    rw [← toReal_eLpNorm hf, ← toReal_eLpNorm hg, eLpNorm_congr_ae hfg]
  · have hg : ¬ AEStronglyMeasurable g μ := by
      intro hg
      exact hf ((aestronglyMeasurable_congr hfg).mpr hg)
    simp [lpNorm, hf, hg]

/-- On the restricted unit interval measure, lifting the point-function heat
output agrees almost everywhere with the real-line helper operator. -/
theorem intervalDomainHeatSemigroup_lift_ae_eq
    (t : ℝ) (u : intervalDomain.Point → ℝ) :
    intervalDomainLift (intervalDomainHeatSemigroup t u)
      =ᵐ[intervalMeasure 1]
        fun x : ℝ => intervalSemigroupOperator 1 t (intervalDomainLift u) x := by
  unfold intervalMeasure intervalSet
  filter_upwards
    [MeasureTheory.self_mem_ae_restrict
      (show MeasurableSet (Set.Icc (0 : ℝ) 1) by simp)] with x hx
  simp [intervalDomainLift, intervalDomainHeatSemigroup, hx]

/-- The point-function heat output has the same `LpSeminorm` as the concrete
real helper operator on `[0,1]`. -/
theorem intervalDomainHeatSemigroup_lpNorm_eq
    (q t : ℝ) (u : intervalDomain.Point → ℝ) :
    intervalDomainLpNorm q (intervalDomainHeatSemigroup t u) =
      lpNorm
        (fun x : ℝ => intervalSemigroupOperator 1 t (intervalDomainLift u) x)
        (ENNReal.ofReal q) (intervalMeasure 1) := by
  exact lpNorm_congr_ae_real
    (intervalDomainHeatSemigroup_lift_ae_eq t u)

/-! ### H0.1/H0.2 estimates specialized to intervalDomain -/


/-- H0.1 contraction endpoint specialized to `intervalDomain`: the concrete
unit-interval helper heat operator is an `L^p` contraction. -/
theorem intervalDomainHeat_Lp_contraction_from_memLp
    {t p r : ℝ} (ht : 0 < t) (hrp : r.HolderConjugate p)
    {u : intervalDomain.Point → ℝ}
    (hu_mem :
      MemLp (intervalDomainLift u) (ENNReal.ofReal p) (intervalMeasure 1)) :
    intervalDomainLpNorm p (intervalDomainHeatSemigroup t u) ≤
      intervalDomainLpNorm p u := by
  rw [intervalDomainHeatSemigroup_lpNorm_eq]
  exact intervalHeatSemigroup_Lp_contraction
    (L := 1) (t := t) (p := p) (r := r)
    ht hrp (f := intervalDomainLift u) hu_mem

/-- H0.2 specialized to `intervalDomain`: finite `L^p → L^q` smoothing for
the spatial derivative of the unit-interval helper heat operator. -/
theorem intervalDomainHeat_grad_Lp_Lq_bound_from_memLp
    {t p q : ℝ} (ht : 0 < t) (hp : 1 ≤ p) (hq : 0 < q)
    {u : intervalDomain.Point → ℝ}
    (hu_mem :
      MemLp (intervalDomainLift u) (ENNReal.ofReal p) (intervalMeasure 1)) :
    lpNorm
        (fun x : ℝ =>
          deriv
            (fun z : ℝ =>
              intervalSemigroupOperator 1 t (intervalDomainLift u) z) x)
        (ENNReal.ofReal q) (intervalMeasure 1) ≤
      heatGradientL1LinftyFactor t * intervalDomainLpNorm p u := by
  exact unitIntervalSemigroupOperator_grad_Lp_Lq_lpNorm_bound
    (t := t) (p := p) (q := q) ht hp hq
    (f := intervalDomainLift u) hu_mem


/-! ### Concrete `SemigroupEstimateData` for the interval heat helper -/

/-- The one-dimensional divergence semigroup field represented by the spatial
derivative of the concrete interval heat helper. -/
def intervalDomainHeatDivergenceSemigroup
    (t : ℝ) (u : intervalDomain.Point → ℝ) :
    intervalDomain.Point → ℝ :=
  fun x =>
    deriv
      (fun z : ℝ =>
        intervalSemigroupOperator 1 t (intervalDomainLift u) z) x.1

/-- On the restricted unit interval measure, lifting the point-function
divergence output agrees almost everywhere with the real-line derivative of
the helper heat operator. -/
theorem intervalDomainHeatDivergenceSemigroup_lift_ae_eq
    (t : ℝ) (u : intervalDomain.Point → ℝ) :
    intervalDomainLift (intervalDomainHeatDivergenceSemigroup t u)
      =ᵐ[intervalMeasure 1]
        fun x : ℝ =>
          deriv
            (fun z : ℝ =>
              intervalSemigroupOperator 1 t (intervalDomainLift u) z) x := by
  unfold intervalMeasure intervalSet
  filter_upwards
    [MeasureTheory.self_mem_ae_restrict
      (show MeasurableSet (Set.Icc (0 : ℝ) 1) by simp)] with x hx
  simp [intervalDomainLift, intervalDomainHeatDivergenceSemigroup, hx]

/-- The divergence point-function output has the same `LpSeminorm` as the
real-line derivative of the helper heat operator on `[0,1]`. -/
theorem intervalDomainHeatDivergenceSemigroup_lpNorm_eq
    (q t : ℝ) (u : intervalDomain.Point → ℝ) :
    intervalDomainLpNorm q (intervalDomainHeatDivergenceSemigroup t u) =
      lpNorm
        (fun x : ℝ =>
          deriv
            (fun z : ℝ =>
              intervalSemigroupOperator 1 t (intervalDomainLift u) z) x)
        (ENNReal.ofReal q) (intervalMeasure 1) := by
  exact lpNorm_congr_ae_real
    (intervalDomainHeatDivergenceSemigroup_lift_ae_eq t u)

/-- Concrete interval-domain semigroup estimate data backed by the proved
heat-kernel operators.  The remaining abstract Paper2 lemma fields are not
assumed here; they must be proved from the displayed operators. -/
def intervalDomainSemigroupEstimateData :
    SemigroupEstimateData intervalDomain where
  lpNorm := intervalDomainLpNorm
  vectorLpNorm := intervalDomainLpNorm
  fractionalNorm := fun _ q u => intervalDomainLpNorm q u
  semigroup := intervalDomainHeatSemigroup
  divergenceSemigroup := intervalDomainHeatDivergenceSemigroup
  embeddingNorm := fun _ r _ u => intervalDomainLpNorm r u


/-- H0.2 routed through the concrete `SemigroupEstimateData` object, in the
currently proved nonsharp derivative endpoint. -/
theorem intervalDomainSemigroupEstimateData_divergence_Lp_Lq_bound_from_memLp
    {t p q : ℝ} (ht : 0 < t) (hp : 1 ≤ p) (hq : 0 < q)
    {u : intervalDomain.Point → ℝ}
    (hu_mem :
      MemLp (intervalDomainLift u) (ENNReal.ofReal p) (intervalMeasure 1)) :
    intervalDomainSemigroupEstimateData.lpNorm q
        (intervalDomainSemigroupEstimateData.divergenceSemigroup t u) ≤
      heatGradientL1LinftyFactor t *
        intervalDomainSemigroupEstimateData.vectorLpNorm p u := by
  rw [intervalDomainSemigroupEstimateData]
  change intervalDomainLpNorm q
      (intervalDomainHeatDivergenceSemigroup t u) ≤
    heatGradientL1LinftyFactor t * intervalDomainLpNorm p u
  rw [intervalDomainHeatDivergenceSemigroup_lpNorm_eq]
  exact intervalDomainHeat_grad_Lp_Lq_bound_from_memLp
    (t := t) (p := p) (q := q) ht hp hq (u := u) hu_mem

/-! ### Current downstream nonsharp route -/

/-- Nonsharp `S(t)` route currently consumed downstream: for the concrete
data, the chosen fractional norm is the underlying `L^q` norm, and the helper
heat semigroup is an `L^q` contraction for `q > 1` with a Holder conjugate. -/
theorem intervalDomainSemigroupEstimateData_fractional_semigroup_Lq_contraction
    {sigma t q r : ℝ} (ht : 0 < t) (hrq : r.HolderConjugate q)
    {u : intervalDomain.Point → ℝ}
    (hu_mem :
      MemLp (intervalDomainLift u) (ENNReal.ofReal q) (intervalMeasure 1)) :
    intervalDomainSemigroupEstimateData.fractionalNorm sigma q
        (intervalDomainSemigroupEstimateData.semigroup t u) ≤
      intervalDomainSemigroupEstimateData.lpNorm q u := by
  simpa [intervalDomainSemigroupEstimateData] using
    intervalDomainHeat_Lp_contraction_from_memLp
      (t := t) (p := q) (r := r) ht hrq (u := u) hu_mem

/-- Nonsharp same-exponent divergence route in the form used by the current
interval-domain bootstrap chain.  This is the H0.2 endpoint with `p = q`. -/
theorem intervalDomainSemigroupEstimateData_divergence_Lq_nonsharp_bound
    {t q : ℝ} (ht : 0 < t) (hq : 1 < q)
    {phi : intervalDomain.Point → ℝ}
    (hphi_mem :
      MemLp (intervalDomainLift phi) (ENNReal.ofReal q) (intervalMeasure 1)) :
    intervalDomainSemigroupEstimateData.lpNorm q
        (intervalDomainSemigroupEstimateData.divergenceSemigroup t phi) ≤
      heatGradientL1LinftyFactor t *
        intervalDomainSemigroupEstimateData.vectorLpNorm q phi := by
  exact intervalDomainSemigroupEstimateData_divergence_Lp_Lq_bound_from_memLp
    (t := t) (p := q) (q := q) ht hq.le (lt_trans zero_lt_one hq)
    (u := phi) hphi_mem

/-- Since the current concrete `fractionalNorm` is the underlying `L^q` norm,
the same nonsharp H0.2 divergence route also controls the fractional
divergence expression. -/
theorem intervalDomainSemigroupEstimateData_fractional_divergence_nonsharp_bound
    {sigma t q : ℝ} (ht : 0 < t) (hq : 1 < q)
    {phi : intervalDomain.Point → ℝ}
    (hphi_mem :
      MemLp (intervalDomainLift phi) (ENNReal.ofReal q) (intervalMeasure 1)) :
    intervalDomainSemigroupEstimateData.fractionalNorm sigma q
        (intervalDomainSemigroupEstimateData.divergenceSemigroup t phi) ≤
      heatGradientL1LinftyFactor t *
        intervalDomainSemigroupEstimateData.vectorLpNorm q phi := by
  simpa [intervalDomainSemigroupEstimateData] using
    intervalDomainSemigroupEstimateData_divergence_Lq_nonsharp_bound
      (t := t) (q := q) ht hq (phi := phi) hphi_mem

/-- The concrete same-exponent embedding field is exactly the chosen
`fractionalNorm`; this discharges the `Lemma_2_2` same-exponent branch for the
current interval route without projecting an abstract hypothesis. -/
theorem intervalDomainSemigroupEstimateData_embedding_same_exponent_bound
    {theta sigma q : ℝ} (u : intervalDomain.Point → ℝ) :
    intervalDomainSemigroupEstimateData.embeddingNorm theta q sigma u ≤
      intervalDomainSemigroupEstimateData.fractionalNorm sigma q u := by
  simp [intervalDomainSemigroupEstimateData]

/-- Nonsharp `Lemma_2_1` first-branch route currently available from H0.1:
the concrete semigroup is an `L^q` contraction, stated in the same
constant-witness style as the paper lemma but without the extra exponential
and `t^{-sigma}` factors. -/
theorem intervalDomainSemigroupEstimateData_Lemma_2_1_nonsharp_semigroup_branch :
    ∀ sigma q r : ℝ, 0 ≤ sigma → 1 ≤ q → r.HolderConjugate q →
      ∃ C > 0, ∀ t > 0, ∀ u : intervalDomain.Point → ℝ,
        MemLp (intervalDomainLift u) (ENNReal.ofReal q) (intervalMeasure 1) →
          intervalDomainSemigroupEstimateData.fractionalNorm sigma q
              (intervalDomainSemigroupEstimateData.semigroup t u) ≤
            C * intervalDomainSemigroupEstimateData.lpNorm q u := by
  intro sigma q r _hsigma _hq hrq
  refine ⟨1, zero_lt_one, ?_⟩
  intro t ht u hu
  simpa using
    intervalDomainSemigroupEstimateData_fractional_semigroup_Lq_contraction
      (sigma := sigma) (t := t) (q := q) (r := r) ht hrq
      (u := u) hu

/-- Same-exponent embedding route for the second branch of `Lemma_2_2`, in
the paper's existential-constant shape. -/
theorem intervalDomainSemigroupEstimateData_Lemma_2_2_nonsharp_same_branch :
    ∀ sigma q theta, 0 ≤ theta →
      theta < 2 * sigma - intervalDomain.volume / q →
        ∃ C > 0, ∀ u : intervalDomain.Point → ℝ,
          intervalDomainSemigroupEstimateData.embeddingNorm theta q sigma u ≤
            C * intervalDomainSemigroupEstimateData.fractionalNorm sigma q u := by
  intro sigma q theta _htheta _hcond
  refine ⟨1, zero_lt_one, ?_⟩
  intro u
  simpa using
    intervalDomainSemigroupEstimateData_embedding_same_exponent_bound
      (theta := theta) (sigma := sigma) (q := q) u

/-- Diagonal instance of the first branch of `Lemma_2_2`: the current
nonsharp route proves the embedding field when the target exponent is the
same as the source exponent. -/
theorem intervalDomainSemigroupEstimateData_Lemma_2_2_nonsharp_diagonal_branch :
    ∀ sigma q k, 0 ≤ sigma → 1 ≤ q →
      k - intervalDomain.volume / q < 2 * sigma - intervalDomain.volume / q →
        ∃ C > 0, ∀ u : intervalDomain.Point → ℝ,
          intervalDomainSemigroupEstimateData.embeddingNorm k q sigma u ≤
            C * intervalDomainSemigroupEstimateData.fractionalNorm sigma q u := by
  intro sigma q k _hsigma _hq _hcond
  refine ⟨1, zero_lt_one, ?_⟩
  intro u
  simpa using
    intervalDomainSemigroupEstimateData_embedding_same_exponent_bound
      (theta := k) (sigma := sigma) (q := q) u

/-- Nonsharp `Lemma_2_3` route from H0.2, in existential-constant form.
The factor is the currently proved heat-gradient endpoint. -/
theorem intervalDomainSemigroupEstimateData_Lemma_2_3_nonsharp :
    ∃ C > 0, ∀ q > 1, ∀ t > 0, ∀ phi : intervalDomain.Point → ℝ,
      MemLp (intervalDomainLift phi) (ENNReal.ofReal q) (intervalMeasure 1) →
        intervalDomainSemigroupEstimateData.lpNorm q
            (intervalDomainSemigroupEstimateData.divergenceSemigroup t phi) ≤
          C * heatGradientL1LinftyFactor t *
            intervalDomainSemigroupEstimateData.vectorLpNorm q phi := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro q hq t ht phi hphi
  simpa [mul_assoc] using
    intervalDomainSemigroupEstimateData_divergence_Lq_nonsharp_bound
      (t := t) (q := q) ht hq (phi := phi) hphi

/-- Nonsharp `Lemma_2_4` route from H0.2.  Since the concrete
`fractionalNorm` is the underlying `L^q` norm, this is the same derivative
estimate in the fractional field. -/
theorem intervalDomainSemigroupEstimateData_Lemma_2_4_nonsharp :
    ∀ sigma q, 0 < sigma → 1 < q →
      ∃ C > 0, ∀ t > 0, ∀ phi : intervalDomain.Point → ℝ,
        MemLp (intervalDomainLift phi) (ENNReal.ofReal q) (intervalMeasure 1) →
          intervalDomainSemigroupEstimateData.fractionalNorm sigma q
              (intervalDomainSemigroupEstimateData.divergenceSemigroup t phi) ≤
            C * heatGradientL1LinftyFactor t *
              intervalDomainSemigroupEstimateData.vectorLpNorm q phi := by
  intro sigma q _hsigma hq
  refine ⟨1, zero_lt_one, ?_⟩
  intro t ht phi hphi
  simpa [mul_assoc] using
    intervalDomainSemigroupEstimateData_fractional_divergence_nonsharp_bound
      (sigma := sigma) (t := t) (q := q) ht hq (phi := phi) hphi



/-! ### Exact Paper2 route obstructions for the current data -/




/-! ### Fractional semigroup multiplier estimates -/

/-- Elementary bound used for fractional time regularity:
`1 - exp(-x) ≤ x` on the nonnegative half-line. -/
theorem one_sub_exp_neg_le_self (x : ℝ) :
    1 - Real.exp (-x) ≤ x := by
  have h := Real.add_one_le_exp (-x)
  linarith

/-- For `0 < σ ≤ 1`, the heat multiplier difference is bounded by the
fractional power of the time-frequency product. -/
theorem abs_exp_neg_sub_one_le_rpow
    {x sigma : ℝ} (hx : 0 ≤ x) (hsigma_pos : 0 < sigma)
    (hsigma_le : sigma ≤ 1) :
    |Real.exp (-x) - 1| ≤ x ^ sigma := by
  have hexp_le_one : Real.exp (-x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hexp_le_one)]
  by_cases hx_le_one : x ≤ 1
  · have hbasic : 1 - Real.exp (-x) ≤ x :=
      one_sub_exp_neg_le_self x
    have hx_pow : x ≤ x ^ sigma := by
      have hpow : x ^ (1 : ℝ) ≤ x ^ sigma :=
        Real.rpow_le_rpow_of_exponent_ge' hx hx_le_one
          (le_of_lt hsigma_pos) hsigma_le
      simpa [Real.rpow_one] using hpow
    have hneg : -(Real.exp (-x) - 1) = 1 - Real.exp (-x) := by ring
    rw [hneg]
    exact hbasic.trans hx_pow
  · have hone_le_x : 1 ≤ x := le_of_not_ge hx_le_one
    have hone_le_pow : 1 ≤ x ^ sigma :=
      Real.one_le_rpow hone_le_x (le_of_lt hsigma_pos)
    have hdiff_le_one : 1 - Real.exp (-x) ≤ 1 := by
      have hnonneg : 0 ≤ Real.exp (-x) := Real.exp_nonneg _
      linarith
    have hneg : -(Real.exp (-x) - 1) = 1 - Real.exp (-x) := by ring
    rw [hneg]
    exact hdiff_le_one.trans hone_le_pow

/-- Rescaled form of `abs_exp_neg_sub_one_le_rpow`, suitable for spectral
coefficients with eigenvalue `λ`. -/
theorem heat_time_multiplier_difference_le_fractional
    {lambda t sigma : ℝ} (hlambda : 0 ≤ lambda) (ht : 0 < t)
    (hsigma_pos : 0 < sigma) (hsigma_le : sigma ≤ 1) :
    |Real.exp (-(t * lambda)) - 1| ≤ t ^ sigma * lambda ^ sigma := by
  have htl_nonneg : 0 ≤ t * lambda := mul_nonneg (le_of_lt ht) hlambda
  have h :=
    abs_exp_neg_sub_one_le_rpow
      (x := t * lambda) (sigma := sigma) htl_nonneg
      hsigma_pos hsigma_le
  rwa [Real.mul_rpow (le_of_lt ht) hlambda] at h




/-! ### Finite spectral-coefficient consequences -/

/-- Single-coefficient form of the fractional `S(t)-I` multiplier estimate. -/
theorem spectralCoeff_heat_difference_sq_le
    {lambda t sigma : ℝ} {a : ℂ}
    (hlambda : 0 ≤ lambda) (ht : 0 < t)
    (hsigma_pos : 0 < sigma) (hsigma_le : sigma ≤ 1) :
    ‖(((Real.exp (-(t * lambda)) - 1 : ℝ) : ℂ) * a)‖ ^ 2 ≤
      ((t ^ sigma * lambda ^ sigma) ^ 2) * ‖a‖ ^ 2 := by
  have habs :=
    heat_time_multiplier_difference_le_fractional
      (lambda := lambda) (t := t) (sigma := sigma)
      hlambda ht hsigma_pos hsigma_le
  have hscale_nonneg : 0 ≤ t ^ sigma * lambda ^ sigma := by
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _)
      (Real.rpow_nonneg hlambda _)
  have hnorm_nonneg : 0 ≤ ‖a‖ := norm_nonneg a
  have hmul :
      |Real.exp (-(t * lambda)) - 1| * ‖a‖ ≤
        (t ^ sigma * lambda ^ sigma) * ‖a‖ :=
    mul_le_mul_of_nonneg_right habs hnorm_nonneg
  have hlhs_nonneg :
      0 ≤ |Real.exp (-(t * lambda)) - 1| * ‖a‖ :=
    mul_nonneg (abs_nonneg _) hnorm_nonneg
  have hrhs_nonneg :
      0 ≤ (t ^ sigma * lambda ^ sigma) * ‖a‖ :=
    mul_nonneg hscale_nonneg hnorm_nonneg
  calc
    ‖(((Real.exp (-(t * lambda)) - 1 : ℝ) : ℂ) * a)‖ ^ 2
        =
          (|Real.exp (-(t * lambda)) - 1| * ‖a‖) ^ 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ((t ^ sigma * lambda ^ sigma) * ‖a‖) ^ 2 := by
            nlinarith
    _ = ((t ^ sigma * lambda ^ sigma) ^ 2) * ‖a‖ ^ 2 := by
            ring




/-! ### Infinite coefficient-energy estimates with explicit domain hypotheses -/

/-- Spectral fractional coefficient energy for the unit-interval Neumann
cosine spectrum.  The value is meaningful when the displayed series is
summable; the theorems below keep that summability hypothesis explicit. -/
def spectralCoeffFractionalEnergy (sigma : ℝ) (a : ℕ → ℂ) : ℝ :=
  ∑' n : ℕ,
    (unitIntervalCosineEigenvalue n ^ sigma) ^ 2 * ‖a n‖ ^ 2

/-- The unweighted coefficient `ℓ²` energy. -/
def spectralCoeffL2Energy (a : ℕ → ℂ) : ℝ :=
  ∑' n : ℕ, ‖a n‖ ^ 2

/-- Square-root form of the spectral fractional coefficient energy. -/
def spectralCoeffFractionalNorm (sigma : ℝ) (a : ℕ → ℂ) : ℝ :=
  Real.sqrt (spectralCoeffFractionalEnergy sigma a)


/-- Fractional coefficient energy is nonnegative. -/
theorem spectralCoeffFractionalEnergy_nonneg
    (sigma : ℝ) (a : ℕ → ℂ) :
    0 ≤ spectralCoeffFractionalEnergy sigma a := by
  exact tsum_nonneg fun n => mul_nonneg (sq_nonneg _) (sq_nonneg _)


/-- Under finite fractional coefficient energy, the coefficient series for
`S(t)-I` is summable. -/
theorem spectralCoeff_heat_difference_sq_summable
    {t sigma : ℝ} (a : ℕ → ℂ)
    (ht : 0 < t) (hsigma_pos : 0 < sigma) (hsigma_le : sigma ≤ 1)
    (henergy :
      Summable fun n : ℕ =>
        (unitIntervalCosineEigenvalue n ^ sigma) ^ 2 * ‖a n‖ ^ 2) :
    Summable fun n : ℕ =>
      ‖(((Real.exp (-(t * unitIntervalCosineEigenvalue n)) - 1 : ℝ) : ℂ) *
        a n)‖ ^ 2 := by
  apply Summable.of_nonneg_of_le
    (fun n => sq_nonneg _)
    ?_
    (henergy.mul_left ((t ^ sigma) ^ 2))
  intro n
  have hlambda : 0 ≤ unitIntervalCosineEigenvalue n := by
    dsimp [unitIntervalCosineEigenvalue]
    positivity
  have hterm :=
    spectralCoeff_heat_difference_sq_le
      (lambda := unitIntervalCosineEigenvalue n) (t := t)
      (sigma := sigma) (a := a n)
      hlambda ht hsigma_pos hsigma_le
  calc
    ‖(((Real.exp (-(t * unitIntervalCosineEigenvalue n)) - 1 : ℝ) : ℂ) *
        a n)‖ ^ 2
        ≤
          ((t ^ sigma * unitIntervalCosineEigenvalue n ^ sigma) ^ 2) *
            ‖a n‖ ^ 2 :=
            hterm
    _ =
          (t ^ sigma) ^ 2 *
            ((unitIntervalCosineEigenvalue n ^ sigma) ^ 2 *
              ‖a n‖ ^ 2) := by
            ring

/-- Infinite-series coefficient-energy form of the fractional `S(t)-I`
estimate. -/
theorem spectralCoeff_heat_difference_tsum_le
    {t sigma : ℝ} (a : ℕ → ℂ)
    (ht : 0 < t) (hsigma_pos : 0 < sigma) (hsigma_le : sigma ≤ 1)
    (henergy :
      Summable fun n : ℕ =>
        (unitIntervalCosineEigenvalue n ^ sigma) ^ 2 * ‖a n‖ ^ 2) :
    (∑' n : ℕ,
      ‖(((Real.exp (-(t * unitIntervalCosineEigenvalue n)) - 1 : ℝ) : ℂ) *
        a n)‖ ^ 2) ≤
      (t ^ sigma) ^ 2 * spectralCoeffFractionalEnergy sigma a := by
  have hdiff :=
    spectralCoeff_heat_difference_sq_summable
      (a := a) ht hsigma_pos hsigma_le henergy
  have hmajor :
      Summable fun n : ℕ =>
        (t ^ sigma) ^ 2 *
          ((unitIntervalCosineEigenvalue n ^ sigma) ^ 2 *
            ‖a n‖ ^ 2) :=
    henergy.mul_left ((t ^ sigma) ^ 2)
  have hle :
      ∀ n : ℕ,
        ‖(((Real.exp (-(t * unitIntervalCosineEigenvalue n)) - 1 : ℝ) : ℂ) *
          a n)‖ ^ 2 ≤
          (t ^ sigma) ^ 2 *
            ((unitIntervalCosineEigenvalue n ^ sigma) ^ 2 *
              ‖a n‖ ^ 2) := by
    intro n
    have hlambda : 0 ≤ unitIntervalCosineEigenvalue n := by
      dsimp [unitIntervalCosineEigenvalue]
      positivity
    have hterm :=
      spectralCoeff_heat_difference_sq_le
        (lambda := unitIntervalCosineEigenvalue n) (t := t)
        (sigma := sigma) (a := a n)
        hlambda ht hsigma_pos hsigma_le
    calc
      ‖(((Real.exp (-(t * unitIntervalCosineEigenvalue n)) - 1 : ℝ) : ℂ) *
          a n)‖ ^ 2
          ≤
            ((t ^ sigma * unitIntervalCosineEigenvalue n ^ sigma) ^ 2) *
              ‖a n‖ ^ 2 :=
              hterm
      _ =
            (t ^ sigma) ^ 2 *
              ((unitIntervalCosineEigenvalue n ^ sigma) ^ 2 *
                ‖a n‖ ^ 2) := by
              ring
  have htsum := hdiff.tsum_le_tsum hle hmajor
  simpa [spectralCoeffFractionalEnergy, henergy.tsum_mul_left] using htsum




/-! ### Hilbert-basis coefficient bridge for finite sums -/




/-! ### L² coefficient model for the cosine Hilbert basis -/

/-- Package an explicitly square-summable coefficient sequence as an `ℓ²`
sequence. -/
def cosineCoeffLp2 (a : ℕ → ℂ)
    (ha : Summable fun n : ℕ => ‖a n‖ ^ 2) : ℓ²(ℕ, ℂ) := by
  refine ⟨a, ?_⟩
  change Memℓp (a : PreLp (fun _ : ℕ => ℂ)) (2 : ℝ≥0∞)
  simpa [Memℓp] using ha

/-- The `ℓ²` norm of packaged coefficients is the coefficient energy. -/
theorem cosineCoeffLp2_norm_sq
    (a : ℕ → ℂ) (ha : Summable fun n : ℕ => ‖a n‖ ^ 2) :
    ‖cosineCoeffLp2 a ha‖ ^ 2 = spectralCoeffL2Energy a := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h :=
    lp.norm_rpow_eq_tsum (E := fun _ : ℕ => ℂ)
      (p := (2 : ℝ≥0∞)) hp (cosineCoeffLp2 a ha)
  have hsimpa := h
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, spectralCoeffL2Energy] at hsimpa ⊢; exact hsimpa

/-- Reconstruct an interval `L²` vector from square-summable normalized cosine
coefficients. -/
def unitIntervalCosineLpFromCoeffs
    (a : ℕ → ℂ) (ha : Summable fun n : ℕ => ‖a n‖ ^ 2) :
    Lp ℂ 2 (intervalMeasure 1) :=
  unitIntervalCosineHilbertBasis.repr.symm (cosineCoeffLp2 a ha)

/-- The Hilbert-basis reconstruction preserves the coefficient `ℓ²` energy. -/
theorem unitIntervalCosineLpFromCoeffs_norm_sq
    (a : ℕ → ℂ) (ha : Summable fun n : ℕ => ‖a n‖ ^ 2) :
    ‖unitIntervalCosineLpFromCoeffs a ha‖ ^ 2 =
      spectralCoeffL2Energy a := by
  simp [unitIntervalCosineLpFromCoeffs, cosineCoeffLp2_norm_sq]







/-- Spectral heat multiplier difference on normalized cosine coefficients. -/
def spectralHeatDifferenceCoeff (t : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((Real.exp (-(t * unitIntervalCosineEigenvalue n)) - 1 : ℝ) : ℂ) * a n






/-! ### L² spectral fractional estimates as actual interval `Lp` vectors -/

/-- The heat-difference coefficient sequence is square-summable under finite
fractional coefficient energy. -/
theorem spectralHeatDifferenceCoeff_l2_summable
    {t sigma : ℝ} (a : ℕ → ℂ)
    (ht : 0 < t) (hsigma_pos : 0 < sigma) (hsigma_le : sigma ≤ 1)
    (henergy :
      Summable fun n : ℕ =>
        (unitIntervalCosineEigenvalue n ^ sigma) ^ 2 * ‖a n‖ ^ 2) :
    Summable fun n : ℕ => ‖spectralHeatDifferenceCoeff t a n‖ ^ 2 := by
  simpa [spectralHeatDifferenceCoeff] using
    spectralCoeff_heat_difference_sq_summable
      (a := a) ht hsigma_pos hsigma_le henergy

/-- Reconstructed interval `L²` vector for the spectral difference
`S(t) - I`. -/
def unitIntervalCosineHeatDifferenceLpFromCoeffs
    {t sigma : ℝ} (a : ℕ → ℂ)
    (ht : 0 < t) (hsigma_pos : 0 < sigma) (hsigma_le : sigma ≤ 1)
    (henergy :
      Summable fun n : ℕ =>
        (unitIntervalCosineEigenvalue n ^ sigma) ^ 2 * ‖a n‖ ^ 2) :
    Lp ℂ 2 (intervalMeasure 1) :=
  unitIntervalCosineLpFromCoeffs (spectralHeatDifferenceCoeff t a)
    (spectralHeatDifferenceCoeff_l2_summable
      a ht hsigma_pos hsigma_le henergy)

/-- The actual interval `L²` spectral difference satisfies the fractional
`S(t)-I` estimate, in squared norm form. -/
theorem unitIntervalCosineHeatDifferenceLpFromCoeffs_norm_sq_le
    {t sigma : ℝ} (a : ℕ → ℂ)
    (ht : 0 < t) (hsigma_pos : 0 < sigma) (hsigma_le : sigma ≤ 1)
    (henergy :
      Summable fun n : ℕ =>
        (unitIntervalCosineEigenvalue n ^ sigma) ^ 2 * ‖a n‖ ^ 2) :
    ‖unitIntervalCosineHeatDifferenceLpFromCoeffs
        a ht hsigma_pos hsigma_le henergy‖ ^ 2 ≤
      (t ^ sigma) ^ 2 * spectralCoeffFractionalEnergy sigma a := by
  rw [unitIntervalCosineHeatDifferenceLpFromCoeffs,
    unitIntervalCosineLpFromCoeffs_norm_sq]
  simpa [spectralCoeffL2Energy, spectralHeatDifferenceCoeff] using
    spectralCoeff_heat_difference_tsum_le
      (a := a) ht hsigma_pos hsigma_le henergy

/-- Non-squared interval `L²` form of the spectral fractional `S(t)-I`
estimate. -/
theorem unitIntervalCosineHeatDifferenceLpFromCoeffs_norm_le
    {t sigma : ℝ} (a : ℕ → ℂ)
    (ht : 0 < t) (hsigma_pos : 0 < sigma) (hsigma_le : sigma ≤ 1)
    (henergy :
      Summable fun n : ℕ =>
        (unitIntervalCosineEigenvalue n ^ sigma) ^ 2 * ‖a n‖ ^ 2) :
    ‖unitIntervalCosineHeatDifferenceLpFromCoeffs
        a ht hsigma_pos hsigma_le henergy‖ ≤
      t ^ sigma * spectralCoeffFractionalNorm sigma a := by
  have hsq :=
    unitIntervalCosineHeatDifferenceLpFromCoeffs_norm_sq_le
      (a := a) ht hsigma_pos hsigma_le henergy
  have henergy_nonneg := spectralCoeffFractionalEnergy_nonneg sigma a
  have hscale_nonneg : 0 ≤ t ^ sigma := Real.rpow_nonneg ht.le _
  have hright_nonneg :
      0 ≤ t ^ sigma * spectralCoeffFractionalNorm sigma a :=
    mul_nonneg hscale_nonneg (Real.sqrt_nonneg _)
  have hsq_rhs :
      (t ^ sigma) ^ 2 * spectralCoeffFractionalEnergy sigma a =
        (t ^ sigma * spectralCoeffFractionalNorm sigma a) ^ 2 := by
    rw [spectralCoeffFractionalNorm, mul_pow,
      Real.sq_sqrt henergy_nonneg]
  rw [hsq_rhs] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) hright_nonneg).mp hsq






end Chemotaxis.Paper2.IntervalDomainLemma21

end
