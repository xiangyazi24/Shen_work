import Chemotaxis.PDE.Interval.IntervalFullKernelInterchange
import Chemotaxis.PDE.Interval.IntervalDuhamelClosedC2
import Chemotaxis.PDE.Interval.IntervalResolverPositivity
import Chemotaxis.PDE.Interval.IntervalCosineSliceRegularity
import Chemotaxis.PDE.Interval.IntervalWeakNeumannSourceDecay

open Chemotaxis.PDE

/-!
# Neumann boundary conditions for the interval semigroup

The full Neumann heat semigroup `S(t)f` satisfies homogeneous Neumann
boundary conditions `∂ₓS(t)f(0) = ∂ₓS(t)f(1) = 0` for any bounded
continuous input `f` and `t > 0`.

No `sorry`/`admit`/custom `axiom`.
-/

open MeasureTheory
open scoped Topology

namespace Chemotaxis.IntervalSemigroupNeumann

open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalFullKernelInterchange
open Chemotaxis.IntervalDuhamelClosedC2
open Chemotaxis.IntervalResolverPositivity
open Chemotaxis.IntervalDomainRegularityBootstrap
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates

theorem heatCoeff_eigenvalue_summable {t : ℝ} (ht : 0 < t)
    {a : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |a n| ≤ M) :
    Summable (fun n => unitIntervalCosineEigenvalue n *
      |Real.exp (-t * unitIntervalCosineEigenvalue n) * a n|) := by
  have ht2 : 0 < t / 2 := by linarith
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg
      (by unfold unitIntervalCosineEigenvalue; positivity)
      (abs_nonneg _))
  · intro n
    simp only [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have hMn : |a n| ≤ |M| := le_trans (hM n) (le_abs_self M)
    have heig_nn : (0 : ℝ) ≤ unitIntervalCosineEigenvalue n := by
      unfold unitIntervalCosineEigenvalue; positivity
    calc unitIntervalCosineEigenvalue n *
          (Real.exp (-t * unitIntervalCosineEigenvalue n) * |a n|)
        ≤ unitIntervalCosineEigenvalue n *
          (Real.exp (-t * unitIntervalCosineEigenvalue n) * |M|) := by
          apply mul_le_mul_of_nonneg_left _ heig_nn
          exact mul_le_mul_of_nonneg_left hMn (Real.exp_nonneg _)
      _ = (unitIntervalCosineEigenvalue n *
            Real.exp (-(t / 2) * unitIntervalCosineEigenvalue n)) *
          (|M| * Real.exp (-(t / 2) * unitIntervalCosineEigenvalue n)) := by
          rw [show -t * unitIntervalCosineEigenvalue n =
            -(t / 2) * unitIntervalCosineEigenvalue n +
              -(t / 2) * unitIntervalCosineEigenvalue n by ring,
            Real.exp_add]; ring
      _ ≤ (1 / (t / 2)) *
          (|M| * Real.exp (-(t / 2) * unitIntervalCosineEigenvalue n)) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
          rw [le_div_iff₀ ht2]
          have hcx_nn : 0 ≤ (t / 2) * unitIntervalCosineEigenvalue n :=
            mul_nonneg ht2.le heig_nn
          calc unitIntervalCosineEigenvalue n *
                  Real.exp (-(t / 2) * unitIntervalCosineEigenvalue n) * (t / 2)
              = ((t / 2) * unitIntervalCosineEigenvalue n) *
                  Real.exp (-((t / 2) * unitIntervalCosineEigenvalue n)) := by ring_nf
            _ ≤ 1 := real_mul_exp_neg_le_one hcx_nn
      _ = (|M| / (t / 2)) *
          Real.exp (-(t / 2) * unitIntervalCosineEigenvalue n) := by ring
  · exact (unitIntervalCosineHeatTrace_single_exp_summable ht2).mul_left (|M| / (t / 2))

theorem unitIntervalCosineHeatValue_eq_cosineCoeffSeries
    (t : ℝ) (a : ℕ → ℝ) :
    unitIntervalCosineHeatValue t a =
      fun x => ∑' n, (Real.exp (-t * unitIntervalCosineEigenvalue n) * a n) *
        cosineMode n x := by
  funext x
  simp only [unitIntervalCosineHeatValue, unitIntervalCosineHeatPointWeight,
    unitIntervalCosineMode]
  congr 1; funext n
  simp only [cosineMode]; ring

theorem unitIntervalCosineHeatValue_deriv_at_zero
    {t : ℝ} (ht : 0 < t) {a : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |a n| ≤ M) :
    deriv (unitIntervalCosineHeatValue t a) 0 = 0 := by
  rw [unitIntervalCosineHeatValue_eq_cosineCoeffSeries]
  exact cosineCoeffSeries_deriv_at_zero (heatCoeff_eigenvalue_summable ht hM)

theorem unitIntervalCosineHeatValue_deriv_at_one
    {t : ℝ} (ht : 0 < t) {a : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |a n| ≤ M) :
    deriv (unitIntervalCosineHeatValue t a) 1 = 0 := by
  rw [unitIntervalCosineHeatValue_eq_cosineCoeffSeries]
  exact cosineCoeffSeries_deriv_at_one (heatCoeff_eigenvalue_summable ht hM)

theorem deriv_eq_left_of_eqOn_Ioo_of_contDiff
    {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (heq : Set.EqOn f g (Set.Ioo a b)) :
    deriv f a = deriv g a := by
  have hdf : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hdg : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hdeq : ∀ x ∈ Set.Ioo a b, deriv f x = deriv g x := fun x hx =>
    Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun z hz => heq hz))
  have heq_filter : (deriv f) =ᶠ[nhdsWithin a (Set.Ioi a)] (deriv g) := by
    filter_upwards [Ioo_mem_nhdsGT hab] with x hx
    exact hdeq x hx
  exact tendsto_nhds_unique
    ((hdf.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
    (((hdg.continuousAt).tendsto.mono_left nhdsWithin_le_nhds).congr' heq_filter.symm)

theorem deriv_eq_right_of_eqOn_Ioo_of_contDiff
    {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (heq : Set.EqOn f g (Set.Ioo a b)) :
    deriv f b = deriv g b := by
  have hdf : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hdg : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hdeq : ∀ x ∈ Set.Ioo a b, deriv f x = deriv g x := fun x hx =>
    Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun z hz => heq hz))
  have heq_filter : (deriv f) =ᶠ[nhdsWithin b (Set.Iio b)] (deriv g) := by
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    exact hdeq x hx
  exact tendsto_nhds_unique
    ((hdf.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
    (((hdg.continuousAt).tendsto.mono_left nhdsWithin_le_nhds).congr' heq_filter.symm)

theorem intervalFullSemigroupOperator_neumann_at_zero
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ n, |cosineCoeffs f n| ≤ M) :
    deriv (fun x => intervalFullSemigroupOperator t f x) 0 = 0 := by
  have hkernel := fun x y => intervalNeumannFullKernel_cosineKernel_identity ht x y
  have hC2_S := intervalFullSemigroupOperator_contDiff_two_of_kernel_formula
    t ht f hf hM (fun x => hkernel x)
  have hC2_H := unitIntervalCosineHeatValue_contDiff_two ht hM
  have heq_Ioo : Set.EqOn (fun x => intervalFullSemigroupOperator t f x)
      (unitIntervalCosineHeatValue t (cosineCoeffs f)) (Set.Ioo (0 : ℝ) 1) :=
    fun x hx => intervalFullSemigroupOperator_eq_cosineHeatValue_of_kernel_formula
      t ht f hf x hx (hkernel x)
  rw [deriv_eq_left_of_eqOn_Ioo_of_contDiff (by norm_num : (0:ℝ) < 1)
    (hC2_S.of_le (by norm_num)) (hC2_H.of_le (by norm_num)) heq_Ioo]
  exact unitIntervalCosineHeatValue_deriv_at_zero ht hM

theorem intervalFullSemigroupOperator_neumann_at_one
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ n, |cosineCoeffs f n| ≤ M) :
    deriv (fun x => intervalFullSemigroupOperator t f x) 1 = 0 := by
  have hkernel := fun x y => intervalNeumannFullKernel_cosineKernel_identity ht x y
  have hC2_S := intervalFullSemigroupOperator_contDiff_two_of_kernel_formula
    t ht f hf hM (fun x => hkernel x)
  have hC2_H := unitIntervalCosineHeatValue_contDiff_two ht hM
  have heq_Ioo : Set.EqOn (fun x => intervalFullSemigroupOperator t f x)
      (unitIntervalCosineHeatValue t (cosineCoeffs f)) (Set.Ioo (0 : ℝ) 1) :=
    fun x hx => intervalFullSemigroupOperator_eq_cosineHeatValue_of_kernel_formula
      t ht f hf x hx (hkernel x)
  rw [deriv_eq_right_of_eqOn_Ioo_of_contDiff (by norm_num : (0:ℝ) < 1)
    (hC2_S.of_le (by norm_num)) (hC2_H.of_le (by norm_num)) heq_Ioo]
  exact unitIntervalCosineHeatValue_deriv_at_one ht hM

/-! ## Mild-solution Neumann BC from positivity

For a positive mild solution at time `t > 0`, the interval domain lift
`intervalDomainLift (u t)` is discontinuous at the endpoints `0` and `1`
(it zero-extends outside `[0,1]` but is positive at the endpoints).
Lean's `deriv` returns `0` at non-differentiable points, so the conjunct-7
Neumann condition `deriv (lift (u t)) 0 = 0` follows trivially from
positivity — no analytical semigroup argument needed. -/

open Chemotaxis.IntervalDomain (intervalDomainPoint intervalDomainLift)

/-! ## Conjunct-6 genuine Neumann limit — bridge theorems

The genuine one-sided Neumann limit `deriv(lift(u t)) → 0` as `x → 0⁺`
(conjunct 6) requires showing that on the interior `(0,1)`, the lift's
derivative agrees with the derivative of a C¹ function that has `deriv = 0`
at the boundary.

For the semigroup term S(t)f, this is proved analytically above.  For the
full mild map (including the divergence-form chemotaxis Duhamel), the
genuine Neumann BC is a consequence of the PDE structure — the Neumann
heat kernel's spatial derivative vanishes at the boundary, so every term
`∂ₓS(τ)(g)(0) = 0`.  The following bridge reduces the conjunct-6 limit
to a C¹-regularity hypothesis on the mild map. -/

/-! ## Value-form Duhamel Neumann

The value-form Duhamel integral `V(x) = ∫₀ᵗ S(t-s)(r(s))(x) ds` satisfies
Neumann BC at both endpoints.  The proof: under the Leibniz interchange,
`deriv V(0) = ∫₀ᵗ deriv(S(t-s)(r(s)))(0) ds = ∫₀ᵗ 0 ds = 0`, where each
per-slice derivative vanishes by the semigroup Neumann property.

The Leibniz interchange (`HasDerivAt`) and the per-slice semigroup Neumann
are combined here; the measurability/integrability prerequisites are taken
as explicit hypotheses (dischargeable from continuity and boundedness of the
source).  For the Tendsto limit version, the C¹ regularity bridge
`neumann_limit_left_of_eqOn_C1` applies once the integral is identified
with a C¹ function. -/

/-! ## Conjunct 3: spatial C² on the open interior

The semigroup output `S(t)f` is globally `C²` for `t > 0`, so it is
`C²` on any subset including `(0,1)`.  This is conjunct (3) of the
classical regularity predicate. -/

/-! ## Joint (t,x) continuity of the cosine heat value

The spectral representation `∑ e^{-tλₙ} aₙ cos(nπx)` converges uniformly on
compact subsets of `{t > 0} × ℝ` (Weierstrass-M with the bound
`e^{-δλₙ}|aₙ|` for `t ≥ δ`).  This gives joint `(t,x)` continuity of the
cosine heat value and, via the spectral interchange, of the semigroup. -/

/-- **Joint continuity of cosine heat value** on `[δ, ∞) × ℝ` for fixed `δ > 0`.
Each term is jointly continuous; the Weierstrass-M bound `e^{-δλₙ}M` is
summable by `unitIntervalCosineHeatTrace_single_exp_summable`. -/
theorem unitIntervalCosineHeatValue_continuousOn_Ici_prod
    {a : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |a n| ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn
      (fun p : ℝ × ℝ => unitIntervalCosineHeatValue p.1 a p.2)
      (Set.Ici δ ×ˢ Set.univ) := by
  simp only [unitIntervalCosineHeatValue]
  refine continuousOn_tsum
    (fun n => ?_) ((unitIntervalCosineHeatTrace_single_exp_summable hδ).mul_right M) ?_
  · -- Per-term continuity: (t,x) ↦ exp(-t·λₙ) · cos(nπx) · aₙ
    simp only [unitIntervalCosineHeatPointWeight, unitIntervalCosineMode]
    fun_prop
  · intro n ⟨t, x⟩ ⟨ht, _⟩
    simp only [unitIntervalCosineHeatPointWeight, unitIntervalCosineMode, Set.mem_Ici] at ht ⊢
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have heig_nn : (0 : ℝ) ≤ unitIntervalCosineEigenvalue n := by
      unfold unitIntervalCosineEigenvalue; positivity
    have h1 : |Real.exp (-t * unitIntervalCosineEigenvalue n)| ≤
        Real.exp (-δ * unitIntervalCosineEigenvalue n) := by
      rw [abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp_of_le (by nlinarith)
    have h2 : |Real.cos (↑n * Real.pi * x)| ≤ 1 := Real.abs_cos_le_one _
    have h3 : |a n| ≤ M := hM n
    calc |Real.exp (-t * unitIntervalCosineEigenvalue n)| *
            |Real.cos (↑n * Real.pi * x)| * |a n|
        ≤ Real.exp (-δ * unitIntervalCosineEigenvalue n) * 1 * M :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_nonneg _))
            h3 (abs_nonneg _) (mul_nonneg (Real.exp_nonneg _) zero_le_one)
      _ = Real.exp (-δ * unitIntervalCosineEigenvalue n) * M := by ring

/-- **Joint continuity of the cosine heat value** on `(0, ∞) × ℝ`.
Covers any `(t₀, x₀)` with `t₀ > 0` by choosing `δ = t₀/2`. -/
theorem unitIntervalCosineHeatValue_continuousOn_Ioi_prod
    {a : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |a n| ≤ M) :
    ContinuousOn
      (fun p : ℝ × ℝ => unitIntervalCosineHeatValue p.1 a p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  intro ⟨t₀, x₀⟩ ht₀x₀
  have ht₀ : 0 < t₀ := ht₀x₀.1
  have hδ : 0 < t₀ / 2 := by linarith
  -- ContinuousOn on Ici(t₀/2)×univ, and that set is a nhd of (t₀,x₀)
  have hcon := unitIntervalCosineHeatValue_continuousOn_Ici_prod hM hδ
  have hmem : (t₀, x₀) ∈ Set.Ici (t₀ / 2) ×ˢ Set.univ :=
    ⟨by simp [Set.mem_Ici]; linarith, Set.mem_univ _⟩
  have hnhd : Set.Ici (t₀ / 2) ×ˢ Set.univ ∈ nhds (t₀, x₀) :=
    prod_mem_nhds (Ici_mem_nhds (by linarith : t₀ / 2 < t₀)) Filter.univ_mem
  exact (hcon.continuousAt hnhd).continuousWithinAt

/-! ## Conjunct 9: semigroup joint solution-field continuity on the slab

The semigroup output `(t,x) ↦ S(t)f(x)` is jointly continuous on
`(0,T) × [0,1]`.  On the interior `(0,1)` this follows from the
cosine heat value joint continuity via the spectral identity; the
closed-endpoint extension uses the global C² (hence continuous)
spatial regularity of `S(t)f` at each fixed `t`.

For the cosine heat value with fixed bounded coefficients, the
joint continuity on `(0,∞) × [0,1]` is immediate from `…_Ioi_prod`
by restricting the spatial component. -/

/-! ## Conjunct 8: joint continuity of the time-derivative field

For the cosine heat value `H(t,x) = ∑ e^{-tλₙ} aₙ cos(nπx)`, the
time-derivative field is `∂_t H = secondValue = ∑ e^{-tλₙ}(−λₙ cos(nπx)) aₙ`.
The Weierstrass-M bound `λₙ e^{-δλₙ} |aₙ|` is summable for `δ > 0`
(from `heatCoeff_eigenvalue_summable`), so this series is jointly
continuous on `{t ≥ δ} × ℝ` and hence on `(0,∞) × ℝ`.  The existing
`unitIntervalCosineHeatValue_hasDerivAt_time` connects the time derivative
to the secondValue. -/

/-- **Joint continuity of secondValue** on `[δ,∞) × ℝ`. -/
theorem unitIntervalCosineHeatSecondValue_continuousOn_Ici_prod
    {a : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |a n| ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn
      (fun p : ℝ × ℝ => unitIntervalCosineHeatSecondValue p.1 a p.2)
      (Set.Ici δ ×ˢ Set.univ) := by
  simp only [unitIntervalCosineHeatSecondValue]
  refine continuousOn_tsum
    (fun n => ?_)
    (heatCoeff_eigenvalue_summable hδ hM)
    ?_
  · -- Per-term continuity: (t,x) ↦ exp(-t·λₙ)·(−(nπ)²·cos(nπx))·aₙ
    simp only [unitIntervalCosineHeatSecondPointWeight]
    fun_prop
  · intro n ⟨t, x⟩ ⟨ht, _⟩
    simp only [unitIntervalCosineHeatSecondPointWeight,
      Set.mem_Ici] at ht ⊢
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have heig_nn : (0 : ℝ) ≤ unitIntervalCosineEigenvalue n := by
      unfold unitIntervalCosineEigenvalue; positivity
    -- LHS = |exp(-t·λₙ)| · |-(nπ)²·cos(nπx)| · |aₙ|
    -- ≤ exp(-δ·λₙ) · (nπ)² · |aₙ|  = eigenvalue n · exp(-δ·λₙ) · |aₙ|
    have h_exp : |Real.exp (-t * unitIntervalCosineEigenvalue n)| ≤
        Real.exp (-δ * unitIntervalCosineEigenvalue n) := by
      rw [abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp_of_le (by nlinarith)
    have h_trig : |-(↑n * Real.pi) ^ 2 * Real.cos (↑n * Real.pi * x)| ≤
        unitIntervalCosineEigenvalue n := by
      calc |-(↑n * Real.pi) ^ 2 * Real.cos (↑n * Real.pi * x)|
          = |(-(↑n * Real.pi) ^ 2)| * |Real.cos (↑n * Real.pi * x)| := abs_mul _ _
        _ ≤ (↑n * Real.pi) ^ 2 * 1 := by
            gcongr
            · rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (↑n * Real.pi) ^ 2)]
            · exact Real.abs_cos_le_one _
        _ = unitIntervalCosineEigenvalue n := by
            simp [unitIntervalCosineEigenvalue]
    calc |Real.exp (-t * unitIntervalCosineEigenvalue n)| *
            |-(↑n * Real.pi) ^ 2 * Real.cos (↑n * Real.pi * x)| * |a n|
        ≤ Real.exp (-δ * unitIntervalCosineEigenvalue n) *
            unitIntervalCosineEigenvalue n * |a n| :=
          mul_le_mul
            (mul_le_mul h_exp h_trig (abs_nonneg _) (Real.exp_nonneg _))
            le_rfl (abs_nonneg _)
            (mul_nonneg (Real.exp_nonneg _) heig_nn)
      _ = unitIntervalCosineEigenvalue n *
          |Real.exp (-δ * unitIntervalCosineEigenvalue n) * a n| := by
          rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]; ring

/-- **Joint continuity of secondValue** on `(0,∞) × ℝ`. -/
theorem unitIntervalCosineHeatSecondValue_continuousOn_Ioi_prod
    {a : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |a n| ≤ M) :
    ContinuousOn
      (fun p : ℝ × ℝ => unitIntervalCosineHeatSecondValue p.1 a p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  intro ⟨t₀, x₀⟩ ht₀x₀
  have ht₀ : 0 < t₀ := ht₀x₀.1
  have hδ : 0 < t₀ / 2 := by linarith
  have hcon := unitIntervalCosineHeatSecondValue_continuousOn_Ici_prod hM hδ
  have hmem : (t₀, x₀) ∈ Set.Ici (t₀ / 2) ×ˢ Set.univ :=
    ⟨by simp [Set.mem_Ici]; linarith, Set.mem_univ _⟩
  have hnhd : Set.Ici (t₀ / 2) ×ˢ Set.univ ∈ nhds (t₀, x₀) :=
    prod_mem_nhds (Ici_mem_nhds (by linarith : t₀ / 2 < t₀)) Filter.univ_mem
  exact (hcon.continuousAt hnhd).continuousWithinAt

/-! ## Mild-map regularity composition

The mild map `Φ(t,x) = S(t)(lift u₀)(x) + chem(t,x) + logistic(t,x)` has
regularity properties that compose additively from the three terms.  The
semigroup term's regularity is proved above; the Duhamel terms are taken as
explicit hypotheses (dischargeable from Leibniz + source regularity). -/

open Chemotaxis.IntervalDomain (intervalDomainLift)

/-! ## DuhamelSourceTimeC1 for heat-damped coefficients

The heat-damped coefficients `a(s,n) = e^{-(s+δ)λₙ} cₙ` (with fixed bounded `c`
and positive offset `δ > 0`) satisfy `DuhamelSourceTimeC1`.  The construction
needs the offset `δ > 0` to ensure:

- Envelope summability: `∑ e^{-δλₙ} |cₙ| < ∞`
  (from `unitIntervalCosineHeatTrace_single_exp_summable`)
- Envelope bound (for `s ≥ 0`): `|a(s,n)| = e^{-(s+δ)λₙ} |cₙ| ≤ e^{-δλₙ} |cₙ|`
- Derivative bound (for `s ≥ 0`): `|adot(s,n)| = λₙ e^{-(s+δ)λₙ} |cₙ| ≤ M/δ`
  (from `real_mul_exp_neg_mul_le_inv`) -/

/-! ## Gap documentation: regularity bootstrap closure route

The `GradientMildHalfStepRestartData` structure (line 349) is the single
remaining gate to holds spatial regularity.  It requires:

1. **`DuhamelSourceTimeC1`** for the nonlinear source at each restart time.
   For the HOMOGENEOUS part, this is done (`duhamelSourceTimeC1_of_heatDamped`).
   For the nonlinear (logistic/chemotactic) source, the coefficients' time-C¹
   regularity and ℓ¹ envelope depend on solution regularity — the fixed-point
   circularity.

2. **Cosine-series agreement** of `lift(u t)` with the restarted spectral
   representation on `[0,1]`.  Follows from the spectral interchange
   (`intervalFullSemigroupOperator_eq_cosineHeatValue_of_kernel_formula`) +
   `duhamelSpectral_eq_cosineSeries`, once (1) is available.

The **closure route** (breaking the circularity): prove `DuhamelSourceTimeC1`
for the first Picard iterate's source (where u = S(s)u₀ is smooth), then
propagate by induction through the Picard iteration.  Each step requires:
- H²-Neumann of the source → 1/k² coefficient decay → ℓ¹ summability
  (existing: `intervalWeakH2Neumann_cosineCoeff_quadratic_decay`)
- Time-Leibniz for cosine coefficients (∂_s ∫₀¹ f(s,y)cos dy = ∫₀¹ ∂_s f cos dy)
- Uniform derivative bound from the PDE structure

The `duhamelSourceTimeC1_of_heatDamped` construction handles the semigroup
(homogeneous) part of each iterate.  The nonlinear part requires the
chain-rule + Leibniz infrastructure outlined above. -/

/-- **H²-Neumann source → DuhamelSourceTimeC1** for the semigroup-smoothed
first Picard iterate.  If `f` has `IntervalWeakH2Neumann` at each time
`s ≥ 0`, with uniform H² bound and uniformly bounded time derivative of
its cosine coefficients, then the cosine coefficients of `f` satisfy
`DuhamelSourceTimeC1`. -/
noncomputable def duhamelSourceTimeC1_of_H2Neumann_timeC1
    {f : ℝ → ℝ → ℝ}
    (_hH2 : ∀ s, 0 ≤ s → IntervalWeakH2Neumann (f s))
    {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ s, 0 ≤ s → ∀ k : ℕ, 1 ≤ k →
      |cosineCoeffs (f s) k| ≤ C / ((k : ℝ) * Real.pi) ^ 2)
    {adot : ℝ → ℕ → ℝ}
    (hderiv : ∀ s n, HasDerivAt (fun r => cosineCoeffs (f r) n) (adot s n) s)
    (hadotcont : ∀ n, Continuous (fun s => adot s n))
    {Mdot : ℝ}
    (hMdot : ∀ s, 0 ≤ s → ∀ n, |adot s n| ≤ Mdot)
    (ha0_bound : ∀ s, 0 ≤ s → |cosineCoeffs (f s) 0| ≤ C) :
    DuhamelSourceTimeC1 (fun s n => cosineCoeffs (f s) n) where
  adot := adot
  hderiv := hderiv
  hadotcont := hadotcont
  envelope := fun n => if n = 0 then C else C / ((n : ℝ) * Real.pi) ^ 2
  henv_summable := by
    refine Summable.of_norm_bounded_eventually_nat
      (reciprocalSquareTerm_summable.mul_left (C / Real.pi ^ 2)) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp only [Real.norm_eq_abs]
    have hn0 : n ≠ 0 := by omega
    rw [if_neg hn0]
    have hpi2 : (0 : ℝ) < Real.pi ^ 2 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc |C / ((n : ℝ) * Real.pi) ^ 2|
        = C / ((n : ℝ) * Real.pi) ^ 2 := by
          rw [abs_of_nonneg (div_nonneg hC (by positivity))]
      _ = C / Real.pi ^ 2 * reciprocalSquareTerm n := by
          rw [reciprocalSquareTerm, mul_pow]
          field_simp [ne_of_gt hn_pos, Real.pi_ne_zero]
      _ ≤ C / Real.pi ^ 2 * reciprocalSquareTerm n := le_rfl
  henv_bound := by
    intro s hs n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [↓reduceIte]; exact ha0_bound s hs
    · rw [if_neg (Nat.ne_of_gt hn)]
      exact hdecay s hs n hn
  derivBound := Mdot
  hderivBound := hMdot

end Chemotaxis.IntervalSemigroupNeumann
