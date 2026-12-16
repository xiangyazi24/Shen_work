/-
  Chemotaxis/Paper3/LyapunovFunction.lean

  Lyapunov and entropy estimates for Paper3.
-/
import Chemotaxis.Paper3.PersistenceAndStabilityCriteria
import Chemotaxis.PDE.Interval.IntervalDomain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Chemotaxis.Paper2

open Filter Topology
open Set
open Chemotaxis.IntervalDomain
open scoped Interval

namespace Chemotaxis.Paper3

noncomputable section

/-- The scalar integrand in Paper3's entropy density
`h_m(s) = ∫_{u*}^{s} (1 - (u*/tau)^(2m-1)) d tau`. -/
def chemotaxisEntropyIntegrand (m uStar tau : ℝ) : ℝ :=
  1 - (uStar / tau) ^ (2 * m - 1)

/-- Paper3's entropy density for the nonminimal Lyapunov functional:
`h_m(s) = ∫_{u*}^{s} (1 - (u*/tau)^(2m-1)) d tau`.

The paper uses this on positive solution values.  The definition is total
because Lean functions are total, but the mathematically intended region is
`0 < uStar` and `0 < s`. -/
def chemotaxisEntropyDensity (m uStar s : ℝ) : ℝ :=
  ∫ tau in uStar..s, chemotaxisEntropyIntegrand m uStar tau



/-- The entropy-density derivative is nonnegative to the right of `u*`. -/
theorem chemotaxisEntropyIntegrand_nonneg_of_ge
    {m uStar s : ℝ} (hm : (1 / 2 : ℝ) ≤ m)
    (huStar : 0 < uStar) (hs : 0 < s) (huStar_le : uStar ≤ s) :
    0 ≤ chemotaxisEntropyIntegrand m uStar s := by
  have hq : 0 ≤ 2 * m - 1 := by linarith
  have hratio : uStar / s ≤ 1 := by
    rw [div_le_iff₀ hs]
    simpa using huStar_le
  have hratio_nonneg : 0 ≤ uStar / s := div_nonneg huStar.le hs.le
  have hpow : (uStar / s) ^ (2 * m - 1) ≤ (1 : ℝ) := by
    simpa using Real.rpow_le_rpow hratio_nonneg hratio hq
  unfold chemotaxisEntropyIntegrand
  exact sub_nonneg.mpr hpow

/-- The entropy-density derivative is nonpositive to the left of `u*`. -/
theorem chemotaxisEntropyIntegrand_nonpos_of_le
    {m uStar s : ℝ} (hm : (1 / 2 : ℝ) ≤ m)
    (_huStar : 0 < uStar) (hs : 0 < s) (hs_le : s ≤ uStar) :
    chemotaxisEntropyIntegrand m uStar s ≤ 0 := by
  have hq : 0 ≤ 2 * m - 1 := by linarith
  have hratio : 1 ≤ uStar / s := by
    rw [le_div_iff₀ hs]
    simpa using hs_le
  have hpow : (1 : ℝ) ≤ (uStar / s) ^ (2 * m - 1) := by
    simpa using Real.rpow_le_rpow zero_le_one hratio hq
  unfold chemotaxisEntropyIntegrand
  exact sub_nonpos.mpr hpow


/-- The scalar entropy density is nonnegative on the positive axis when
`2m-1 ≥ 0`.  This is the one-dimensional Lyapunov positivity statement. -/
theorem chemotaxisEntropyDensity_nonneg
    {m uStar s : ℝ} (hm : (1 / 2 : ℝ) ≤ m)
    (huStar : 0 < uStar) (hs : 0 < s) :
    0 ≤ chemotaxisEntropyDensity m uStar s := by
  by_cases hright : uStar ≤ s
  · unfold chemotaxisEntropyDensity
    exact intervalIntegral.integral_nonneg hright
      (fun tau ht =>
        chemotaxisEntropyIntegrand_nonneg_of_ge hm huStar
          (lt_of_lt_of_le huStar ht.1) ht.1)
  · have hleft : s ≤ uStar := le_of_not_ge hright
    unfold chemotaxisEntropyDensity
    rw [intervalIntegral.integral_symm]
    rw [neg_nonneg]
    rw [← neg_nonneg]
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hleft
      (fun tau ht =>
        neg_nonneg.mpr
          (chemotaxisEntropyIntegrand_nonpos_of_le hm huStar
            (lt_of_lt_of_le hs ht.1) ht.2))

/-- Away from `tau = 0`, the Paper3 entropy integrand is continuous. -/
theorem chemotaxisEntropyIntegrand_continuousAt_of_ne
    {m uStar tau : ℝ} (huStar : uStar ≠ 0) (htau : tau ≠ 0) :
    ContinuousAt (chemotaxisEntropyIntegrand m uStar) tau := by
  unfold chemotaxisEntropyIntegrand
  exact continuousAt_const.sub
    ((continuousAt_const.div continuousAt_id htau).rpow_const
      (Or.inl (div_ne_zero huStar htau)))

/-- The Paper3 entropy integrand is locally strongly measurable away from
`tau = 0`. -/
theorem chemotaxisEntropyIntegrand_stronglyMeasurableAtFilter_of_ne
    {m uStar tau : ℝ} (huStar : uStar ≠ 0) (htau : tau ≠ 0) :
    StronglyMeasurableAtFilter
      (chemotaxisEntropyIntegrand m uStar) (𝓝 tau) MeasureTheory.volume := by
  have hcont :
      ContinuousOn (chemotaxisEntropyIntegrand m uStar) ({0}ᶜ : Set ℝ) := by
    intro x hx
    exact (chemotaxisEntropyIntegrand_continuousAt_of_ne
      (m := m) (uStar := uStar) huStar (by simpa using hx)).continuousWithinAt
  exact hcont.stronglyMeasurableAtFilter isOpen_compl_singleton tau (by simpa using htau)

/-- On a positive interval, the Paper3 entropy integrand is interval
integrable. -/
theorem chemotaxisEntropyIntegrand_intervalIntegrable_of_pos
    {m uStar s : ℝ} (huStar : 0 < uStar) (hs : 0 < s) :
    IntervalIntegrable
      (chemotaxisEntropyIntegrand m uStar) MeasureTheory.volume uStar s := by
  refine ContinuousOn.intervalIntegrable ?_
  intro x hx
  have hxne : x ≠ 0 := by
    rw [Set.mem_uIcc] at hx
    rcases hx with hx | hx
    · exact ne_of_gt (lt_of_lt_of_le huStar hx.1)
    · exact ne_of_gt (lt_of_lt_of_le hs hx.1)
  exact (chemotaxisEntropyIntegrand_continuousAt_of_ne
    (m := m) (uStar := uStar) huStar.ne' hxne).continuousWithinAt

/-- Fundamental theorem of calculus for the Paper3 entropy density.  This is
the one-dimensional derivative of `h_m`; it does not use any PDE input. -/
theorem chemotaxisEntropyDensity_hasDerivAt
    {m uStar s : ℝ} (huStar : 0 < uStar) (hs : 0 < s) :
    HasDerivAt
      (fun r => chemotaxisEntropyDensity m uStar r)
      (chemotaxisEntropyIntegrand m uStar s) s := by
  simpa [chemotaxisEntropyDensity] using
    intervalIntegral.integral_hasDerivAt_right
      (chemotaxisEntropyIntegrand_intervalIntegrable_of_pos
        (m := m) huStar hs)
      (chemotaxisEntropyIntegrand_stronglyMeasurableAtFilter_of_ne
        (m := m) huStar.ne' hs.ne')
      (chemotaxisEntropyIntegrand_continuousAt_of_ne
        (m := m) huStar.ne' hs.ne')



/-- Chain rule for the scalar entropy density along a positive scalar path.
This discharges the pointwise scalar chain-rule part of the entropy estimate;
the spatial integral/time-interchange step remains a separate analytic input. -/
theorem chemotaxisEntropyDensity_comp_hasDerivAt
    {m uStar : ℝ} {y : ℝ → ℝ} {ySlope t : ℝ}
    (huStar : 0 < uStar) (hy_pos : 0 < y t)
    (hy : HasDerivAt y ySlope t) :
    HasDerivAt
      (fun tau => chemotaxisEntropyDensity m uStar (y tau))
      (chemotaxisEntropyIntegrand m uStar (y t) * ySlope) t :=
  (chemotaxisEntropyDensity_hasDerivAt
    (m := m) (uStar := uStar) (s := y t) huStar hy_pos).comp t hy

/-- The Paper3 entropy functional `F(t)=∫ h_m(u(t,x)) dx`, expressed through
the bounded-domain integral interface already used in Paper2/Paper3. -/
def chemotaxisEntropyFunctional
    (D : BoundedDomainData) (m uStar : ℝ)
    (u : ℝ → D.Point → ℝ) (t : ℝ) : ℝ :=
  D.integral fun x => chemotaxisEntropyDensity m uStar (u t x)


/-- The theta/entropy-production moment appearing in Paper3's stabilization
arguments.  With `theta = p.alpha`, this is the paper's
`∫ (u-u*) (u^alpha-(u*)^alpha)`. -/
def chemotaxisThetaDissipation
    (D : BoundedDomainData) (uStar theta : ℝ)
    (uSlice : D.Point → ℝ) : ℝ :=
  D.integral fun x => (uSlice x - uStar) * (uSlice x ^ theta - uStar ^ theta)

/-- Pointwise algebra behind the theta-dissipation nonnegativity:
`s ↦ s^theta` is monotone on `[0,∞)` when `theta ≥ 0`. -/
theorem thetaDissipationIntegrand_nonneg
    {uStar theta s : ℝ}
    (huStar : 0 ≤ uStar) (htheta : 0 ≤ theta) (hs : 0 ≤ s) :
    0 ≤ (s - uStar) * (s ^ theta - uStar ^ theta) := by
  by_cases hle : s ≤ uStar
  · have hpow : s ^ theta ≤ uStar ^ theta :=
      Real.rpow_le_rpow hs hle htheta
    exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr hle) (sub_nonpos.mpr hpow)
  · have hlt : uStar < s := lt_of_not_ge hle
    have hpow : uStar ^ theta ≤ s ^ theta :=
      Real.rpow_le_rpow huStar hlt.le htheta
    exact mul_nonneg
      (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr hpow)



/-- Signal energy for the `w = v-v*` Lyapunov functional from the minimal-model
argument:
`∫ (mu w^2 + |∇w|^2)`.

The abstract domain API only exposes a gradient norm, not a vector gradient or
integration-by-parts theorem, so the actual PDE identity is kept as an explicit
hypothesis in the theorems below. -/
def chemotaxisSignalEnergy
    (D : BoundedDomainData) (mu vStar : ℝ)
    (v : ℝ → D.Point → ℝ) (t : ℝ) : ℝ :=
  D.integral fun x =>
    mu * (v t x - vStar) ^ 2 +
      (D.gradNorm (fun y => v t y - vStar) x) ^ 2


/-- Pointwise nonnegativity of the signal-energy integrand. -/
theorem signalEnergyIntegrand_nonneg
    {mu w grad : ℝ} (hmu : 0 ≤ mu) :
    0 ≤ mu * w ^ 2 + grad ^ 2 := by
  nlinarith [mul_nonneg hmu (sq_nonneg w), sq_nonneg grad]

/-- The signal energy is nonnegative once the domain integral preserves
nonnegative functions.

Point 17 status: conditional theorem, state ③, for the same abstract-domain
reason as `chemotaxisThetaDissipation_nonneg_of_integral_nonneg`. -/
theorem chemotaxisSignalEnergy_nonneg_of_integral_nonneg
    {D : BoundedDomainData} {mu vStar : ℝ}
    {v : ℝ → D.Point → ℝ} {t : ℝ}
    (hintegral_nonneg :
      ∀ f : D.Point → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ D.integral f)
    (hmu : 0 ≤ mu) :
    0 ≤ chemotaxisSignalEnergy D mu vStar v t := by
  exact hintegral_nonneg _ (fun x =>
    signalEnergyIntegrand_nonneg (mu := mu)
      (w := v t x - vStar)
      (grad := D.gradNorm (fun y => v t y - vStar) x) hmu)


/-- The concrete unit interval integral preserves nonnegative functions. -/
theorem intervalDomain_integral_nonneg
    (f : intervalDomain.Point → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    0 ≤ intervalDomain.integral f := by
  change 0 ≤ intervalDomainIntegral f
  unfold intervalDomainIntegral
  refine intervalIntegral_nonneg (L := 1) (by norm_num) ?_
  intro x hx
  unfold intervalDomainLift
  simpa [hx] using hf ⟨x, hx⟩

/-- The concrete unit-interval integral only needs nonnegativity on the
interior; endpoint values are ignored by Lebesgue integration. -/
theorem intervalDomain_integral_nonneg_of_inside_nonneg
    (f : intervalDomain.Point → ℝ)
    (hf : ∀ x : intervalDomain.Point, x ∈ intervalDomain.inside → 0 ≤ f x) :
    0 ≤ intervalDomain.integral f := by
  change 0 ≤ intervalDomainIntegral f
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_nonneg_of_ae_restrict
    (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume) (by norm_num) ?_
  rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1)]
  exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr <|
    Eventually.of_forall fun x hx => by
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
      unfold intervalDomainLift
      simpa [hxIcc] using hf ⟨x, hxIcc⟩ hx




/-- Concrete interval-domain entropy-functional nonnegativity from positivity
only on the interior.  Endpoint values are irrelevant to the interval integral. -/
theorem intervalDomain_chemotaxisEntropyFunctional_nonneg_of_inside_pos
    {m uStar : ℝ} {u : ℝ → intervalDomain.Point → ℝ} {t : ℝ}
    (hm : (1 / 2 : ℝ) ≤ m) (huStar : 0 < uStar)
    (hu_pos : ∀ x, x ∈ intervalDomain.inside → 0 < u t x) :
    0 ≤ chemotaxisEntropyFunctional intervalDomain m uStar u t := by
  exact intervalDomain_integral_nonneg_of_inside_nonneg _
    (fun x hx => chemotaxisEntropyDensity_nonneg hm huStar (hu_pos x hx))

/-- Concrete interval-domain entropy-functional nonnegativity discharged from a
positive global bounded solution.  No endpoint positivity hypothesis is needed
because the interval integral ignores endpoints. -/
theorem
    intervalDomain_chemotaxisEntropyFunctional_nonneg_of_positiveGlobalBoundedSolution
    {p : CM2Params} {m uStar t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hm : (1 / 2 : ℝ) ≤ m) (huStar : 0 < uStar)
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v)
    (ht : 0 < t) :
    0 ≤ chemotaxisEntropyFunctional intervalDomain m uStar u t :=
  intervalDomain_chemotaxisEntropyFunctional_nonneg_of_inside_pos
    hm huStar (fun x hx => huv.pos (t := t) (x := x) ht hx)




/-- Concrete interval-domain signal-energy nonnegativity. -/
theorem intervalDomain_chemotaxisSignalEnergy_nonneg
    {mu vStar : ℝ} {v : ℝ → intervalDomain.Point → ℝ} {t : ℝ}
    (hmu : 0 ≤ mu) :
    0 ≤ chemotaxisSignalEnergy intervalDomain mu vStar v t :=
  chemotaxisSignalEnergy_nonneg_of_integral_nonneg
    intervalDomain_integral_nonneg hmu


/-- If a differentiable energy has nonpositive time derivative on `(0,∞)`,
then it is antitone there. -/
theorem energy_antitoneOn_Ioi_of_hasDerivAt_nonpos
    {E E' : ℝ → ℝ}
    (hderiv : ∀ t, 0 < t → HasDerivAt E (E' t) t)
    (hnonpos : ∀ t, 0 < t → E' t ≤ 0) :
    AntitoneOn E (Ioi (0 : ℝ)) := by
  have hdiff : DifferentiableOn ℝ E (Ioi (0 : ℝ)) := by
    intro t ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn E (Ioi (0 : ℝ)) := hdiff.continuousOn
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont ?_ ?_
  · simpa using hdiff
  · intro t ht
    have ht' : 0 < t := by simpa using ht
    rw [(hderiv t ht').deriv]
    exact hnonpos t ht'

/-- If `E'(t) ≤ -rate E(t)` on `(0,∞)`, then
`exp(rate t) E(t)` is antitone on `(0,∞)`. -/
theorem weighted_energy_antitoneOn_Ioi_of_hasDerivAt_le_neg_mul
    {E E' : ℝ → ℝ} {rate : ℝ}
    (hderiv : ∀ t, 0 < t → HasDerivAt E (E' t) t)
    (hle : ∀ t, 0 < t → E' t ≤ -rate * E t) :
    AntitoneOn (fun t => Real.exp (rate * t) * E t) (Ioi (0 : ℝ)) := by
  apply energy_antitoneOn_Ioi_of_hasDerivAt_nonpos
      (E := fun t => Real.exp (rate * t) * E t)
      (E' := fun t => Real.exp (rate * t) * (rate * E t + E' t))
  · intro t ht
    have hlin : HasDerivAt (fun tau : ℝ => rate * tau) rate t := by
      simpa using (hasDerivAt_id t).const_mul rate
    have hexp : HasDerivAt (fun tau : ℝ => Real.exp (rate * tau))
        (Real.exp (rate * t) * rate) t := hlin.exp
    convert hexp.mul (hderiv t ht) using 1 <;> (try rfl)
    ring_nf
  · intro t ht
    have hsum : rate * E t + E' t ≤ 0 := by
      linarith [hle t ht]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsum

/-- Exponential decay estimate obtained from the differential inequality
`E'(t) ≤ -rate E(t)`. -/
theorem energy_decay_estimate_of_hasDerivAt_le_neg_mul
    {E E' : ℝ → ℝ} {rate : ℝ}
    (hderiv : ∀ t, 0 < t → HasDerivAt E (E' t) t)
    (hle : ∀ t, 0 < t → E' t ≤ -rate * E t) :
    ∀ s t, 0 < s → s ≤ t →
      E t ≤ E s * Real.exp (-rate * (t - s)) := by
  intro s t hs hst
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hweighted :=
    weighted_energy_antitoneOn_Ioi_of_hasDerivAt_le_neg_mul hderiv hle
  have hW :
      Real.exp (rate * t) * E t ≤ Real.exp (rate * s) * E s :=
    hweighted hs ht hst
  have hpos : 0 < Real.exp (rate * t) := Real.exp_pos _
  calc
    E t = (Real.exp (rate * t) * E t) / Real.exp (rate * t) := by
      field_simp [ne_of_gt hpos]
    _ ≤ (Real.exp (rate * s) * E s) / Real.exp (rate * t) :=
      div_le_div_of_nonneg_right hW hpos.le
    _ = E s * Real.exp (-rate * (t - s)) := by
      rw [mul_div_assoc, div_eq_mul_inv, ← Real.exp_neg]
      calc
        Real.exp (rate * s) * (E s * Real.exp (-(rate * t)))
            = E s * (Real.exp (rate * s) * Real.exp (-(rate * t))) := by
              ring_nf
        _ = E s * Real.exp (rate * s + -(rate * t)) := by
              rw [← Real.exp_add]
        _ = E s * Real.exp (-rate * (t - s)) := by
              congr 1
              ring_nf




/-- Exponential energy decay from a differential dissipation inequality and a
Poincare-type control.  This is the abstract core of the Paper3 estimate
`(8.14) -> (8.15)`.

Point 17 status: conditional theorem, state ③, for the same reason as
`energy_weighted_antitoneOn_Ioi_of_dissipation_control`. -/
theorem energy_exponential_decay_of_dissipation_control
    {E E' G : ℝ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hK : 0 < K)
    (hderiv : ∀ t, 0 < t → HasDerivAt E (E' t) t)
    (hdiss : ∀ t, 0 < t → (1 / 2 : ℝ) * E' t + c * G t ≤ 0)
    (hcontrol : ∀ t, 0 < t → E t ≤ K * G t) :
    ∀ s t, 0 < s → s ≤ t →
      E t ≤ E s * Real.exp (-(2 * c / K) * (t - s)) := by
  refine energy_decay_estimate_of_hasDerivAt_le_neg_mul hderiv ?_
  intro t ht
  have hd : E' t + 2 * c * G t ≤ 0 := by
    linarith [hdiss t ht]
  have hcoef_nonneg : 0 ≤ 2 * c / K := by positivity
  have hcontrol' :
      (2 * c / K) * E t ≤ (2 * c / K) * (K * G t) :=
    mul_le_mul_of_nonneg_left (hcontrol t ht) hcoef_nonneg
  have hright : (2 * c / K) * (K * G t) = 2 * c * G t := by
    field_simp [ne_of_gt hK]
  have hrateE : (2 * c / K) * E t ≤ 2 * c * G t := by
    simpa [hright] using hcontrol'
  linarith









































































end

end Chemotaxis.Paper3
