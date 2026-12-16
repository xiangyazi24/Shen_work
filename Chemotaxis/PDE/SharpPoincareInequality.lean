import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Sharp Neumann–Poincaré inequality on the unit interval

For `f` continuous on `[0, 1]`, differentiable at every point of `[0, 1]` with
derivative `f'`, and `f'` square integrable,

  `π² · ∫₀¹ (f - f̄)² ≤ ∫₀¹ f'²`,   where `f̄ = ∫₀¹ f`.

The constant `π²` is the first nonzero eigenvalue of `-d²/dx²` on `(0, 1)` with
Neumann boundary conditions, and it is optimal (equality for `cos (π x)`).
No boundary condition on `f` is needed.

Proof.  Subtract the mean, so that `g = f - f̄` has `∫₀¹ g = 0`.  Reflect `g`
evenly to `[-1, 1]` and view it as a `2`-periodic function `G(x) = g |x|`; its
right derivative is the odd reflection `H` of `g'`.  Integration by parts for
Fourier coefficients (`fourierCoeffOn_of_hasDeriv_right`, which only asks for
right derivatives in the open interval, so the corner of `G` at `0` is harmless)
gives `Ĥ(n) = π i n Ĝ(n)`; the boundary term vanishes because `G(-1) = G(1)`.
Hence `π² ‖Ĝ(n)‖² ≤ ‖Ĥ(n)‖²` for `n ≠ 0`, while `Ĝ(0) = ∫₀¹ g = 0`.  Parseval's
identity for `G` and `H` on `[-1, 1]` turns the termwise inequality into
`π² ∫₀¹ g² ≤ ∫₀¹ g'²`.
-/

open MeasureTheory Set
open scoped Interval Real

noncomputable section

namespace Chemotaxis.Poincare

/-! ### Even reflection to `[-1, 1]` -/

/-- The even reflection `x ↦ φ |x|` of a function integrable on `[0, 1]` is
integrable on `[-1, 1]`. -/
theorem intervalIntegrable_comp_abs_neg_one_one {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ volume 0 1) :
    IntervalIntegrable (fun x => φ |x|) volume (-1) 1 := by
  have hneg : IntervalIntegrable (fun x => φ (-x)) volume (-1) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (f := φ) (a := 0) (b := 1)).mp hφ
    simpa using h.symm
  have hleft : IntervalIntegrable (fun x => φ |x|) volume (-1) 0 := by
    refine hneg.congr (fun x hx => ?_)
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
    simp only [abs_of_nonpos hx.2]
  have hright : IntervalIntegrable (fun x => φ |x|) volume 0 1 := by
    refine hφ.congr (fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    simp only [abs_of_pos hx.1]
  exact hleft.trans hright

/-- The integral of the even reflection over `[-1, 1]` is twice the integral
over `[0, 1]`. -/
theorem integral_comp_abs_neg_one_one {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ volume 0 1) :
    ∫ x in (-1 : ℝ)..1, φ |x| = 2 * ∫ x in (0 : ℝ)..1, φ x := by
  have hfull := intervalIntegrable_comp_abs_neg_one_one hφ
  have hleft : IntervalIntegrable (fun x => φ |x|) volume (-1) 0 :=
    hfull.mono_set (by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc le_rfl zero_le_one)
  have hright : IntervalIntegrable (fun x => φ |x|) volume 0 1 :=
    hfull.mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc (by norm_num) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright]
  have h1 : ∫ x in (-1 : ℝ)..0, φ |x| = ∫ x in (0 : ℝ)..1, φ x := by
    have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 0) φ
    have hcongr : ∫ x in (-1 : ℝ)..0, φ |x| = ∫ x in (-1 : ℝ)..0, φ (-x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
      simp only [abs_of_nonpos hx.2]
    rw [hcongr, h]
    simp
  have h2 : ∫ x in (0 : ℝ)..1, φ |x| = ∫ x in (0 : ℝ)..1, φ x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    simp only [abs_of_nonneg hx.1]
  rw [h1, h2]
  ring

/-! ### Odd reflection of the derivative -/

/-- The odd reflection of a function integrable on `[0, 1]`, viewed as a complex
function, is integrable on `[-1, 1]`. -/
theorem intervalIntegrable_oddReflection {ψ : ℝ → ℝ}
    (hψ : IntervalIntegrable ψ volume 0 1) :
    IntervalIntegrable
      (fun x : ℝ => if x < 0 then -((ψ (-x) : ℝ) : ℂ) else ((ψ x : ℝ) : ℂ))
      volume (-1) 1 := by
  have hneg : IntervalIntegrable (fun x => ψ (-x)) volume (-1) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (f := ψ) (a := 0) (b := 1)).mp hψ
    simpa using h.symm
  have hnegC : IntervalIntegrable (fun x => ((ψ (-x) : ℝ) : ℂ)) volume (-1) 0 :=
    ⟨Integrable.ofReal hneg.1, Integrable.ofReal hneg.2⟩
  have hposC : IntervalIntegrable (fun x => ((ψ x : ℝ) : ℂ)) volume 0 1 :=
    ⟨Integrable.ofReal hψ.1, Integrable.ofReal hψ.2⟩
  have hleft : IntervalIntegrable
      (fun x : ℝ => if x < 0 then -((ψ (-x) : ℝ) : ℂ) else ((ψ x : ℝ) : ℂ))
      volume (-1) 0 := by
    refine hnegC.neg.congr_uIoo (fun x hx => ?_)
    rw [uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
    simp [hx.2]
  have hright : IntervalIntegrable
      (fun x : ℝ => if x < 0 then -((ψ (-x) : ℝ) : ℂ) else ((ψ x : ℝ) : ℂ))
      volume 0 1 := by
    refine hposC.congr_uIoo (fun x hx => ?_)
    rw [uIoo_of_le zero_le_one] at hx
    simp [not_lt.mpr hx.1.le]
  exact hleft.trans hright

/-- The squared modulus of the odd reflection is the even reflection of the
square. -/
theorem norm_sq_oddReflection (ψ : ℝ → ℝ) (x : ℝ) :
    ‖(if x < 0 then -((ψ (-x) : ℝ) : ℂ) else ((ψ x : ℝ) : ℂ))‖ ^ 2 =
      ψ |x| ^ 2 := by
  by_cases hx : x < 0
  · rw [if_pos hx, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs, abs_of_neg hx]
  · rw [if_neg hx, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      abs_of_nonneg (not_lt.mp hx)]

/-- A complex function on `[-1, 1]` that is integrable and has integrable
squared modulus lies in `L²` of `(-1, 1]`. -/
theorem memLp_two_Ioc_neg_one_one {F : ℝ → ℂ}
    (hF : IntervalIntegrable F volume (-1) 1)
    (hF2 : IntervalIntegrable (fun x => ‖F x‖ ^ 2) volume (-1) 1) :
    MemLp F 2 (volume.restrict (Ioc (-1) 1)) := by
  have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (-1 : ℝ) ≤ 1)).mp hF
  have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (-1 : ℝ) ≤ 1)).mp hF2
  exact (memLp_two_iff_integrable_sq_norm (Integrable.aestronglyMeasurable h1)).mpr h2

/-! ### Fourier coefficients of the reflections -/

/-- The zeroth Fourier coefficient of the even reflection is the mean of `g`
over `[0, 1]`; it vanishes for mean-zero `g`. -/
theorem fourierCoeffOn_evenReflection_zero (hab : (-1 : ℝ) < 1) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1)
    (hmean : ∫ x in (0 : ℝ)..1, g x = 0) :
    fourierCoeffOn hab (fun x : ℝ => ((g |x| : ℝ) : ℂ)) 0 = 0 := by
  rw [fourierCoeffOn_eq_integral]
  simp only [neg_zero, fourier_zero, one_smul]
  rw [intervalIntegral.integral_ofReal]
  have h : ∫ x in (-1 : ℝ)..1, g |x| = 2 * ∫ x in (0 : ℝ)..1, g x :=
    integral_comp_abs_neg_one_one hg
  rw [h, hmean]
  simp

/-- For a nonzero frequency the Fourier coefficient of the odd reflection of
`g'` is `π i n` times the Fourier coefficient of the even reflection of `g`, so
its squared modulus is at least `π²` times that of the even reflection. -/
theorem pi_sq_mul_norm_sq_fourierCoeffOn_evenReflection_le
    (hab : (-1 : ℝ) < 1) {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 1))
    (hg_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hH : IntervalIntegrable
      (fun x : ℝ => if x < 0 then -((g' (-x) : ℝ) : ℂ) else ((g' x : ℝ) : ℂ))
      volume (-1) 1)
    {n : ℤ} (hn : n ≠ 0) :
    Real.pi ^ 2 * ‖fourierCoeffOn hab (fun x : ℝ => ((g |x| : ℝ) : ℂ)) n‖ ^ 2 ≤
      ‖fourierCoeffOn hab
        (fun x : ℝ => if x < 0 then -((g' (-x) : ℝ) : ℂ) else ((g' x : ℝ) : ℂ)) n‖ ^ 2 := by
  have hG_cont : ContinuousOn (fun x : ℝ => ((g |x| : ℝ) : ℂ)) [[(-1 : ℝ), 1]] := by
    rw [uIcc_of_le hab.le]
    exact Complex.continuous_ofReal.comp_continuousOn
      (hg_cont.comp continuous_abs.continuousOn
        (fun x hx => ⟨abs_nonneg x, abs_le.mpr hx⟩))
  have hderiv : ∀ x ∈ Ioo (min (-1 : ℝ) 1) (max (-1) 1),
      HasDerivWithinAt (fun x : ℝ => ((g |x| : ℝ) : ℂ))
        (if x < 0 then -((g' (-x) : ℝ) : ℂ) else ((g' x : ℝ) : ℂ)) (Ioi x) x := by
    intro x hx
    have hmin : min (-1 : ℝ) 1 = -1 := by norm_num
    have hmax : max (-1 : ℝ) 1 = 1 := by norm_num
    rw [hmin, hmax] at hx
    rcases lt_or_ge x 0 with hneg | hnn
    · have hd0 : HasDerivAt (fun y => g (-y)) (-g' (-x)) x := by
        have h := (hg_deriv (-x) ⟨by linarith, by linarith [hx.1]⟩).comp x
          (hasDerivAt_neg x)
        simpa [Function.comp_def] using h
      have hev : (fun y : ℝ => ((g |y| : ℝ) : ℂ)) =ᶠ[nhds x]
          (fun y : ℝ => ((g (-y) : ℝ) : ℂ)) := by
        filter_upwards [Iio_mem_nhds hneg] with y hy
        simp only [abs_of_neg (Set.mem_Iio.mp hy)]
      have hd := hd0.ofReal_comp.congr_of_eventuallyEq hev
      rw [if_pos hneg, ← Complex.ofReal_neg]
      exact hd.hasDerivWithinAt
    · have hd := ((hg_deriv x ⟨hnn, hx.2.le⟩).ofReal_comp).hasDerivWithinAt (s := Ioi x)
      have hd' : HasDerivWithinAt (fun y : ℝ => ((g |y| : ℝ) : ℂ)) ((g' x : ℝ) : ℂ)
          (Ioi x) x :=
        hd.congr (fun y hy => by
            simp only [abs_of_nonneg (hnn.trans (le_of_lt (Set.mem_Ioi.mp hy)))])
          (by simp only [abs_of_nonneg hnn])
      rw [if_neg (not_lt.mpr hnn)]
      exact hd'
  have hcoef := fourierCoeffOn_of_hasDeriv_right hab hn hG_cont hderiv hH
  simp only [abs_neg, abs_one, sub_self, mul_zero, zero_sub] at hcoef
  set A := fourierCoeffOn hab (fun x : ℝ => ((g |x| : ℝ) : ℂ)) n with hA
  set B := fourierCoeffOn hab
    (fun x : ℝ => if x < 0 then -((g' (-x) : ℝ) : ℂ) else ((g' x : ℝ) : ℂ)) n with hB
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hrel : B = (Real.pi * Complex.I * n) * A := by
    rw [hcoef]
    push_cast
    field_simp
    ring
  have hnorm : ‖B‖ = Real.pi * |(n : ℝ)| * ‖A‖ := by
    rw [hrel, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I,
      Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hn
  have hn2 : (1 : ℝ) ≤ |(n : ℝ)| ^ 2 := by nlinarith
  rw [hnorm]
  calc Real.pi ^ 2 * ‖A‖ ^ 2 = (Real.pi * ‖A‖) ^ 2 * 1 := by ring
    _ ≤ (Real.pi * ‖A‖) ^ 2 * |(n : ℝ)| ^ 2 :=
        mul_le_mul_of_nonneg_left hn2 (sq_nonneg _)
    _ = (Real.pi * |(n : ℝ)| * ‖A‖) ^ 2 := by ring

/-! ### The sharp inequality -/

/-- Sharp Poincaré inequality for mean-zero functions on `[0, 1]`:
`π² ∫₀¹ g² ≤ ∫₀¹ g'²`. -/
theorem poincare_unit_interval_sharp_of_mean_zero {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (0 : ℝ) 1))
    (hg_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg'_int : IntervalIntegrable g' volume 0 1)
    (hg'_sq_int : IntervalIntegrable (fun x => g' x ^ 2) volume 0 1)
    (hmean : ∫ x in (0 : ℝ)..1, g x = 0) :
    Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, g x ^ 2 ≤ ∫ x in (0 : ℝ)..1, g' x ^ 2 := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hg_int : IntervalIntegrable g volume 0 1 :=
    hg_cont.intervalIntegrable_of_Icc zero_le_one
  have hg_sq_int : IntervalIntegrable (fun x => g x ^ 2) volume 0 1 :=
    (hg_cont.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hG_cont : ContinuousOn (fun x : ℝ => ((g |x| : ℝ) : ℂ)) (Icc (-1) 1) :=
    Complex.continuous_ofReal.comp_continuousOn
      (hg_cont.comp continuous_abs.continuousOn
        (fun x hx => ⟨abs_nonneg x, abs_le.mpr hx⟩))
  have hG_int : IntervalIntegrable (fun x : ℝ => ((g |x| : ℝ) : ℂ)) volume (-1) 1 :=
    hG_cont.intervalIntegrable_of_Icc hab.le
  have hGnorm : ∀ x : ℝ, ‖((g |x| : ℝ) : ℂ)‖ ^ 2 = g |x| ^ 2 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hG_sq : IntervalIntegrable (fun x : ℝ => ‖((g |x| : ℝ) : ℂ)‖ ^ 2) volume (-1) 1 := by
    simp only [hGnorm]
    exact intervalIntegrable_comp_abs_neg_one_one (φ := fun x => g x ^ 2) hg_sq_int
  have hH_int := intervalIntegrable_oddReflection hg'_int
  have hH_sq : IntervalIntegrable
      (fun x : ℝ =>
        ‖(if x < 0 then -((g' (-x) : ℝ) : ℂ) else ((g' x : ℝ) : ℂ))‖ ^ 2)
      volume (-1) 1 := by
    simp only [norm_sq_oddReflection]
    exact intervalIntegrable_comp_abs_neg_one_one (φ := fun x => g' x ^ 2) hg'_sq_int
  have hsG := hasSum_sq_fourierCoeffOn hab (memLp_two_Ioc_neg_one_one hG_int hG_sq)
  have hsH := hasSum_sq_fourierCoeffOn hab (memLp_two_Ioc_neg_one_one hH_int hH_sq)
  have hle : ∀ n : ℤ,
      Real.pi ^ 2 * ‖fourierCoeffOn hab (fun x : ℝ => ((g |x| : ℝ) : ℂ)) n‖ ^ 2 ≤
        ‖fourierCoeffOn hab
          (fun x : ℝ => if x < 0 then -((g' (-x) : ℝ) : ℂ) else ((g' x : ℝ) : ℂ)) n‖ ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [fourierCoeffOn_evenReflection_zero hab hg_int hmean, norm_zero]
      have h0 := sq_nonneg ‖fourierCoeffOn hab
        (fun x : ℝ => if x < 0 then -((g' (-x) : ℝ) : ℂ) else ((g' x : ℝ) : ℂ)) 0‖
      nlinarith
    · exact pi_sq_mul_norm_sq_fourierCoeffOn_evenReflection_le hab hg_cont hg_deriv
        hH_int hn
  have key := hasSum_le hle (hsG.mul_left (Real.pi ^ 2)) hsH
  have eG : ∫ x in (-1 : ℝ)..1, ‖((g |x| : ℝ) : ℂ)‖ ^ 2 =
      2 * ∫ x in (0 : ℝ)..1, g x ^ 2 := by
    simp only [hGnorm]
    exact integral_comp_abs_neg_one_one (φ := fun x => g x ^ 2) hg_sq_int
  have eH : ∫ x in (-1 : ℝ)..1,
      ‖(if x < 0 then -((g' (-x) : ℝ) : ℂ) else ((g' x : ℝ) : ℂ))‖ ^ 2 =
        2 * ∫ x in (0 : ℝ)..1, g' x ^ 2 := by
    simp only [norm_sq_oddReflection]
    exact integral_comp_abs_neg_one_one (φ := fun x => g' x ^ 2) hg'_sq_int
  rw [eG, eH, smul_eq_mul, smul_eq_mul] at key
  have h2 : ((1 : ℝ) - -1)⁻¹ = 1 / 2 := by norm_num
  rw [h2] at key
  linarith

/-- **Sharp Neumann–Poincaré inequality on `[0, 1]`.**  For `f` continuously
differentiable in the sense of the hypotheses, with mean `f̄ = ∫₀¹ f`,
`π² ∫₀¹ (f - f̄)² ≤ ∫₀¹ f'²`.  The hypotheses are those of
`poincare_unit_interval_coarse`; the constant `π²` is the first nonzero Neumann
eigenvalue and cannot be improved. -/
theorem poincare_unit_interval_sharp
    {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1))
    (hf_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf'_int : IntervalIntegrable f' volume 0 1)
    (hf'_sq_int : IntervalIntegrable (fun x => f' x ^ 2) volume 0 1) :
    let fbar := ∫ x in (0 : ℝ)..1, f x
    Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, (f x - fbar) ^ 2 ≤
      ∫ x in (0 : ℝ)..1, f' x ^ 2 := by
  intro fbar
  refine poincare_unit_interval_sharp_of_mean_zero (g := fun x => f x - fbar)
    (hf_cont.sub continuousOn_const) ?_ hf'_int hf'_sq_int ?_
  · intro x hx
    have h := (hf_deriv x hx).sub (hasDerivAt_const x fbar)
    simp only [sub_zero] at h
    exact h
  · show ∫ x in (0 : ℝ)..1, (f x - fbar) = 0
    rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [sub_zero, one_smul, fbar, sub_self]

/-- The sharp inequality in the form `∫₀¹ (f - f̄)² ≤ (1 / π²) ∫₀¹ f'²`. -/
theorem poincare_unit_interval_sharp_div
    {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1))
    (hf_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf'_int : IntervalIntegrable f' volume 0 1)
    (hf'_sq_int : IntervalIntegrable (fun x => f' x ^ 2) volume 0 1) :
    let fbar := ∫ x in (0 : ℝ)..1, f x
    ∫ x in (0 : ℝ)..1, (f x - fbar) ^ 2 ≤
      1 / Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, f' x ^ 2 := by
  intro fbar
  have h : Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, (f x - fbar) ^ 2 ≤
      ∫ x in (0 : ℝ)..1, f' x ^ 2 :=
    poincare_unit_interval_sharp hf_cont hf_deriv hf'_int hf'_sq_int
  have hpi : 0 < Real.pi ^ 2 := by positivity
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hpi]
  linarith

end Chemotaxis.Poincare

end
