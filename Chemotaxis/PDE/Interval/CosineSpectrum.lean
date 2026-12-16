import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import Chemotaxis.PDE.Interval.IntervalDomain
import Chemotaxis.Paper3.PersistenceAndStabilityCriteria

open MeasureTheory

noncomputable section

namespace Chemotaxis.CosineSpectrum

open _root_.Chemotaxis.Paper3


/-- The same cosine mode as a function on the ambient real line. -/
def cosineMode (n : ℕ) (x : ℝ) : ℝ :=
  Real.cos ((n : ℝ) * Real.pi * x)

/-- The eigenvalue attached to the `n`-th Neumann cosine mode. -/
def cosineEigenvalue (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * Real.pi ^ 2





private theorem hasDerivAt_const_mul_id (a x : ℝ) :
    HasDerivAt (fun y : ℝ => a * y) a x := by
  simpa using (hasDerivAt_id x).const_mul a

private theorem intervalIntegral_cos_mul_eq
    {a : ℝ} (ha : a ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos (a * x) = Real.sin a / a := by
  let F : ℝ → ℝ := fun x => Real.sin (a * x) / a
  have hderiv :
      ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Real.cos (a * x)) x := by
    intro x _hx
    have hsin :
        HasDerivAt (fun y : ℝ => Real.sin (a * y))
          (Real.cos (a * x) * a) x :=
      (Real.hasDerivAt_sin (a * x)).comp x (hasDerivAt_const_mul_id a x)
    convert hsin.div_const a using 1 <;> (try rfl)
    field_simp [ha]
  have hint :
      IntervalIntegrable (fun x : ℝ => Real.cos (a * x))
        volume (0 : ℝ) 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) hderiv hint
  simpa [F, ha] using hftc

private theorem intervalIntegral_cos_int_mul_pi_eq_zero
    {k : ℤ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) = 0 := by
  have hk_real : (k : ℝ) ≠ 0 := by
    exact_mod_cast hk
  have hfreq : (k : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero hk_real Real.pi_ne_zero
  have h :=
    intervalIntegral_cos_mul_eq (a := (k : ℝ) * Real.pi) hfreq
  have hsin : Real.sin ((k : ℝ) * Real.pi) = 0 := by
    simp
  simpa [hsin, mul_assoc] using h

private theorem cosine_product_eq_half_sum (m n : ℕ) (x : ℝ) :
    cosineMode m x * cosineMode n x =
      (1 / 2 : ℝ) *
        (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi * x) +
          Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * Real.pi * x)) := by
  have h :=
    Real.two_mul_cos_mul_cos
      ((m : ℝ) * Real.pi * x) ((n : ℝ) * Real.pi * x)
  have hsub :
      (m : ℝ) * Real.pi * x - (n : ℝ) * Real.pi * x =
        (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi * x := by
    have hcast :
        (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) = (m : ℝ) - (n : ℝ) := by
      norm_num
    rw [hcast]
    ring
  have hadd :
      (m : ℝ) * Real.pi * x + (n : ℝ) * Real.pi * x =
        (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * Real.pi * x := by
    have hcast :
        (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) = (m : ℝ) + (n : ℝ) := by
      norm_num
    rw [hcast]
    ring
  rw [hsub, hadd] at h
  unfold cosineMode
  calc
    Real.cos ((m : ℝ) * Real.pi * x) *
        Real.cos ((n : ℝ) * Real.pi * x)
        = (1 / 2 : ℝ) *
          (2 * Real.cos ((m : ℝ) * Real.pi * x) *
            Real.cos ((n : ℝ) * Real.pi * x)) := by
          ring
    _ = (1 / 2 : ℝ) *
        (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi * x) +
          Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * Real.pi * x)) := by
          rw [h]

theorem cosineMode_orthogonal {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in (0 : ℝ)..1, cosineMode m x * cosineMode n x = 0 := by
  have hdiff_ne : ((m : ℤ) - (n : ℤ) : ℤ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast hmn)
  have hsum_ne : ((m : ℤ) + (n : ℤ) : ℤ) ≠ 0 := by
    have hsum_nat : m + n ≠ 0 := by
      intro hzero
      have hm0 : m = 0 := Nat.eq_zero_of_add_eq_zero_right hzero
      have hn0 : n = 0 := Nat.eq_zero_of_add_eq_zero_left hzero
      exact hmn (hm0.trans hn0.symm)
    exact_mod_cast hsum_nat
  have hdiff_int :
      IntervalIntegrable
        (fun x : ℝ =>
          Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi * x))
        volume (0 : ℝ) 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hsum_int :
      IntervalIntegrable
        (fun x : ℝ =>
          Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * Real.pi * x))
        volume (0 : ℝ) 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  calc
    ∫ x in (0 : ℝ)..1, cosineMode m x * cosineMode n x
        = ∫ x in (0 : ℝ)..1,
            (1 / 2 : ℝ) *
              (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi * x) +
                Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * Real.pi * x)) := by
          apply intervalIntegral.integral_congr
          intro x _hx
          exact cosine_product_eq_half_sum m n x
    _ = (1 / 2 : ℝ) *
          ((∫ x in (0 : ℝ)..1,
              Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi * x)) +
            (∫ x in (0 : ℝ)..1,
              Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * Real.pi * x))) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add hdiff_int hsum_int]
    _ = 0 := by
          rw [intervalIntegral_cos_int_mul_pi_eq_zero hdiff_ne,
            intervalIntegral_cos_int_mul_pi_eq_zero hsum_ne]
          ring

theorem cosineMode_self_integral_zero :
    ∫ x in (0 : ℝ)..1, cosineMode 0 x * cosineMode 0 x = 1 := by
  simp [cosineMode]

theorem cosineMode_self_integral_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..1, cosineMode n x * cosineMode n x = 1 / 2 := by
  have hsum_ne : ((n : ℤ) + (n : ℤ) : ℤ) ≠ 0 := by
    have hsum_nat : n + n ≠ 0 := by
      intro hzero
      exact hn (Nat.eq_zero_of_add_eq_zero_right hzero)
    exact_mod_cast hsum_nat
  have hone_int :
      IntervalIntegrable (fun _x : ℝ => (1 : ℝ)) volume (0 : ℝ) 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hsum_int :
      IntervalIntegrable
        (fun x : ℝ =>
          Real.cos ((((n : ℤ) + (n : ℤ) : ℤ) : ℝ) * Real.pi * x))
        volume (0 : ℝ) 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  calc
    ∫ x in (0 : ℝ)..1, cosineMode n x * cosineMode n x
        = ∫ x in (0 : ℝ)..1,
            (1 / 2 : ℝ) *
              (Real.cos (((((n : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi) * x) +
                Real.cos ((((n : ℤ) + (n : ℤ) : ℤ) : ℝ) * Real.pi * x)) := by
          apply intervalIntegral.integral_congr
          intro x _hx
          convert cosine_product_eq_half_sum n n x using 2
    _ = ∫ x in (0 : ℝ)..1,
            (1 / 2 : ℝ) *
              ((1 : ℝ) +
                Real.cos ((((n : ℤ) + (n : ℤ) : ℤ) : ℝ) * Real.pi * x)) := by
          apply intervalIntegral.integral_congr
          intro x _hx
          simp
    _ = (1 / 2 : ℝ) *
          ((∫ x in (0 : ℝ)..1, (1 : ℝ)) +
            (∫ x in (0 : ℝ)..1,
              Real.cos ((((n : ℤ) + (n : ℤ) : ℤ) : ℝ) * Real.pi * x))) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add hone_int hsum_int]
    _ = 1 / 2 := by
          rw [intervalIntegral_cos_int_mul_pi_eq_zero hsum_ne]
          norm_num


theorem cosineMode_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (cosineMode n)
      (-((n : ℝ) * Real.pi) *
        Real.sin ((n : ℝ) * Real.pi * x)) x := by
  have h :=
    (Real.hasDerivAt_cos ((n : ℝ) * Real.pi * x)).comp x
      (hasDerivAt_const_mul_id ((n : ℝ) * Real.pi) x)
  unfold cosineMode
  convert h using 1 <;> (try rfl)
  ring









/-- Paper3 spectral data generated by the unit-interval cosine modes. -/
def paper3CosineSpectralData : _root_.Chemotaxis.Paper3.SpectralData where
  eigenvalue := cosineEigenvalue
  firstNonzero := Real.pi ^ 2

theorem paper3CosineSpectralData_eq_unitInterval :
    paper3CosineSpectralData =
      _root_.Chemotaxis.Paper3.unitIntervalNeumannSpectrum := by
  rfl

/-- The cosine spectral data satisfies the Paper3 Neumann-spectrum API. -/
theorem paper3Cosine_hasNeumannSpectrum :
    _root_.Chemotaxis.Paper3.HasNeumannSpectrum paper3CosineSpectralData := by
  simpa [paper3CosineSpectralData_eq_unitInterval] using
    _root_.Chemotaxis.Paper3.unitIntervalNeumannSpectrum_hasNeumannSpectrum


/-- Neumann spectrum package attached to `IntervalDomain.intervalDomain`. -/
abbrev intervalDomainNeumannSpectrum : _root_.Chemotaxis.Paper3.SpectralData :=
  paper3CosineSpectralData

/-- Domain-indexed carrier for a Paper3 Neumann spectrum.  The current Paper3
API keeps spectral positivity separate from the bounded-domain structure, so
this class records the attachment point without changing that API. -/
class DomainNeumannSpectrum (D : _root_.Chemotaxis.Paper2.BoundedDomainData) where
  spectralData : _root_.Chemotaxis.Paper3.SpectralData
  hasNeumannSpectrum : _root_.Chemotaxis.Paper3.HasNeumannSpectrum spectralData

/-- The concrete unit-interval bounded domain uses the cosine spectral data. -/
instance intervalDomain_domainNeumannSpectrum :
    DomainNeumannSpectrum _root_.Chemotaxis.IntervalDomain.intervalDomain where
  spectralData := intervalDomainNeumannSpectrum
  hasNeumannSpectrum := paper3Cosine_hasNeumannSpectrum


/-! ### Paper3 cosine spectral closures -/































































































end Chemotaxis.CosineSpectrum

end
