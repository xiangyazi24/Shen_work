import Mathlib
import Chemotaxis.Paper3.PersistenceAndStabilityCriteria

/-!
  Spectral fractional-power coefficient spaces for the one-dimensional
  Neumann Laplacian on `(0, L)`.

  The eigenvalues are `λₙ = (nπ/L)^2`.  This file records the coefficient
  characterization of the shifted fractional domain `(I - Δ)^σ` and the
  analytic core of the one-dimensional embedding: weighted `ℓ²` coefficients
  plus a summable reciprocal spectral trace give an absolutely convergent
  cosine series, hence a continuous representative.

  Scope note: this is the Hilbert/coefficient form of the H3.1 side input.
  It does not identify this concrete coefficient space with the abstract
  `Paper3.StabilityNorms.xpSigmaDistance` field; that bridge belongs to the
  Paper3 norm package rather than this standalone spectral block.  The Paper3
  bridge at the end of this file therefore keeps the remaining norm-comparison
  and small-data inputs explicit.
-/

noncomputable section

namespace Chemotaxis.PDE.FractionalPower

open _root_.Chemotaxis.Paper3

/-- Neumann eigenvalue `λₙ = (nπ/L)^2` for the interval of length `L`. -/
def neumannEigenvalue (L : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) * Real.pi / L) ^ 2

/-- Shifted fractional-power weight `(1 + λₙ)^(2σ)`. -/
def fractionalPowerWeight (L sigma : ℝ) (n : ℕ) : ℝ :=
  (1 + neumannEigenvalue L n) ^ (2 * sigma)

/-- The weighted coefficient energy summand defining `X^σ`. -/
def fractionalPowerEnergyTerm (L sigma : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  fractionalPowerWeight L sigma n * ‖a n‖ ^ 2

/-- Reciprocal shifted spectral weight.  Summability of this trace is the
one-dimensional input behind the `X^σ ↪ C⁰` embedding. -/
def reciprocalFractionalPowerWeight (L sigma : ℝ) (n : ℕ) : ℝ :=
  (fractionalPowerWeight L sigma n)⁻¹

/-- Reciprocal trace weight for one spatial derivative:
`λₙ (1 + λₙ)^(-2σ)`. -/
def derivativeReciprocalFractionalPowerWeight (L sigma : ℝ) (n : ℕ) : ℝ :=
  neumannEigenvalue L n * reciprocalFractionalPowerWeight L sigma n



theorem neumannEigenvalue_nonneg (L : ℝ) (n : ℕ) :
    0 ≤ neumannEigenvalue L n := by
  dsimp [neumannEigenvalue]
  positivity

theorem one_add_neumannEigenvalue_pos (L : ℝ) (n : ℕ) :
    0 < 1 + neumannEigenvalue L n := by
  have hlambda := neumannEigenvalue_nonneg L n
  linarith

theorem fractionalPowerWeight_pos (L sigma : ℝ) (n : ℕ) :
    0 < fractionalPowerWeight L sigma n := by
  dsimp [fractionalPowerWeight]
  exact Real.rpow_pos_of_pos (one_add_neumannEigenvalue_pos L n) _

theorem fractionalPowerEnergyTerm_nonneg
    (L sigma : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    0 ≤ fractionalPowerEnergyTerm L sigma a n := by
  exact mul_nonneg (fractionalPowerWeight_pos L sigma n).le (sq_nonneg _)

theorem reciprocalFractionalPowerWeight_nonneg (L sigma : ℝ) (n : ℕ) :
    0 ≤ reciprocalFractionalPowerWeight L sigma n := by
  dsimp [reciprocalFractionalPowerWeight]
  exact inv_nonneg.mpr (fractionalPowerWeight_pos L sigma n).le

theorem derivativeReciprocalFractionalPowerWeight_nonneg
    (L sigma : ℝ) (n : ℕ) :
    0 ≤ derivativeReciprocalFractionalPowerWeight L sigma n := by
  exact mul_nonneg (neumannEigenvalue_nonneg L n)
    (reciprocalFractionalPowerWeight_nonneg L sigma n)

theorem reciprocalFractionalPowerWeight_succ_le_pseries_majorant
    {L sigma : ℝ} (hL : 0 < L) (hsigma : 1 / 4 < sigma) (n : ℕ) :
    reciprocalFractionalPowerWeight L sigma (n + 1) ≤
      ((Real.pi / L) ^ 2) ^ (-(2 * sigma)) *
        (1 / |(n : ℝ) + 1| ^ (4 * sigma)) := by
  let c : ℝ := (Real.pi / L) ^ 2
  let m : ℕ := n + 1
  have hc_pos : 0 < c := by
    dsimp [c]
    exact sq_pos_of_pos (div_pos Real.pi_pos hL)
  have hm_pos_nat : 0 < m := Nat.succ_pos n
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm_pos_nat
  have hm_sq_pos : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
  have hcm_sq_pos : 0 < c * (m : ℝ) ^ 2 := mul_pos hc_pos hm_sq_pos
  have hneumann :
      neumannEigenvalue L m = c * (m : ℝ) ^ 2 := by
    dsimp [neumannEigenvalue, c]
    ring
  have hbase_le :
      c * (m : ℝ) ^ 2 ≤ 1 + neumannEigenvalue L m := by
    rw [hneumann]
    linarith
  have hexp_nonpos : -(2 * sigma) ≤ 0 := by nlinarith [hsigma]
  have hone_nonneg : 0 ≤ 1 + neumannEigenvalue L m :=
    (one_add_neumannEigenvalue_pos L m).le
  have hrecip_eq :
      reciprocalFractionalPowerWeight L sigma m =
        (1 + neumannEigenvalue L m) ^ (-(2 * sigma)) := by
    dsimp [reciprocalFractionalPowerWeight, fractionalPowerWeight]
    rw [Real.rpow_neg hone_nonneg (2 * sigma)]
  have hpow_le :
      (1 + neumannEigenvalue L m) ^ (-(2 * sigma)) ≤
        (c * (m : ℝ) ^ 2) ^ (-(2 * sigma)) :=
    Real.rpow_le_rpow_of_nonpos hcm_sq_pos hbase_le hexp_nonpos
  have hsquare_rpow :
      ((m : ℝ) ^ 2) ^ (-(2 * sigma)) =
        (m : ℝ) ^ (-(4 * sigma)) := by
    have hpow :
        ((m : ℝ) ^ 2) ^ (-(2 * sigma)) =
          (m : ℝ) ^ ((2 : ℝ) * (-(2 * sigma))) := by
      rw [← Real.rpow_natCast (m : ℝ) 2]
      exact (Real.rpow_mul hm_pos.le (2 : ℝ) (-(2 * sigma))).symm
    calc
      ((m : ℝ) ^ 2) ^ (-(2 * sigma))
          = (m : ℝ) ^ ((2 : ℝ) * (-(2 * sigma))) := hpow
      _ = (m : ℝ) ^ (-(4 * sigma)) := by ring_nf
  have habs :
      |(n : ℝ) + 1| = (m : ℝ) := by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    rw [abs_of_pos hpos]
    dsimp [m]
    norm_num
  have hm_rpow_neg :
      (m : ℝ) ^ (-(4 * sigma)) =
        1 / |(n : ℝ) + 1| ^ (4 * sigma) := by
    rw [habs, Real.rpow_neg hm_pos.le (4 * sigma)]
    ring
  calc
    reciprocalFractionalPowerWeight L sigma (n + 1)
        = reciprocalFractionalPowerWeight L sigma m := by rfl
    _ = (1 + neumannEigenvalue L m) ^ (-(2 * sigma)) := hrecip_eq
    _ ≤ (c * (m : ℝ) ^ 2) ^ (-(2 * sigma)) := hpow_le
    _ = c ^ (-(2 * sigma)) * ((m : ℝ) ^ 2) ^ (-(2 * sigma)) := by
          rw [Real.mul_rpow hc_pos.le (sq_nonneg (m : ℝ))]
    _ = c ^ (-(2 * sigma)) * (1 / |(n : ℝ) + 1| ^ (4 * sigma)) := by
          rw [hsquare_rpow, hm_rpow_neg]
    _ = ((Real.pi / L) ^ 2) ^ (-(2 * sigma)) *
          (1 / |(n : ℝ) + 1| ^ (4 * sigma)) := by
          rfl

/-- For `σ > 1/4`, the shifted reciprocal trace associated to
`λₙ = (nπ/L)^2` is summable. -/
theorem reciprocalFractionalPowerWeight_summable_of_sigma_gt_quarter
    {L sigma : ℝ} (hL : 0 < L) (hsigma : 1 / 4 < sigma) :
    Summable fun n : ℕ => reciprocalFractionalPowerWeight L sigma n := by
  have hp : 1 < 4 * sigma := by nlinarith [hsigma]
  have hpseries :
      Summable fun n : ℕ => 1 / |(n : ℝ) + 1| ^ (4 * sigma) :=
    (Real.summable_one_div_nat_add_rpow 1 (4 * sigma)).mpr hp
  have hmajorant :
      Summable fun n : ℕ =>
        ((Real.pi / L) ^ 2) ^ (-(2 * sigma)) *
          (1 / |(n : ℝ) + 1| ^ (4 * sigma)) :=
    hpseries.mul_left (((Real.pi / L) ^ 2) ^ (-(2 * sigma)))
  have htail :
      Summable fun n : ℕ => reciprocalFractionalPowerWeight L sigma (n + 1) := by
    refine Summable.of_nonneg_of_le
      (fun n => reciprocalFractionalPowerWeight_nonneg L sigma (n + 1))
      (fun n =>
        reciprocalFractionalPowerWeight_succ_le_pseries_majorant
          (L := L) (sigma := sigma) hL hsigma n)
      hmajorant
  exact (summable_nat_add_iff (f := fun n : ℕ =>
    reciprocalFractionalPowerWeight L sigma n) 1).mp htail

theorem derivativeReciprocalFractionalPowerWeight_succ_le_pseries_majorant
    {L sigma : ℝ} (hL : 0 < L) (hsigma : 3 / 4 < sigma) (n : ℕ) :
    derivativeReciprocalFractionalPowerWeight L sigma (n + 1) ≤
      ((Real.pi / L) ^ 2) ^ (1 - 2 * sigma) *
        (1 / |(n : ℝ) + 1| ^ (4 * sigma - 2)) := by
  let c : ℝ := (Real.pi / L) ^ 2
  let m : ℕ := n + 1
  have hsigma_quarter : 1 / 4 < sigma := by linarith
  have hc_pos : 0 < c := by
    dsimp [c]
    exact sq_pos_of_pos (div_pos Real.pi_pos hL)
  have hm_pos_nat : 0 < m := Nat.succ_pos n
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm_pos_nat
  have hneumann :
      neumannEigenvalue L m = c * (m : ℝ) ^ 2 := by
    dsimp [neumannEigenvalue, c]
    ring
  have hrecip_le :=
    reciprocalFractionalPowerWeight_succ_le_pseries_majorant
      (L := L) (sigma := sigma) hL hsigma_quarter n
  have habs : |(n : ℝ) + 1| = (m : ℝ) := by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    rw [abs_of_pos hpos]
    dsimp [m]
    norm_num
  calc
    derivativeReciprocalFractionalPowerWeight L sigma (n + 1)
        = (c * (m : ℝ) ^ 2) *
            reciprocalFractionalPowerWeight L sigma (n + 1) := by
          dsimp [derivativeReciprocalFractionalPowerWeight]
          rw [show n + 1 = m from rfl, hneumann]
    _ ≤ (c * (m : ℝ) ^ 2) *
          (c ^ (-(2 * sigma)) *
            (1 / |(n : ℝ) + 1| ^ (4 * sigma))) := by
          exact mul_le_mul_of_nonneg_left hrecip_le
            (mul_nonneg hc_pos.le (sq_nonneg (m : ℝ)))
    _ = c ^ (1 - 2 * sigma) *
          (1 / |(n : ℝ) + 1| ^ (4 * sigma - 2)) := by
          rw [habs]
          have hc_id :
              c * c ^ (-(2 * sigma)) = c ^ (1 - 2 * sigma) := by
            calc
              c * c ^ (-(2 * sigma))
                  = c ^ (1 : ℝ) * c ^ (-(2 * sigma)) := by
                    rw [Real.rpow_one]
              _ = c ^ ((1 : ℝ) + (-(2 * sigma))) := by
                    rw [← Real.rpow_add hc_pos 1 (-(2 * sigma))]
              _ = c ^ (1 - 2 * sigma) := by ring_nf
          have hm_id :
              (m : ℝ) ^ 2 * (1 / (m : ℝ) ^ (4 * sigma)) =
                1 / (m : ℝ) ^ (4 * sigma - 2) := by
            calc
              (m : ℝ) ^ 2 * (1 / (m : ℝ) ^ (4 * sigma))
                  = (m : ℝ) ^ (2 : ℝ) /
                      (m : ℝ) ^ (4 * sigma) := by
                    rw [Real.rpow_two]
                    ring
              _ = (m : ℝ) ^ ((2 : ℝ) - 4 * sigma) := by
                    rw [← Real.rpow_sub' hm_pos.le
                      (by ring_nf; linarith [hsigma])]
              _ = 1 / (m : ℝ) ^ (4 * sigma - 2) := by
                    have hexp :
                        (2 : ℝ) - 4 * sigma = -(4 * sigma - 2) := by
                      ring
                    rw [hexp, Real.rpow_neg hm_pos.le (4 * sigma - 2)]
                    rw [one_div]
          calc
            (c * (m : ℝ) ^ 2) *
                (c ^ (-(2 * sigma)) *
                  (1 / (m : ℝ) ^ (4 * sigma)))
                = (c * c ^ (-(2 * sigma))) *
                    ((m : ℝ) ^ 2 *
                      (1 / (m : ℝ) ^ (4 * sigma))) := by
                  ring
            _ = c ^ (1 - 2 * sigma) *
                (1 / (m : ℝ) ^ (4 * sigma - 2)) := by
                  rw [hc_id, hm_id]

/-- For `σ > 3/4`, the one-derivative reciprocal shifted spectral trace is
summable.  This is the coefficient-side core of the one-dimensional
`X^σ ↪ C¹` embedding. -/
theorem derivativeReciprocalFractionalPowerWeight_summable_of_sigma_gt_three_quarters
    {L sigma : ℝ} (hL : 0 < L) (hsigma : 3 / 4 < sigma) :
    Summable fun n : ℕ =>
      derivativeReciprocalFractionalPowerWeight L sigma n := by
  have hp : 1 < 4 * sigma - 2 := by nlinarith [hsigma]
  have hpseries :
      Summable fun n : ℕ => 1 / |(n : ℝ) + 1| ^ (4 * sigma - 2) :=
    (Real.summable_one_div_nat_add_rpow 1 (4 * sigma - 2)).mpr hp
  have hmajorant :
      Summable fun n : ℕ =>
        ((Real.pi / L) ^ 2) ^ (1 - 2 * sigma) *
          (1 / |(n : ℝ) + 1| ^ (4 * sigma - 2)) :=
    hpseries.mul_left (((Real.pi / L) ^ 2) ^ (1 - 2 * sigma))
  have htail :
      Summable fun n : ℕ =>
        derivativeReciprocalFractionalPowerWeight L sigma (n + 1) := by
    refine Summable.of_nonneg_of_le
      (fun n => derivativeReciprocalFractionalPowerWeight_nonneg L sigma (n + 1))
      (fun n =>
        derivativeReciprocalFractionalPowerWeight_succ_le_pseries_majorant
          (L := L) (sigma := sigma) hL hsigma n)
      hmajorant
  exact (summable_nat_add_iff (f := fun n : ℕ =>
    derivativeReciprocalFractionalPowerWeight L sigma n) 1).mp htail

/-- Weighted `ℓ²` coefficients are `ℓ¹` once the reciprocal spectral trace is
summable.  This is the Cauchy-Schwarz/Young inequality core of the
one-dimensional fractional-domain embedding. -/
theorem coeff_norm_summable_of_reciprocal_trace
    {L sigma : ℝ} (a : ℕ → ℂ)
    (henergy : Summable fun n : ℕ => fractionalPowerEnergyTerm L sigma a n)
    (htrace : Summable fun n : ℕ => reciprocalFractionalPowerWeight L sigma n) :
    Summable fun n : ℕ => ‖a n‖ := by
  let majorant : ℕ → ℝ := fun n =>
    (1 / 2 : ℝ) *
      (fractionalPowerEnergyTerm L sigma a n +
        reciprocalFractionalPowerWeight L sigma n)
  have hmajorant :
      Summable majorant := by
    dsimp [majorant]
    exact (henergy.add htrace).mul_left (1 / 2 : ℝ)
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg (a n)) ?_ hmajorant
  intro n
  have hwpos := fractionalPowerWeight_pos L sigma n
  have hyoung :
      2 * ‖a n‖ * (1 : ℝ) ≤
        fractionalPowerWeight L sigma n * ‖a n‖ ^ 2 +
          (fractionalPowerWeight L sigma n)⁻¹ * (1 : ℝ) ^ 2 :=
    two_mul_le_add_mul_sq (a := ‖a n‖) (b := (1 : ℝ)) hwpos
  dsimp [majorant, fractionalPowerEnergyTerm, reciprocalFractionalPowerWeight]
  nlinarith

theorem sqrt_fractionalPowerEnergy_mul_sqrt_reciprocal_eq_norm
    (L sigma : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    Real.sqrt (fractionalPowerEnergyTerm L sigma a n) *
        Real.sqrt (reciprocalFractionalPowerWeight L sigma n) = ‖a n‖ := by
  have hwpos : 0 < fractionalPowerWeight L sigma n :=
    fractionalPowerWeight_pos L sigma n
  have henergy_nonneg :
      0 ≤ fractionalPowerEnergyTerm L sigma a n :=
    fractionalPowerEnergyTerm_nonneg L sigma a n
  rw [← Real.sqrt_mul henergy_nonneg]
  have hprod :
      fractionalPowerEnergyTerm L sigma a n *
          reciprocalFractionalPowerWeight L sigma n = ‖a n‖ ^ 2 := by
    dsimp [fractionalPowerEnergyTerm, reciprocalFractionalPowerWeight]
    field_simp [hwpos.ne']
  rw [hprod, Real.sqrt_sq (norm_nonneg (a n))]

/-- Quantitative Cauchy-Schwarz form of the one-dimensional spectral
embedding: weighted `ℓ²` coefficients and the reciprocal trace control the
plain `ℓ¹` coefficient norm. -/
theorem tsum_coeff_norm_le_fractionalPowerEnergy_mul_trace
    {L sigma : ℝ} (a : ℕ → ℂ)
    (henergy : Summable fun n : ℕ => fractionalPowerEnergyTerm L sigma a n)
    (htrace : Summable fun n : ℕ => reciprocalFractionalPowerWeight L sigma n) :
    (∑' n : ℕ, ‖a n‖) ≤
      (∑' n : ℕ, fractionalPowerEnergyTerm L sigma a n) ^ (1 / (2 : ℝ)) *
        (∑' n : ℕ, reciprocalFractionalPowerWeight L sigma n) ^ (1 / (2 : ℝ)) := by
  let f : ℕ → ℝ := fun n =>
    Real.sqrt (fractionalPowerEnergyTerm L sigma a n)
  let g : ℕ → ℝ := fun n =>
    Real.sqrt (reciprocalFractionalPowerWeight L sigma n)
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n => Real.sqrt_nonneg _
  have hg_nonneg : ∀ n, 0 ≤ g n := fun n => Real.sqrt_nonneg _
  have hf_sum : Summable fun n : ℕ => f n ^ (2 : ℝ) := by
    dsimp [f]
    convert henergy using 1
    ext n
    rw [Real.rpow_two,
      Real.sq_sqrt (fractionalPowerEnergyTerm_nonneg L sigma a n)]
  have hg_sum : Summable fun n : ℕ => g n ^ (2 : ℝ) := by
    dsimp [g]
    convert htrace using 1
    ext n
    rw [Real.rpow_two,
      Real.sq_sqrt (reciprocalFractionalPowerWeight_nonneg L sigma n)]
  have hholder := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg
    (p := (2 : ℝ)) (q := (2 : ℝ))
    Real.HolderConjugate.two_two hf_nonneg hg_nonneg hf_sum hg_sum
  dsimp [f, g] at hholder
  simpa [sqrt_fractionalPowerEnergy_mul_sqrt_reciprocal_eq_norm,
    Real.rpow_two, Real.sq_sqrt, fractionalPowerEnergyTerm_nonneg,
    reciprocalFractionalPowerWeight_nonneg] using hholder

















/-! ### Paper3 target bridge -/




end Chemotaxis.PDE.FractionalPower
