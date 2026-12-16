import Chemotaxis.Paper1.Theorem12WeightedResolverEta

open Filter MeasureTheory Set

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Elementary logistic exhaustion for the weighted core

For fixed `R`, `capWeight eta R` agrees asymptotically with the exponential
weight on the left and is bounded by its plateau `exp (2 * eta * R)` on the
right.  Increasing `R` exhausts the full exponential weight monotonically.
-/

/-- The elementary logistic exhaustion of `exp (2 * eta * z)`. -/
def capWeight (eta R z : ℝ) : ℝ :=
  Real.exp (2 * eta * z) / (1 + Real.exp (2 * eta * (z - R)))

theorem capWeight_pos (eta R z : ℝ) :
    0 < capWeight eta R z := by
  unfold capWeight
  positivity

theorem capWeight_continuous (eta R : ℝ) :
    Continuous (capWeight eta R) := by
  unfold capWeight
  apply Continuous.div₀
  · fun_prop
  · fun_prop
  · intro z
    positivity

theorem capWeight_le_full (eta R z : ℝ) :
    capWeight eta R z ≤ Real.exp (2 * eta * z) := by
  unfold capWeight
  apply div_le_self (Real.exp_pos _).le
  nlinarith [Real.exp_pos (2 * eta * (z - R))]

theorem capWeight_le_plateau (eta R z : ℝ) :
    capWeight eta R z ≤ Real.exp (2 * eta * R) := by
  unfold capWeight
  rw [div_le_iff₀ (by positivity : 0 < 1 + Real.exp (2 * eta * (z - R)))]
  rw [show Real.exp (2 * eta * z) =
      Real.exp (2 * eta * R) * Real.exp (2 * eta * (z - R)) by
    rw [← Real.exp_add]
    congr 1
    ring]
  nlinarith [Real.exp_pos (2 * eta * R),
    Real.exp_pos (2 * eta * (z - R))]

theorem capWeight_mono_R {eta : ℝ} (heta : 0 ≤ eta) (z : ℝ) :
    Monotone (fun R => capWeight eta R z) := by
  intro R₁ R₂ hR
  unfold capWeight
  have hexp : Real.exp (2 * eta * (z - R₂)) ≤
      Real.exp (2 * eta * (z - R₁)) := by
    exact Real.exp_le_exp.mpr (by nlinarith)
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith)

theorem capWeight_tendsto_full {eta : ℝ} (heta : 0 < eta) (z : ℝ) :
    Tendsto (fun R => capWeight eta R z) atTop
      (nhds (Real.exp (2 * eta * z))) := by
  have hlinear : Tendsto (fun R : ℝ => 2 * eta * (z - R)) atTop atBot := by
    have hneg : -2 * eta < 0 := by linarith
    have hbase : Tendsto (fun R : ℝ => (-2 * eta) * R + 2 * eta * z)
        atTop atBot :=
      tendsto_atBot_add_const_right _ (2 * eta * z)
        (tendsto_id.const_mul_atTop_of_neg hneg)
    convert hbase using 1
    funext R
    ring
  have hexp : Tendsto (fun R : ℝ => Real.exp (2 * eta * (z - R)))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlinear
  have hden : Tendsto
      (fun R : ℝ => 1 + Real.exp (2 * eta * (z - R)))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hexp
  have hnum : Tendsto (fun _ : ℝ => Real.exp (2 * eta * z)) atTop
      (nhds (Real.exp (2 * eta * z))) := tendsto_const_nhds
  unfold capWeight
  have hsimpa := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0); simp only [div_one] at hsimpa ⊢;
  exact hsimpa

theorem capWeight_hasDerivAt (eta R z : ℝ) :
    HasDerivAt (capWeight eta R)
      (2 * eta * capWeight eta R z /
        (1 + Real.exp (2 * eta * (z - R)))) z := by
  have hnum : HasDerivAt (fun y : ℝ => Real.exp (2 * eta * y))
      (2 * eta * Real.exp (2 * eta * z)) z := by
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul (2 * eta)).exp
  have hinner : HasDerivAt (fun y : ℝ => 2 * eta * (y - R))
      (2 * eta) z := by
    refine (((hasDerivAt_id z).sub_const R).const_mul (2 * eta)).congr_deriv ?_
    ring
  have hden : HasDerivAt
      (fun y : ℝ => 1 + Real.exp (2 * eta * (y - R)))
      (2 * eta * Real.exp (2 * eta * (z - R))) z := by
    refine (hinner.exp.const_add 1).congr_deriv ?_
    ring
  have hquot := hnum.div hden (by positivity :
    1 + Real.exp (2 * eta * (z - R)) ≠ 0)
  refine hquot.congr_deriv ?_
  unfold capWeight
  field_simp
  ring

theorem capWeight_deriv_eq (eta R z : ℝ) :
    deriv (capWeight eta R) z =
      2 * eta * capWeight eta R z /
        (1 + Real.exp (2 * eta * (z - R))) :=
  (capWeight_hasDerivAt eta R z).deriv




/-! ## Pointwise difference equation -/




/-! ## Fixed-cap integrability -/

/-- Full exponential integrability dominates every fixed logistic cap. -/
theorem capWeight_mul_sq_integrable_of_full
    {eta R : ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun z => Real.exp (2 * eta * z) * |w z| ^ 2)) :
    Integrable (fun z => capWeight eta R z * |w z| ^ 2) := by
  refine hfull.mono'
    ((capWeight_continuous eta R).mul (hw.abs.pow 2)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (capWeight_pos eta R z).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (capWeight_le_full eta R z) (sq_nonneg _)


/-! ## Monotone exhaustion -/

/-- A uniform bound for the elementary cap energies implies integrability of
the full exponential energy. -/
theorem fullWeightedL2_integrable_of_uniform_cap
    {eta C : ℝ} (heta : 0 < eta) {w : ℝ → ℝ} (hw : Continuous w)
    (hcap : ∀ n : ℕ,
      Integrable (fun z => capWeight eta (n : ℝ) z * |w z| ^ 2))
    (hbound : ∀ n : ℕ,
      (∫ z : ℝ, capWeight eta (n : ℝ) z * |w z| ^ 2) ≤ C) :
    Integrable (fun z => Real.exp (2 * eta * z) * |w z| ^ 2) := by
  let G : ℕ → ℝ → ℝ :=
    fun n z => capWeight eta (n : ℝ) z * |w z| ^ 2
  let F : ℝ → ℝ := fun z => Real.exp (2 * eta * z) * |w z| ^ 2
  have hGF : ∀ᵐ z : ℝ ∂volume,
      Tendsto (fun n => G n z) atTop (nhds (F z)) := by
    filter_upwards with z
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    have hweight := (capWeight_tendsto_full heta z).comp hnat
    simpa only [G, F, Function.comp_apply, sq_abs] using
      hweight.mul_const (w z ^ 2)
  have hGmeas : ∀ n : ℕ, AEStronglyMeasurable (G n) volume := by
    intro n
    exact ((capWeight_continuous eta (n : ℝ)).mul
      (hw.abs.pow 2)).aestronglyMeasurable
  have hlintegral_le : ∀ n : ℕ,
      (∫⁻ z : ℝ, ‖G n z‖ₑ ∂volume) ≤ ENNReal.ofReal C := by
    intro n
    have hnonneg : ∀ z : ℝ, 0 ≤ G n z := fun z =>
      mul_nonneg (capWeight_pos eta (n : ℝ) z).le (sq_nonneg _)
    calc
      (∫⁻ z : ℝ, ‖G n z‖ₑ ∂volume) =
          ∫⁻ z : ℝ, ENNReal.ofReal (G n z) ∂volume := by
        apply lintegral_congr
        intro z
        exact Real.enorm_of_nonneg (hnonneg z)
      _ = ENNReal.ofReal (∫ z : ℝ, G n z) :=
        (ofReal_integral_eq_lintegral_ofReal (hcap n)
          (Eventually.of_forall hnonneg)).symm
      _ ≤ ENNReal.ofReal C := by
        apply ENNReal.ofReal_le_ofReal
        simpa [G] using hbound n
  have hliminf_le :
      liminf (fun n => ∫⁻ z : ℝ, ‖G n z‖ₑ ∂volume) atTop ≤
        ENNReal.ofReal C :=
    liminf_le_of_frequently_le' (Frequently.of_forall hlintegral_le)
  have hliminf_ne :
      liminf (fun n => ∫⁻ z : ℝ, ‖G n z‖ₑ ∂volume) atTop ≠ ⊤ :=
    (lt_of_le_of_lt hliminf_le ENNReal.ofReal_lt_top).ne
  exact MeasureTheory.integrable_of_tendsto hGF hGmeas hliminf_ne

/-- The cap energies converge to the full exponential energy once the latter
is known finite. -/
theorem tentEnergy_mono_limit
    {eta : ℝ} (heta : 0 < eta) {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun z => Real.exp (2 * eta * z) * |w z| ^ 2)) :
    Tendsto
      (fun n : ℕ => ∫ z : ℝ, capWeight eta (n : ℝ) z * |w z| ^ 2)
      atTop
      (nhds (∫ z : ℝ, Real.exp (2 * eta * z) * |w z| ^ 2)) := by
  apply integral_tendsto_of_tendsto_of_monotone
  · intro n
    exact capWeight_mul_sq_integrable_of_full hw hfull
  · exact hfull
  · filter_upwards with z
    intro n m hnm
    exact mul_le_mul_of_nonneg_right
      (capWeight_mono_R heta.le z (Nat.cast_le.mpr hnm)) (sq_nonneg _)
  · filter_upwards with z
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_apply, sq_abs] using
      ((capWeight_tendsto_full heta z).comp hnat).mul_const
      (w z ^ 2)


end Chemotaxis.Paper1
