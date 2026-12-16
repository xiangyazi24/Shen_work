import Chemotaxis.PDE.Interval.LeibnizRule
import Chemotaxis.PDE.HeatSemigroup
import Chemotaxis.PDE.Interval.HeatKernelLpEstimates
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.ODE.Gronwall
import Chemotaxis.Paper1.TravelingWaveEstimatesBase

/-! Second part of `Chemotaxis.Paper1.TravelingWaveEstimates`; the first part is
`Chemotaxis.Paper1.TravelingWaveEstimatesBase`. -/

/-
  Statement layer for Shen,
  "Existence, uniqueness, stability, and monotonicity of traveling waves for
  repulsion/attraction chemotaxis models with logistic type source".

  The declarations below formalize the paper-level targets as propositions.
  They are not proofs of the paper theorems.
-/

open Chemotaxis.PDE
open Chemotaxis.Paper1

open Filter Topology MeasureTheory

namespace Chemotaxis.Paper1

noncomputable section

def subsolutionK (M κ κtilde m gamma : ℝ) : ℝ :=
  let prefactor := m * (κtilde + κ) + 1
  if gamma * κ = 1 then
    prefactor * (M ^ gamma + 3 / 4)
  else if gamma * κ < 1 then
    prefactor * (1 / (1 - gamma ^ 2 * κ ^ 2))
  else
    prefactor *
      (M ^ gamma * (κ ^ 2 * gamma ^ 2 - 1 + gamma * κ) /
        (κ ^ 2 * gamma ^ 2 - 1))

def subsolutionDThreshold
    (χ M κ κtilde m gamma c : ℝ) : ℝ :=
  (1 + |χ| * subsolutionK M κ κtilde m gamma) /
    (c * κtilde - κtilde ^ 2 - 1)

def constantSubsolutionThreshold (χ κ κtilde D : ℝ) : ℝ :=
  min (1 / (1 + |χ|))
    ((κ / (κtilde * D)) ^ (κ / (κtilde - κ)) *
      (1 - κ / κtilde))

theorem subsolutionK_pos
    {M κ κtilde m gamma : ℝ} (hM : 0 < M) (hκ : 0 < κ)
    (hgap : 0 < κtilde - κ) (hm : 0 < m) (hgamma : 0 < gamma) :
    0 < subsolutionK M κ κtilde m gamma := by
  have hκtilde : 0 < κtilde := by linarith
  have hprefactor : 0 < m * (κtilde + κ) + 1 := by
    nlinarith [mul_pos hm (by linarith : 0 < κtilde + κ)]
  unfold subsolutionK
  by_cases heq : gamma * κ = 1
  · rw [if_pos heq]
    exact mul_pos hprefactor
      (add_pos (Real.rpow_pos_of_pos hM _) (by norm_num))
  · rw [if_neg heq]
    by_cases hlt : gamma * κ < 1
    · rw [if_pos hlt]
      apply mul_pos hprefactor
      apply div_pos one_pos
      nlinarith [mul_pos hgamma hκ]
    · rw [if_neg hlt]
      have hgt : 1 < gamma * κ := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      apply mul_pos hprefactor
      apply div_pos
      · apply mul_pos (Real.rpow_pos_of_pos hM _)
        nlinarith
      · nlinarith

theorem subsolutionDThreshold_pos
    {χ M κ κtilde m gamma c : ℝ}
    (hM : 0 < M) (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hm : 0 < m) (hgamma : 0 < gamma)
    (hden : 0 < c * κtilde - κtilde ^ 2 - 1) :
    0 < subsolutionDThreshold χ M κ κtilde m gamma c := by
  unfold subsolutionDThreshold
  apply div_pos
  · exact add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (abs_nonneg χ)
        (subsolutionK_pos hM hκ hgap hm hgamma).le)
  · exact hden

theorem one_lt_D_mul_speed_denominator_of_subsolutionDThreshold_lt_chi_zero
    {M κ κtilde m gamma c D : ℝ}
    (hden : 0 < c * κtilde - κtilde ^ 2 - 1)
    (hD : subsolutionDThreshold 0 M κ κtilde m gamma c < D) :
    1 < D * (c * κtilde - κtilde ^ 2 - 1) := by
  unfold subsolutionDThreshold at hD
  simp only [abs_zero, zero_mul, add_zero] at hD
  have hmul :=
    mul_lt_mul_of_pos_right hD hden
  have hleft :
      (1 / (c * κtilde - κtilde ^ 2 - 1)) *
          (c * κtilde - κtilde ^ 2 - 1) = 1 := by
    rw [one_div, inv_mul_cancel₀ (ne_of_gt hden)]
  nlinarith

theorem one_le_D_of_subsolutionDThreshold_lt_chi_zero_of_den_le_one
    {M κ κtilde m gamma c D : ℝ}
    (hden_pos : 0 < c * κtilde - κtilde ^ 2 - 1)
    (hden_le_one : c * κtilde - κtilde ^ 2 - 1 ≤ 1)
    (hD : subsolutionDThreshold 0 M κ κtilde m gamma c < D) :
    1 ≤ D := by
  have hscale :
      1 < D * (c * κtilde - κtilde ^ 2 - 1) :=
    one_lt_D_mul_speed_denominator_of_subsolutionDThreshold_lt_chi_zero
      hden_pos hD
  have hD_pos : 0 < D := by
    by_contra hnot
    have hD_nonpos : D ≤ 0 := le_of_not_gt hnot
    have hprod_nonpos :
        D * (c * κtilde - κtilde ^ 2 - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hD_nonpos hden_pos.le
    linarith
  have hprod_le_D :
      D * (c * κtilde - κtilde ^ 2 - 1) ≤ D * 1 :=
    mul_le_mul_of_nonneg_left hden_le_one hD_pos.le
  linarith

theorem subsolutionDThreshold_pos_of_kappa_speed
    {χ M κ κtilde m gamma c : ℝ}
    (hM : 0 < M) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hgap : κ < κtilde) (hκtilde1 : κtilde ≤ 1)
    (hm : 0 < m) (hgamma : 0 < gamma) (hc : c = κ + κ⁻¹) :
    0 < subsolutionDThreshold χ M κ κtilde m gamma c :=
  subsolutionDThreshold_pos hM hκ0 (sub_pos.mpr hgap) hm hgamma
    (lowerBarrierRaw_speed_denominator_pos hκ0 hκ1 hgap hκtilde1 hc)

theorem constantSubsolutionThreshold_pos
    {χ κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hD : 0 < D) :
    0 < constantSubsolutionThreshold χ κ κtilde D := by
  have hκtilde : 0 < κtilde := by linarith
  unfold constantSubsolutionThreshold
  apply lt_min
  · exact div_pos one_pos (by positivity)
  · apply mul_pos
    · apply Real.rpow_pos_of_pos
      exact div_pos hκ (mul_pos hκtilde hD)
    · rw [sub_pos]
      exact (div_lt_one hκtilde).mpr (by linarith)

theorem kappaTilde_le_one_plus_alpha_mul_kappa_of_subsolution_range
    {alpha m κ κtilde : ℝ}
    (hrange :
      κtilde ≤ min ((1 + alpha) * κ) (min (m * κ + 1 / 2) 1)) :
    κtilde ≤ (1 + alpha) * κ :=
  le_trans hrange (min_le_left _ _)

theorem kappaTilde_le_one_of_subsolution_range
    {alpha m κ κtilde : ℝ}
    (hrange :
      κtilde ≤ min ((1 + alpha) * κ) (min (m * κ + 1 / 2) 1)) :
    κtilde ≤ 1 :=
  le_trans hrange (le_trans (min_le_right _ _) (min_le_right _ _))

def Lemma_4_1 : Prop :=
  (∀ p : CMParams, p.χ ≤ 0 → p.α ≤ p.m + p.γ - 1 →
    ∀ κ M c : ℝ, 0 < κ → κ < 1 → 1 ≤ M → c = κ + κ⁻¹ →
      ∀ u : ℝ → ℝ, InWaveTrapSet κ M u →
        IsFrozenSuperSolution p c u (upperBarrier κ M)) ∧
  (∀ p : CMParams, 0 ≤ p.χ → p.χ < chiStar p →
    p.α = p.m + p.γ - 1 →
    ∀ κ M c : ℝ, 0 < κ → κ < 1 → 1 ≤ M →
      (1 / (1 - p.χ)) ^ (1 / p.α) ≤ M → c = κ + κ⁻¹ →
      ∀ u : ℝ → ℝ, InWaveTrapSet κ M u →
        IsFrozenSuperSolution p c u (upperBarrier κ M))

theorem Lemma_4_1_neg_branch_forces_const_region_source_bound
    (hL : Lemma_4_1)
    (p : CMParams) (hχ : p.χ < 0)
    (hα : p.α ≤ p.m + p.γ - 1)
    {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    (hc : c = κ + κ⁻¹)
    {u : ℝ → ℝ} (hu : InWaveTrapSet κ 1 u)
    {x : ℝ} (hx : (1 : ℝ) < Real.exp (-κ * x)) :
    frozenElliptic p u x ≤ (u x) ^ p.γ := by
  have hsuper :
      IsFrozenSuperSolution p c u (upperBarrier κ 1) :=
    hL.1 p hχ.le hα κ 1 c hκ hκ1 le_rfl hc u hu
  exact
    frozenWaveOperator_upperBarrier_const_region_nonpos_neg_one_forces_source_bound
      p hχ hu hx (hsuper x)

/-- A concrete trap-set profile used to test the negative-χ plateau branch of
Lemma 4.1.  It lies below `upperBarrier (1/2) 1`, vanishes at `x = -1`, but is
positive nearby. -/
def lemma41CounterexampleProfile : ℝ → ℝ :=
  fun y => upperBarrier (1 / 2) 1 y * min 1 |y + 1|

def lemma41CounterexampleParams : CMParams :=
  { m := 1
    α := 1
    γ := 1
    χ := -1
    hm := by norm_num
    hα := by norm_num
    hγ := by norm_num }

theorem lemma41CounterexampleProfile_mem_trap :
    InWaveTrapSet (1 / 2) 1 lemma41CounterexampleProfile := by
  have hfactor_cont : Continuous fun y : ℝ => min 1 |y + 1| :=
    continuous_const.min ((continuous_id.add continuous_const).abs)
  have hcont : Continuous lemma41CounterexampleProfile := by
    unfold lemma41CounterexampleProfile
    exact (upperBarrier_continuous (1 / 2) 1).mul hfactor_cont
  have hnonneg : ∀ y, 0 ≤ lemma41CounterexampleProfile y := by
    intro y
    unfold lemma41CounterexampleProfile
    exact mul_nonneg (upperBarrier_nonneg (by norm_num) y)
      (le_min (by norm_num) (abs_nonneg _))
  have hle : ∀ y, lemma41CounterexampleProfile y ≤ upperBarrier (1 / 2) 1 y := by
    intro y
    unfold lemma41CounterexampleProfile
    have hupper_nonneg : 0 ≤ upperBarrier (1 / 2) 1 y :=
      upperBarrier_nonneg (by norm_num) y
    have hfactor_le : min 1 |y + 1| ≤ 1 := min_le_left _ _
    calc
      upperBarrier (1 / 2) 1 y * min 1 |y + 1| ≤
          upperBarrier (1 / 2) 1 y * 1 :=
        mul_le_mul_of_nonneg_left hfactor_le hupper_nonneg
      _ = upperBarrier (1 / 2) 1 y := by ring
  refine ⟨⟨hcont, ?_⟩, ?_⟩
  · refine ⟨1, ?_⟩
    intro y
    rw [abs_of_nonneg (hnonneg y)]
    exact le_trans (hle y) (upperBarrier_le_M (1 / 2) 1 y)
  · intro y
    exact ⟨hnonneg y, hle y⟩

theorem lemma41CounterexampleProfile_at_neg_one :
    lemma41CounterexampleProfile (-1) = 0 := by
  simp [lemma41CounterexampleProfile]

theorem lemma41CounterexampleProfile_at_zero :
    lemma41CounterexampleProfile 0 = 1 := by
  norm_num [lemma41CounterexampleProfile, upperBarrier]

theorem frozenElliptic_lemma41CounterexampleProfile_pos :
    0 <
      frozenElliptic lemma41CounterexampleParams
        lemma41CounterexampleProfile (-1) := by
  let u := lemma41CounterexampleProfile
  have htrap : InWaveTrapSet (1 / 2) 1 u :=
    lemma41CounterexampleProfile_mem_trap
  rcases htrap.cunif_bdd.2 with ⟨M, hM⟩
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (u 0)) (hM 0)
  have hint :
      Integrable
        (fun y =>
          Real.exp (-Real.sqrt 1 * |-1 - y|) * u y) :=
    psi_kernel_mul_bounded_integrable (l := 1) (M := M) one_pos
      hM_nonneg hM (-1) htrap.cunif_bdd.1.aestronglyMeasurable
  have hcont_integrand :
      Continuous fun y : ℝ => Real.exp (-Real.sqrt 1 * |-1 - y|) * u y := by
    have hkernel_cont :
        Continuous fun y : ℝ => Real.exp (-Real.sqrt 1 * |-1 - y|) := by
      fun_prop
    exact hkernel_cont.mul htrap.cunif_bdd.1
  have hnonneg_integrand :
      0 ≤ fun y : ℝ => Real.exp (-Real.sqrt 1 * |-1 - y|) * u y := by
    intro y
    exact mul_nonneg (Real.exp_nonneg _) (htrap.nonneg y)
  have hpos_at_zero :
      0 < Real.exp (-Real.sqrt 1 * |-1 - (0 : ℝ)|) * u 0 := by
    have hu0 : u 0 = 1 := lemma41CounterexampleProfile_at_zero
    rw [hu0]
    positivity
  have hIntegral_pos :
      0 < ∫ y : ℝ, Real.exp (-Real.sqrt 1 * |-1 - y|) * u y :=
    integral_pos_of_integrable_nonneg_nonzero
      hcont_integrand hint hnonneg_integrand (x := 0) (ne_of_gt hpos_at_zero)
  unfold frozenElliptic Psi lemma41CounterexampleParams
  simpa [Real.sqrt_one, Real.one_rpow, u] using
    mul_pos (by norm_num : (0 : ℝ) < 1 / (2 * 1)) hIntegral_pos

theorem lemma41Counterexample_source_lt_elliptic :
    (lemma41CounterexampleProfile (-1)) ^
        (lemma41CounterexampleParams.γ) <
      frozenElliptic lemma41CounterexampleParams
        lemma41CounterexampleProfile (-1) := by
  rw [lemma41CounterexampleProfile_at_neg_one]
  have hzero :
      (0 : ℝ) ^ lemma41CounterexampleParams.γ = 0 := by
    norm_num [lemma41CounterexampleParams]
  rw [hzero]
  exact frozenElliptic_lemma41CounterexampleProfile_pos

theorem not_Lemma_4_1 : ¬ Lemma_4_1 := by
  intro hL
  have hforced :=
    Lemma_4_1_neg_branch_forces_const_region_source_bound
      hL lemma41CounterexampleParams
      (by norm_num [lemma41CounterexampleParams])
      (by norm_num [lemma41CounterexampleParams])
      (κ := 1 / 2) (c := 5 / 2)
      (by norm_num) (by norm_num)
      (by norm_num)
      lemma41CounterexampleProfile_mem_trap
      (x := -1)
      (by simp)
  exact not_lt_of_ge hforced lemma41Counterexample_source_lt_elliptic

theorem frozenWaveOperator_const_eq
    (p : CMParams) {c M : ℝ} {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x) (x : ℝ) :
    frozenWaveOperator p c u (fun _ => M) x =
      -p.χ * (M ^ p.m *
        (frozenElliptic p u x - (u x) ^ p.γ)) +
        M * (1 - M ^ p.α) := by
  unfold frozenWaveOperator
  simp only [iteratedDeriv_const, deriv_const, mul_zero, add_zero,     show (2 : ℕ) ≠ 0 from
    by norm_num, ite_false]
  have hconst_deriv :
      deriv (fun y => (fun _ => M) y ^ p.m *
        deriv (frozenElliptic p u) y) x =
      M ^ p.m * (frozenElliptic p u x - (u x) ^ p.γ) := by
    have hW : (fun y => (fun _ : ℝ => M) y ^ p.m *
        deriv (frozenElliptic p u) y) =
      (fun y => M ^ p.m * deriv (frozenElliptic p u) y) := by
      ext y; simp
    rw [hW, deriv_const_mul_field,
      frozenElliptic_deriv_deriv_eq p hu hu_nonneg x]
  rw [hconst_deriv]
  ring

theorem frozenWaveOperator_exp_eq
    (p : CMParams) {c κ : ℝ} {u : ℝ → ℝ}
    (hc : 2 ≤ c) (hκ : κ = kappa c)
    (_hu : IsCUnifBdd u) (_hu_nonneg : ∀ x, 0 ≤ u x) (x : ℝ) :
    frozenWaveOperator p c u (expDecay κ) x =
      -(expDecay κ x) * (expDecay κ x) ^ p.α
      - p.χ * deriv (fun y => (expDecay κ y) ^ p.m *
          deriv (frozenElliptic p u) y) x := by
  unfold frozenWaveOperator
  have hW2 := expDecay_iteratedDeriv_two κ x
  have hW1 := expDecay_deriv κ x
  have hquad : κ ^ 2 - c * κ + 1 = 0 := by
    rw [hκ]; exact kappa_quadratic_eq_zero hc
  rw [hW2, hW1]
  have h : κ ^ 2 * expDecay κ x + c * (-κ * expDecay κ x) +
      expDecay κ x = 0 := by
    have := expDecay_linear_part_eq κ c x
    rw [hW2, hW1, hquad, zero_mul] at this
    linarith
  nlinarith [expDecay_pos κ x, Real.rpow_nonneg (expDecay_pos κ x).le p.α]

theorem constant_subsolution_frozenWaveOperator_nonneg_of_chem_nonneg
    (p : CMParams) {κ κtilde D d c M : ℝ} {u : ℝ → ℝ}
    (hd_pos : 0 < d)
    (hd_le : d ≤ constantSubsolutionThreshold p.χ κ κtilde D)
    (hu : InWaveTrapSet κ M u)
    (hchem :
      ∀ x, 0 ≤
        -p.χ * (d ^ p.m *
          (frozenElliptic p u x - (u x) ^ p.γ))) :
    IsFrozenSubSolutionOn p c u (fun _ => d) Set.univ := by
  intro x _hx
  rw [frozenWaveOperator_const_eq p hu.cunif_bdd hu.nonneg x]
  apply add_nonneg
  · exact hchem x
  · have hd_nonneg : 0 ≤ d := hd_pos.le
    have hd_le_inv : d ≤ 1 / (1 + |p.χ|) := by
      exact le_trans hd_le (min_le_left _ _)
    have hinv_le_one : 1 / (1 + |p.χ|) ≤ (1 : ℝ) := by
      have hden_ge : 1 ≤ 1 + |p.χ| := by
        exact le_add_of_nonneg_right (abs_nonneg p.χ)
      simpa [one_div] using inv_le_one_of_one_le₀ hden_ge
    have hd_le_one : d ≤ 1 := le_trans hd_le_inv hinv_le_one
    exact mul_nonneg hd_nonneg
      (sub_nonneg.mpr
        (Real.rpow_le_one hd_nonneg hd_le_one
          (by linarith [p.hα] : 0 ≤ p.α)))

theorem constant_subsolution_frozenWaveOperator_nonneg_of_small_d_trap
    (p : CMParams) {κ M d c : ℝ} {u : ℝ → ℝ}
    (hM_pos : 0 < M)
    (hd_pos : 0 < d)
    (hsmall : |p.χ| * d ^ (p.m - 1) * M ^ p.γ ≤ 1 - d ^ p.α)
    (hu : InWaveTrapSet κ M u) :
    IsFrozenSubSolutionOn p c u (fun _ => d) Set.univ := by
  intro x _hx
  rw [frozenWaveOperator_const_eq p hu.cunif_bdd hu.nonneg x]
  have hd_nonneg : 0 ≤ d := hd_pos.le
  have hM_nonneg : 0 ≤ M := hM_pos.le
  have hdm_nonneg : 0 ≤ d ^ p.m := Real.rpow_nonneg hd_nonneg _
  have hMγ_nonneg : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM_nonneg _
  have hV_nonneg : 0 ≤ frozenElliptic p u x :=
    frozenElliptic_nonneg p hu.nonneg x
  have hV_le : frozenElliptic p u x ≤ M ^ p.γ :=
    frozenElliptic_le_rpow_of_inWaveTrapSet p hM_pos hu x
  have huγ_nonneg : 0 ≤ (u x) ^ p.γ :=
    Real.rpow_nonneg (hu.nonneg x) _
  have huγ_le : (u x) ^ p.γ ≤ M ^ p.γ :=
    hu.rpow_le_M (by linarith [p.hγ]) x
  let Δ := frozenElliptic p u x - (u x) ^ p.γ
  have hΔ_abs : |Δ| ≤ M ^ p.γ := by
    have hΔ_le : Δ ≤ M ^ p.γ := by
      dsimp [Δ]
      linarith
    have hneg_le : -(M ^ p.γ) ≤ Δ := by
      dsimp [Δ]
      linarith
    exact abs_le.mpr ⟨hneg_le, hΔ_le⟩
  have hchem_core :
      -|p.χ| * (d ^ p.m * M ^ p.γ) ≤ -p.χ * (d ^ p.m * Δ) := by
    have hcoef_abs : |(-p.χ) * Δ| ≤ |p.χ| * M ^ p.γ := by
      calc
        |(-p.χ) * Δ| = |p.χ| * |Δ| := by
          rw [abs_mul, abs_neg]
        _ ≤ |p.χ| * M ^ p.γ :=
          mul_le_mul_of_nonneg_left hΔ_abs (abs_nonneg p.χ)
    have hlower : -(|p.χ| * M ^ p.γ) ≤ (-p.χ) * Δ :=
      le_trans (neg_le_neg hcoef_abs) (neg_abs_le _)
    have hmul := mul_le_mul_of_nonneg_right hlower hdm_nonneg
    calc
      -|p.χ| * (d ^ p.m * M ^ p.γ) =
          (-(|p.χ| * M ^ p.γ)) * d ^ p.m := by ring
      _ ≤ ((-p.χ) * Δ) * d ^ p.m := hmul
      _ = -p.χ * (d ^ p.m * Δ) := by ring
  have hdm_eq : d ^ p.m = d * d ^ (p.m - 1) := by
    calc
      d ^ p.m = d ^ (1 + (p.m - 1)) := by
        congr 1
        ring
      _ = d ^ (1 : ℝ) * d ^ (p.m - 1) := by
        rw [Real.rpow_add hd_pos]
      _ = d * d ^ (p.m - 1) := by
        rw [Real.rpow_one]
  have hsmall_mul :
      |p.χ| * (d ^ p.m * M ^ p.γ) ≤ d * (1 - d ^ p.α) := by
    rw [hdm_eq]
    calc
      |p.χ| * ((d * d ^ (p.m - 1)) * M ^ p.γ) =
          d * (|p.χ| * d ^ (p.m - 1) * M ^ p.γ) := by ring
      _ ≤ d * (1 - d ^ p.α) :=
          mul_le_mul_of_nonneg_left hsmall hd_nonneg
  have hnonneg :
      0 ≤ -|p.χ| * (d ^ p.m * M ^ p.γ) +
          d * (1 - d ^ p.α) := by
    linarith
  have hchem :
      -p.χ * (d ^ p.m *
          (frozenElliptic p u x - (u x) ^ p.γ)) +
        d * (1 - d ^ p.α) ≥ 0 := by
    dsimp [Δ] at hchem_core
    linarith
  linarith

theorem constant_subsolution_frozen_smallness_of_half_bound
    (p : CMParams) {M d : ℝ}
    (hM_pos : 0 < M)
    (hchem : |p.χ| * M ^ p.γ ≤ 1 / 2)
    (hd_pos : 0 < d) (hd_le_half : d ≤ 1 / 2) :
    |p.χ| * d ^ (p.m - 1) * M ^ p.γ ≤ 1 - d ^ p.α := by
  have hd_nonneg : 0 ≤ d := hd_pos.le
  have hd_le_one : d ≤ 1 := by linarith
  have hMγ_nonneg : 0 ≤ M ^ p.γ :=
    Real.rpow_nonneg hM_pos.le _
  have hdm1_le_one : d ^ (p.m - 1) ≤ 1 :=
    Real.rpow_le_one hd_nonneg hd_le_one (by linarith [p.hm])
  have hleft :
      |p.χ| * d ^ (p.m - 1) * M ^ p.γ ≤ |p.χ| * M ^ p.γ := by
    calc
      |p.χ| * d ^ (p.m - 1) * M ^ p.γ ≤
          |p.χ| * 1 * M ^ p.γ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdm1_le_one (abs_nonneg p.χ))
          hMγ_nonneg
      _ = |p.χ| * M ^ p.γ := by ring
  have hdα_le_d : d ^ p.α ≤ d := by
    calc
      d ^ p.α ≤ d ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le_one p.hα
      _ = d := Real.rpow_one d
  have hhalf_le : (1 / 2 : ℝ) ≤ 1 - d ^ p.α := by
    linarith
  exact le_trans hleft (le_trans hchem hhalf_le)

theorem constant_subsolution_frozenWaveOperator_nonneg_of_half_bound_trap
    (p : CMParams) {κ M d c : ℝ} {u : ℝ → ℝ}
    (hM_pos : 0 < M)
    (hchem : |p.χ| * M ^ p.γ ≤ 1 / 2)
    (hd_pos : 0 < d) (hd_le_half : d ≤ 1 / 2)
    (hu : InWaveTrapSet κ M u) :
    IsFrozenSubSolutionOn p c u (fun _ => d) Set.univ :=
  constant_subsolution_frozenWaveOperator_nonneg_of_small_d_trap
    p hM_pos hd_pos
    (constant_subsolution_frozen_smallness_of_half_bound
      p hM_pos hchem hd_pos hd_le_half)
    hu

theorem lowerBarrierRaw_frozenWaveOperator_eq_of_chi_zero
    (p : CMParams) {κ κtilde D c : ℝ} {u : ℝ → ℝ}
    (hχ : p.χ = 0) (x : ℝ) :
    frozenWaveOperator p c u (lowerBarrierRaw κ κtilde D) x =
      (iteratedDeriv 2 (lowerBarrierRaw κ κtilde D) x +
          c * deriv (lowerBarrierRaw κ κtilde D) x +
          lowerBarrierRaw κ κtilde D x) -
        lowerBarrierRaw κ κtilde D x *
          (lowerBarrierRaw κ κtilde D x) ^ p.α := by
  unfold frozenWaveOperator
  rw [hχ]
  ring

theorem lowerBarrierRaw_frozenSubSolution_of_chi_zero_of_logistic_dominance
    (p : CMParams) {κ κtilde D c : ℝ} {u : ℝ → ℝ}
    (hχ : p.χ = 0)
    (hdom :
      ∀ x ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D),
        lowerBarrierRaw κ κtilde D x *
            (lowerBarrierRaw κ κtilde D x) ^ p.α ≤
          iteratedDeriv 2 (lowerBarrierRaw κ κtilde D) x +
            c * deriv (lowerBarrierRaw κ κtilde D) x +
            lowerBarrierRaw κ κtilde D x) :
    IsFrozenSubSolutionOn p c u (lowerBarrierRaw κ κtilde D)
      (Set.Ioi (lowerBarrierXMinus κ κtilde D)) := by
  intro x hx
  rw [lowerBarrierRaw_frozenWaveOperator_eq_of_chi_zero p hχ x]
  exact sub_nonneg.mpr (hdom x hx)

theorem lowerBarrierRaw_logistic_dominance_of_D_ge_one
    (p : CMParams) {κ κtilde D c x : ℝ}
    (hκ : 0 < κ) (hgap : κ < κtilde) (hD_pos : 0 < D)
    (hD_ge_one : 1 ≤ D) (hc : c = κ + κ⁻¹)
    (hκtilde_le : κtilde ≤ (p.α + 1) * κ)
    (hscale : 1 ≤ D * (c * κtilde - κtilde ^ 2 - 1))
    (hx : x ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D)) :
    lowerBarrierRaw κ κtilde D x *
        (lowerBarrierRaw κ κtilde D x) ^ p.α ≤
      iteratedDeriv 2 (lowerBarrierRaw κ κtilde D) x +
        c * deriv (lowerBarrierRaw κ κtilde D) x +
        lowerBarrierRaw κ κtilde D x := by
  have hgap_pos : 0 < κtilde - κ := sub_pos.mpr hgap
  have hx_nonneg : 0 ≤ x := by
    have hxminus_nonneg :=
      lowerBarrierXMinus_nonneg_of_one_le_D hgap_pos hD_ge_one
    exact le_trans hxminus_nonneg hx.le
  have hα1_pos : 0 < p.α + 1 := by linarith [p.hα]
  have hW_pos :
      0 < lowerBarrierRaw κ κtilde D x :=
    lowerBarrierRaw_pos_of_xminus_lt hgap_pos hD_pos hx
  have hW_le_exp :
      lowerBarrierRaw κ κtilde D x ≤ Real.exp (-κ * x) :=
    lowerBarrierRaw_le_exp hD_pos.le
  have hpow :
      lowerBarrierRaw κ κtilde D x *
          (lowerBarrierRaw κ κtilde D x) ^ p.α =
        (lowerBarrierRaw κ κtilde D x) ^ (p.α + 1) := by
    calc
      lowerBarrierRaw κ κtilde D x *
          (lowerBarrierRaw κ κtilde D x) ^ p.α =
        (lowerBarrierRaw κ κtilde D x) ^ (1 : ℝ) *
          (lowerBarrierRaw κ κtilde D x) ^ p.α := by
          rw [Real.rpow_one]
      _ = (lowerBarrierRaw κ κtilde D x) ^ ((1 : ℝ) + p.α) := by
        rw [← Real.rpow_add hW_pos]
      _ = (lowerBarrierRaw κ κtilde D x) ^ (p.α + 1) := by
        congr 1
        ring
  rw [hpow]
  calc
    (lowerBarrierRaw κ κtilde D x) ^ (p.α + 1) ≤
        (Real.exp (-κ * x)) ^ (p.α + 1) :=
      Real.rpow_le_rpow hW_pos.le hW_le_exp hα1_pos.le
    _ = Real.exp (-(p.α + 1) * κ * x) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    _ ≤ Real.exp (-κtilde * x) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ ≤ D * (c * κtilde - κtilde ^ 2 - 1) *
        Real.exp (-κtilde * x) := by
      simpa [one_mul] using
        mul_le_mul_of_nonneg_right hscale (Real.exp_pos (-κtilde * x)).le
    _ =
      iteratedDeriv 2 (lowerBarrierRaw κ κtilde D) x +
        c * deriv (lowerBarrierRaw κ κtilde D) x +
        lowerBarrierRaw κ κtilde D x := by
      rw [lowerBarrierRaw_linear_part_eq_speed_denominator
        (ne_of_gt hκ) hc]

theorem lowerBarrierRaw_frozenSubSolution_chi_zero_of_D_ge_one
    (p : CMParams) {κ κtilde D c : ℝ} {u : ℝ → ℝ}
    (hχ : p.χ = 0)
    (hκ : 0 < κ) (_hκ1 : κ < 1) (hgap : κ < κtilde)
    (_hκtilde1 : κtilde ≤ 1) (hD_pos : 0 < D) (hD_ge_one : 1 ≤ D)
    (hc : c = κ + κ⁻¹)
    (hκtilde_le : κtilde ≤ (p.α + 1) * κ)
    (hscale : 1 ≤ D * (c * κtilde - κtilde ^ 2 - 1)) :
    IsFrozenSubSolutionOn p c u (lowerBarrierRaw κ κtilde D)
      (Set.Ioi (lowerBarrierXMinus κ κtilde D)) := by
  exact lowerBarrierRaw_frozenSubSolution_of_chi_zero_of_logistic_dominance
    p hχ
    (fun x hx =>
      lowerBarrierRaw_logistic_dominance_of_D_ge_one
        p hκ hgap hD_pos hD_ge_one hc hκtilde_le hscale hx)

theorem lowerBarrierRaw_frozenSubSolution_chi_zero_of_threshold_of_D_ge_one
    (p : CMParams) {κ κtilde M D c : ℝ} {u : ℝ → ℝ}
    (hχ : p.χ = 0)
    (hκ : 0 < κ) (hκ1 : κ < 1) (hgap : κ < κtilde)
    (hrange :
      κtilde ≤ min ((1 + p.α) * κ) (min (p.m * κ + 1 / 2) 1))
    (hD_ge_one : 1 ≤ D) (hc : c = κ + κ⁻¹)
    (hD :
      subsolutionDThreshold 0 M κ κtilde p.m p.γ c < D) :
    IsFrozenSubSolutionOn p c u (lowerBarrierRaw κ κtilde D)
      (Set.Ioi (lowerBarrierXMinus κ κtilde D)) := by
  have hκtilde1 : κtilde ≤ 1 :=
    kappaTilde_le_one_of_subsolution_range hrange
  have hκtilde_le : κtilde ≤ (p.α + 1) * κ := by
    have h := kappaTilde_le_one_plus_alpha_mul_kappa_of_subsolution_range
      (alpha := p.α) (m := p.m) (κ := κ) (κtilde := κtilde) hrange
    convert h using 1
    ring
  have hden : 0 < c * κtilde - κtilde ^ 2 - 1 :=
    lowerBarrierRaw_speed_denominator_pos hκ hκ1 hgap hκtilde1 hc
  have hscale : 1 ≤ D * (c * κtilde - κtilde ^ 2 - 1) :=
    (one_lt_D_mul_speed_denominator_of_subsolutionDThreshold_lt_chi_zero
      hden hD).le
  exact lowerBarrierRaw_frozenSubSolution_chi_zero_of_D_ge_one
    p hχ hκ hκ1 hgap hκtilde1 (lt_of_lt_of_le zero_lt_one hD_ge_one)
    hD_ge_one hc hκtilde_le hscale

theorem Lemma_4_2_chi_zero_subsolutions_of_D_ge_one
    (p : CMParams) {κ κtilde M c D : ℝ} {u : ℝ → ℝ}
    (hχ : p.χ = 0)
    (hκ : 0 < κ) (hκ1 : κ < 1) (hgap : κ < κtilde)
    (hrange :
      κtilde ≤ min ((1 + p.α) * κ) (min (p.m * κ + 1 / 2) 1))
    (hD_ge_one : 1 ≤ D)
    (_hM : 1 ≤ M) (hc : c = κ + κ⁻¹)
    (hD :
      subsolutionDThreshold p.χ M κ κtilde p.m p.γ c < D)
    (hu : InWaveTrapSet κ M u) :
    IsFrozenSubSolutionOn p c u (lowerBarrierRaw κ κtilde D)
        (Set.Ioi (lowerBarrierXMinus κ κtilde D)) ∧
      ∀ d : ℝ, 0 < d → d ≤ constantSubsolutionThreshold p.χ κ κtilde D →
        IsFrozenSubSolutionOn p c u (fun _ => d) Set.univ := by
  have hD0 :
      subsolutionDThreshold 0 M κ κtilde p.m p.γ c < D := by
    simpa [hχ] using hD
  refine ⟨?_, ?_⟩
  · exact lowerBarrierRaw_frozenSubSolution_chi_zero_of_threshold_of_D_ge_one
      p hχ hκ hκ1 hgap hrange hD_ge_one hc hD0
  · intro d hd_pos hd_le
    exact constant_subsolution_frozenWaveOperator_nonneg_of_chem_nonneg
      p hd_pos hd_le hu (fun x => by simp [hχ])

theorem Lemma_4_2_chi_zero_subsolutions_of_kappaTilde_le_two_kappa
    (p : CMParams) {κ κtilde M c D : ℝ} {u : ℝ → ℝ}
    (hχ : p.χ = 0)
    (hκ : 0 < κ) (hκ1 : κ < 1) (hgap : κ < κtilde)
    (hrange :
      κtilde ≤ min ((1 + p.α) * κ) (min (p.m * κ + 1 / 2) 1))
    (hκtilde_twoκ : κtilde ≤ 2 * κ)
    (_hM : 1 ≤ M) (hc : c = κ + κ⁻¹)
    (hD :
      subsolutionDThreshold p.χ M κ κtilde p.m p.γ c < D)
    (hu : InWaveTrapSet κ M u) :
    IsFrozenSubSolutionOn p c u (lowerBarrierRaw κ κtilde D)
        (Set.Ioi (lowerBarrierXMinus κ κtilde D)) ∧
      ∀ d : ℝ, 0 < d → d ≤ constantSubsolutionThreshold p.χ κ κtilde D →
        IsFrozenSubSolutionOn p c u (fun _ => d) Set.univ := by
  have hD0 :
      subsolutionDThreshold 0 M κ κtilde p.m p.γ c < D := by
    simpa [hχ] using hD
  have hκtilde1 : κtilde ≤ 1 :=
    kappaTilde_le_one_of_subsolution_range hrange
  have hden_pos : 0 < c * κtilde - κtilde ^ 2 - 1 :=
    lowerBarrierRaw_speed_denominator_pos hκ hκ1 hgap hκtilde1 hc
  have hden_le_one : c * κtilde - κtilde ^ 2 - 1 ≤ 1 :=
    lowerBarrierRaw_speed_denominator_le_one_of_kappaTilde_le_two_kappa
      hκ hκ1 hgap hκtilde1 hκtilde_twoκ hc
  have hD_ge_one : 1 ≤ D :=
    one_le_D_of_subsolutionDThreshold_lt_chi_zero_of_den_le_one
      hden_pos hden_le_one hD0
  refine ⟨?_, ?_⟩
  · exact lowerBarrierRaw_frozenSubSolution_chi_zero_of_threshold_of_D_ge_one
      p hχ hκ hκ1 hgap hrange hD_ge_one hc hD0
  · intro d hd_pos hd_le
    exact constant_subsolution_frozenWaveOperator_nonneg_of_chem_nonneg
      p hd_pos hd_le hu (fun x => by simp [hχ])

/-- Implied by `Chemotaxis.Paper1.Lemma_4_2_chi_zero_subsolutions_of_D_ge_one`. -/
theorem Lemma_4_2_chi_zero_strengthened_direct
    (p : CMParams) (hχ : p.χ = 0) {κ κtilde M c D : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1) (hgap : κ < κtilde)
    (hrange :
      κtilde ≤ min ((1 + p.α) * κ) (min (p.m * κ + 1 / 2) 1))
    (hκtilde_twoκ : κtilde ≤ 2 * κ)
    (hM : 1 ≤ M) (hc : c = κ + κ⁻¹)
    (hD : subsolutionDThreshold p.χ M κ κtilde p.m p.γ c < D)
    {u : ℝ → ℝ} (hu : InWaveTrapSet κ M u) :
    IsFrozenSubSolutionOn p c u (lowerBarrierRaw κ κtilde D)
        (Set.Ioi (lowerBarrierXMinus κ κtilde D)) ∧
      ∀ d : ℝ, 0 < d → d ≤ constantSubsolutionThreshold p.χ κ κtilde D →
        IsFrozenSubSolutionOn p c u (fun _ => d) Set.univ := by
  exact Lemma_4_2_chi_zero_subsolutions_of_kappaTilde_le_two_kappa
    p hχ hκ hκ1 hgap hrange hκtilde_twoκ hM hc hD hu

theorem paperWaveOperator_const_subsolution_nonneg_of_chi_nonpos
    (p : CMParams) {c κ κtilde D d : ℝ} {u : ℝ → ℝ}
    (hχ : p.χ ≤ 0) (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x)
    (hd_pos : 0 < d)
    (hd_le : d ≤ constantSubsolutionThreshold p.χ κ κtilde D)
    (x : ℝ) :
    0 ≤ paperWaveOperator p c u (fun _ => d) x := by
  rw [paperWaveOperator_const_eq p hu hu_nonneg x]
  apply mul_nonneg hd_pos.le
  have hd_nonneg : 0 ≤ d := hd_pos.le
  have hd_le_inv : d ≤ 1 / (1 + |p.χ|) := by
    exact le_trans hd_le (min_le_left _ _)
  have hden_pos : 0 < 1 + |p.χ| := by positivity
  have hsmall : (1 + |p.χ|) * d ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hd_le_inv hden_pos.le
    have hleft : (1 + |p.χ|) * (1 / (1 + |p.χ|)) = 1 := by
      field_simp [ne_of_gt hden_pos]
    nlinarith
  have hd_le_one : d ≤ 1 := by
    nlinarith [abs_nonneg p.χ, hsmall]
  have hd_alpha_le :
      d ^ p.α ≤ d := by
    calc d ^ p.α ≤ d ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le_one p.hα
      _ = d := Real.rpow_one d
  have hmg_ge_one : 1 ≤ p.m + p.γ - 1 := by
    linarith [p.hm, p.hγ]
  have hd_mg_le :
      d ^ (p.m + p.γ - 1) ≤ d := by
    calc d ^ (p.m + p.γ - 1) ≤ d ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le_one hmg_ge_one
      _ = d := Real.rpow_one d
  have hcore_abs :
      0 ≤ 1 - d ^ p.α - |p.χ| * d ^ (p.m + p.γ - 1) := by
    have hchem_small :
        |p.χ| * d ^ (p.m + p.γ - 1) ≤ |p.χ| * d :=
      mul_le_mul_of_nonneg_left hd_mg_le (abs_nonneg p.χ)
    nlinarith
  have hχ_abs : -p.χ = |p.χ| := by
    rw [abs_of_nonpos hχ]
  have hcore :
      0 ≤ 1 - d ^ p.α - (-p.χ) * d ^ (p.m + p.γ - 1) := by
    simpa [hχ_abs] using hcore_abs
  have hV_nonneg : 0 ≤ frozenElliptic p u x :=
    frozenElliptic_nonneg p hu_nonneg x
  have hdm_nonneg : 0 ≤ d ^ (p.m - 1) :=
    Real.rpow_nonneg hd_nonneg _
  have hVterm :
      0 ≤ -p.χ * d ^ (p.m - 1) * frozenElliptic p u x := by
    exact mul_nonneg
      (mul_nonneg (neg_nonneg.mpr hχ) hdm_nonneg)
      hV_nonneg
  nlinarith

theorem expDecay_rpow_eq (κ m x : ℝ) :
    (expDecay κ x) ^ m = expDecay (m * κ) x := by
  unfold expDecay
  rw [← Real.exp_mul]
  congr 1; ring

theorem expDecay_rpow_hasDerivAt (κ m x : ℝ) :
    HasDerivAt (fun y => (expDecay κ y) ^ m)
      (-(m * κ) * (expDecay κ x) ^ m) x := by
  have : (fun y => (expDecay κ y) ^ m) = expDecay (m * κ) := by
    ext y; exact expDecay_rpow_eq κ m y
  rw [this, expDecay_rpow_eq κ m x]
  exact expDecay_hasDerivAt (m * κ) x

theorem chemotaxis_product_rule_exp
    (p : CMParams) {κ : ℝ} {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x) (x : ℝ)
    (hV_diff : DifferentiableAt ℝ (deriv (frozenElliptic p u)) x) :
    deriv (fun y => (expDecay κ y) ^ p.m *
        deriv (frozenElliptic p u) y) x =
      (expDecay κ x) ^ p.m *
        (-(p.m * κ) * deriv (frozenElliptic p u) x +
          frozenElliptic p u x - (u x) ^ p.γ) := by
  have hexp_deriv := expDecay_rpow_hasDerivAt κ p.m x
  have hV_deriv : HasDerivAt (deriv (frozenElliptic p u))
      (frozenElliptic p u x - (u x) ^ p.γ) x := by
    rw [← frozenElliptic_deriv_deriv_eq p hu hu_nonneg x]
    exact hV_diff.hasDerivAt
  have hprod := hexp_deriv.mul hV_deriv
  have hfun_eq :
      (fun y => (expDecay κ y) ^ p.m * deriv (frozenElliptic p u) y) =
      (fun y => (expDecay κ y) ^ p.m) * deriv (frozenElliptic p u) := by
    ext y; simp [Pi.mul_apply]
  rw [hfun_eq, hprod.deriv]
  ring

theorem frozenWaveOperator_exp_full_eq
    (p : CMParams) {c κ : ℝ} {u : ℝ → ℝ}
    (hc : 2 ≤ c) (hκ : κ = kappa c)
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x) (x : ℝ)
    (hV_diff : DifferentiableAt ℝ (deriv (frozenElliptic p u)) x) :
    frozenWaveOperator p c u (expDecay κ) x =
      -(expDecay κ x) * (expDecay κ x) ^ p.α
      - p.χ * (expDecay κ x) ^ p.m *
        (-(p.m * κ) * deriv (frozenElliptic p u) x +
          frozenElliptic p u x - (u x) ^ p.γ) := by
  rw [frozenWaveOperator_exp_eq p hc hκ hu hu_nonneg x,
    chemotaxis_product_rule_exp p hu hu_nonneg x hV_diff]
  ring

theorem setIntegral_Iic_exp_le_of_rpow_le
    {κ : ℝ} {u : ℝ → ℝ} {γ : ℝ}
    (_hκ : 0 < κ) (_hγ : 0 < γ) (hγκ : γ * κ < 1)
    (hu_exp : ∀ y, (u y) ^ γ ≤ Real.exp (-(γ * κ) * y))
    (x : ℝ)
    (hint : IntegrableOn (fun y => Real.exp (1 * y) * (u y) ^ γ) (Set.Iic x)) :
    ∫ y in Set.Iic x, Real.exp (1 * y) * (u y) ^ γ ≤
      Real.exp ((1 - γ * κ) * x) / (1 - γ * κ) := by
  have h1mgk : 0 < 1 - γ * κ := by linarith
  have hint_exp : IntegrableOn
      (fun y => Real.exp ((1 - γ * κ) * y)) (Set.Iic x) :=
    integrableOn_exp_mul_Iic h1mgk x
  calc ∫ y in Set.Iic x, Real.exp (1 * y) * (u y) ^ γ
      ≤ ∫ y in Set.Iic x, Real.exp ((1 - γ * κ) * y) := by
        apply MeasureTheory.setIntegral_mono hint hint_exp
        intro y
        calc Real.exp (1 * y) * (u y) ^ γ
            ≤ Real.exp (1 * y) * Real.exp (-(γ * κ) * y) :=
              mul_le_mul_of_nonneg_left (hu_exp y) (Real.exp_nonneg _)
          _ = Real.exp ((1 - γ * κ) * y) := by
              rw [← Real.exp_add]; congr 1; ring
    _ = Real.exp ((1 - γ * κ) * x) / (1 - γ * κ) :=
        integral_exp_mul_Iic h1mgk x

theorem setIntegral_Ioi_exp_le_of_rpow_le
    {κ : ℝ} {u : ℝ → ℝ} {γ : ℝ}
    (_hκ : 0 < κ) (_hγ : 0 < γ) (hγκ : γ * κ < 1)
    (hu_exp : ∀ y, (u y) ^ γ ≤ Real.exp (-(γ * κ) * y))
    (x : ℝ)
    (hint : IntegrableOn (fun y => Real.exp (-1 * y) * (u y) ^ γ) (Set.Ioi x)) :
    ∫ y in Set.Ioi x, Real.exp (-1 * y) * (u y) ^ γ ≤
      Real.exp (-(1 + γ * κ) * x) / (1 + γ * κ) := by
  have _ := hγκ
  have h1pgk : 0 < 1 + γ * κ := by positivity
  have hneg : -(1 + γ * κ) < 0 := by linarith
  have hint_exp : IntegrableOn
      (fun y => Real.exp (-(1 + γ * κ) * y)) (Set.Ioi x) :=
    integrableOn_exp_mul_Ioi hneg x
  calc ∫ y in Set.Ioi x, Real.exp (-1 * y) * (u y) ^ γ
      ≤ ∫ y in Set.Ioi x, Real.exp (-(1 + γ * κ) * y) := by
        apply MeasureTheory.setIntegral_mono hint hint_exp
        intro y
        calc Real.exp (-1 * y) * (u y) ^ γ
            ≤ Real.exp (-1 * y) * Real.exp (-(γ * κ) * y) :=
              mul_le_mul_of_nonneg_left (hu_exp y) (Real.exp_nonneg _)
          _ = Real.exp (-(1 + γ * κ) * y) := by
              rw [← Real.exp_add]; congr 1; ring
    _ = -Real.exp (-(1 + γ * κ) * x) / (-(1 + γ * κ)) :=
        integral_exp_mul_Ioi hneg x
    _ = Real.exp (-(1 + γ * κ) * x) / (1 + γ * κ) := by
        field_simp

theorem chemotaxis_resolvent_bound
    (p : CMParams) {κ M : ℝ} {u : ℝ → ℝ}
    (hκ : 0 < κ) (hγκ : p.γ * κ < 1) (hmκ : κ * p.m ≤ 1)
    (_hM : 1 ≤ M) (hu : InWaveTrapSet κ M u) (x : ℝ) :
    -κ * p.m * deriv (frozenElliptic p u) x +
        frozenElliptic p u x ≤
      (1 + p.m * p.γ * κ ^ 2) / (1 - p.γ ^ 2 * κ ^ 2) *
        Real.exp (-(p.γ * κ) * x) := by
  have hγ_pos : 0 < p.γ := by linarith [p.hγ]
  have hγκ_pos : 0 < p.γ * κ := mul_pos hγ_pos hκ
  have hf := fun y => (hu.nonneg y)
  have hf_rpow : ∀ y, 0 ≤ (u y) ^ p.γ := fun y => Real.rpow_nonneg (hf y) p.γ
  have hu_bdd := hu.cunif_bdd
  have hu_rpow := rpow_cunif_bdd_of_nonneg p hu_bdd hf
  have hVx := Psi_derivative_formula_general (l := 1) (mu := 1) one_pos one_pos hu_rpow x
  have hu_rpow_le_exp : ∀ y, (u y) ^ p.γ ≤ Real.exp (-(p.γ * κ) * y) := by
    intro y
    calc (u y) ^ p.γ ≤ (Real.exp (-κ * y)) ^ p.γ :=
          Real.rpow_le_rpow (hf y) (hu.le_exp y) (by linarith)
      _ = Real.exp (-(p.γ * κ) * y) := by rw [← Real.exp_mul]; congr 1; ring
  have hgk : p.γ * κ < 1 := hγκ
  have h1mgk : 0 < 1 - p.γ * κ := by linarith
  have h1pgk : 0 < 1 + p.γ * κ := by positivity
  have hmk_pos : 0 ≤ p.m * κ := mul_nonneg (by linarith [p.hm]) hκ.le
  have hmk1 : 0 < κ * p.m + 1 := by linarith [mul_pos hκ (by linarith [p.hm] : 0 < p.m)]
  -- Write V'(x) from Psi_derivative_formula_general (with √1=1, μ=1):
  -- V'(x) = -(1/2)·exp(-x)·L(x) + (1/2)·exp(x)·R(x)
  -- V(x) = (1/2)·[exp(-x)·L(x) + exp(x)·R(x)]  (kernel splitting)
  -- -κm·V' + V = (1/2)(κm+1)·exp(-x)·L + (1/2)(1-κm)·exp(x)·R
  -- Use L ≤ exp((1-γκ)x)/(1-γκ), R ≤ exp(-(1+γκ)x)/(1+γκ)
  -- Second term ≤ 0 when mκ ≥ 1, and contributes positively when mκ < 1.
  -- In both cases: total ≤ (1+mγκ²)/(1-γ²κ²) · exp(-γκx).
  set L := ∫ y in Set.Iic x, Real.exp (1 * y) * (u y) ^ p.γ
  set R := ∫ y in Set.Ioi x, Real.exp (-1 * y) * (u y) ^ p.γ
  have hL_int : IntegrableOn (fun y => Real.exp (1 * y) * (u y) ^ p.γ)
      (Set.Iic x) := by
    have hdom : IntegrableOn
        (fun y => Real.exp ((1 - p.γ * κ) * y)) (Set.Iic x) :=
      integrableOn_exp_mul_Iic h1mgk x
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        hu_rpow.1).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      rw [abs_of_nonneg
        (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (hf y) p.γ))]
      calc Real.exp (1 * y) * (u y) ^ p.γ
          ≤ Real.exp (1 * y) * Real.exp (-(p.γ * κ) * y) :=
            mul_le_mul_of_nonneg_left (hu_rpow_le_exp y) (Real.exp_nonneg _)
        _ = Real.exp ((1 - p.γ * κ) * y) := by
            rw [← Real.exp_add]
            congr 1
            ring
  have hR_int : IntegrableOn (fun y => Real.exp (-1 * y) * (u y) ^ p.γ)
      (Set.Ioi x) := by
    have hdom : IntegrableOn
        (fun y => Real.exp (-(1 + p.γ * κ) * y)) (Set.Ioi x) :=
      integrableOn_exp_mul_Ioi (by linarith : -(1 + p.γ * κ) < (0 : ℝ)) x
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        hu_rpow.1).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      rw [abs_of_nonneg
        (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (hf y) p.γ))]
      calc Real.exp (-1 * y) * (u y) ^ p.γ
          ≤ Real.exp (-1 * y) * Real.exp (-(p.γ * κ) * y) :=
            mul_le_mul_of_nonneg_left (hu_rpow_le_exp y) (Real.exp_nonneg _)
        _ = Real.exp (-(1 + p.γ * κ) * y) := by
            rw [← Real.exp_add]
            congr 1
            ring
  have hL_bound := setIntegral_Iic_exp_le_of_rpow_le hκ hγ_pos hγκ
    hu_rpow_le_exp x hL_int
  have hR_bound := setIntegral_Ioi_exp_le_of_rpow_le hκ hγ_pos hγκ
    hu_rpow_le_exp x hR_int
  -- V'(x) from Psi_derivative_formula_general:
  -- V'(x) = -(1/2)·exp(-x)·L + (1/2)·exp(x)·R
  simp only [Real.sqrt_one] at hVx
  have hV' : deriv (frozenElliptic p u) x =
      -(1 / 2) * Real.exp (-1 * x) * L + (1 / 2) * Real.exp (1 * x) * R := by
    have : (fun z => frozenElliptic p u z) =
        (fun z => Psi (fun y => (u y) ^ p.γ) 1 1 z) := rfl
    rw [show deriv (frozenElliptic p u) x =
        deriv (fun z => Psi (fun y => (u y) ^ p.γ) 1 1 z) x from
      congr_arg (fun f => deriv f x) this, hVx]
  -- V(x) = (1/2)·(exp(-x)·L + exp(x)·R) from kernel splitting
  have hV : frozenElliptic p u x =
      1 / 2 * (Real.exp (-1 * x) * L + Real.exp (1 * x) * R) := by
    exact Psi_kernel_splitting hu_rpow (fun y => hf_rpow y) x
  -- Combine: -κm·V' + V = (1/2)(κm+1)·exp(-x)·L + (1/2)(1-κm)·exp(x)·R
  have hcomb :
      -κ * p.m * deriv (frozenElliptic p u) x + frozenElliptic p u x =
        1 / 2 * (κ * p.m + 1) * (Real.exp (-1 * x) * L) +
          1 / 2 * (1 - κ * p.m) * (Real.exp (1 * x) * R) := by
    rw [hV', hV]; ring
  rw [hcomb]
  -- Apply bounds and coefficient algebra
  have hcoeff :
      (κ * p.m + 1) * (1 + p.γ * κ) + (1 - κ * p.m) * (1 - p.γ * κ) =
        2 * (1 + p.m * p.γ * κ ^ 2) := by ring
  have hden : (1 - p.γ * κ) * (1 + p.γ * κ) = 1 - p.γ ^ 2 * κ ^ 2 := by ring
  have hden_pos : 0 < 1 - p.γ ^ 2 * κ ^ 2 := by nlinarith [sq_nonneg (p.γ * κ - 1)]
  have hexp_combine_L :
      Real.exp (-1 * x) * (Real.exp ((1 - p.γ * κ) * x) / (1 - p.γ * κ)) =
        Real.exp (-(p.γ * κ) * x) / (1 - p.γ * κ) := by
    field_simp [ne_of_gt h1mgk]
    rw [← Real.exp_add]; congr 1; ring
  have hexp_combine_R :
      Real.exp (1 * x) * (Real.exp (-(1 + p.γ * κ) * x) / (1 + p.γ * κ)) =
        Real.exp (-(p.γ * κ) * x) / (1 + p.γ * κ) := by
    field_simp [ne_of_gt h1pgk]
    rw [← Real.exp_add]; congr 1; ring
  -- The LHS after rewriting equals:
  -- (1/2)(κm+1)·exp(-x)·L + (1/2)(1-κm)·exp(x)·R
  -- Bound L and R, simplify exp products, combine coefficients.
  have hL_nonneg : 0 ≤ L := by
    apply MeasureTheory.setIntegral_nonneg measurableSet_Iic
    intro y _; exact mul_nonneg (Real.exp_nonneg _) (hf_rpow y)
  have hR_nonneg : 0 ≤ R := by
    apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    intro y _; exact mul_nonneg (Real.exp_nonneg _) (hf_rpow y)
  have hexp_nonneg : 0 ≤ Real.exp (-(p.γ * κ) * x) := Real.exp_nonneg _
  -- First term bound
  have hterm1 :
      1 / 2 * (κ * p.m + 1) * (Real.exp (-1 * x) * L) ≤
        1 / 2 * (κ * p.m + 1) / (1 - p.γ * κ) * Real.exp (-(p.γ * κ) * x) := by
    have h1 : 0 ≤ 1 / 2 * (κ * p.m + 1) := by positivity
    calc 1 / 2 * (κ * p.m + 1) * (Real.exp (-1 * x) * L)
        ≤ 1 / 2 * (κ * p.m + 1) *
            (Real.exp (-1 * x) * (Real.exp ((1 - p.γ * κ) * x) / (1 - p.γ * κ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hL_bound (Real.exp_nonneg _)) h1
      _ = 1 / 2 * (κ * p.m + 1) *
            (Real.exp (-(p.γ * κ) * x) / (1 - p.γ * κ)) := by
          rw [hexp_combine_L]
      _ = _ := by ring
  -- Second term bound
  have hterm2_bound :
      Real.exp (1 * x) * R ≤ Real.exp (-(p.γ * κ) * x) / (1 + p.γ * κ) := by
    calc Real.exp (1 * x) * R
        ≤ Real.exp (1 * x) * (Real.exp (-(1 + p.γ * κ) * x) / (1 + p.γ * κ)) :=
          mul_le_mul_of_nonneg_left hR_bound (Real.exp_nonneg _)
      _ = _ := hexp_combine_R
  -- Both terms contribute positively (using hmκ : κ * p.m ≤ 1)
  have h2 : (0 : ℝ) ≤ 1 / 2 * (1 - κ * p.m) := by linarith
  have hterm2 :
      1 / 2 * (1 - κ * p.m) * (Real.exp (1 * x) * R) ≤
        1 / 2 * (1 - κ * p.m) / (1 + p.γ * κ) *
          Real.exp (-(p.γ * κ) * x) := by
    calc 1 / 2 * (1 - κ * p.m) * (Real.exp (1 * x) * R)
        ≤ 1 / 2 * (1 - κ * p.m) *
            (Real.exp (-(p.γ * κ) * x) / (1 + p.γ * κ)) :=
          mul_le_mul_of_nonneg_left hterm2_bound h2
      _ = _ := by ring
  have htotal := add_le_add hterm1 hterm2
  -- Show the bound sum = target
  suffices hbound_eq :
      1 / 2 * (κ * p.m + 1) / (1 - p.γ * κ) * Real.exp (-(p.γ * κ) * x) +
        1 / 2 * (1 - κ * p.m) / (1 + p.γ * κ) * Real.exp (-(p.γ * κ) * x) =
        (1 + p.m * p.γ * κ ^ 2) / (1 - p.γ ^ 2 * κ ^ 2) *
          Real.exp (-(p.γ * κ) * x) by
    linarith
  -- Factor out exp(-γκx), use coefficient identity
  have hfact : ∀ a b : ℝ,
      a * Real.exp (-(p.γ * κ) * x) + b * Real.exp (-(p.γ * κ) * x) =
        (a + b) * Real.exp (-(p.γ * κ) * x) := by intros; ring
  rw [hfact]
  congr 1
  rw [← hden]
  rw [div_add_div _ _ (ne_of_gt h1mgk) (ne_of_gt h1pgk)]
  congr 1
  nlinarith [hcoeff]

theorem frozenWaveOperator_exp_nonpos_of_chi_nonpos_of_resolvent_bound
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hc : 2 ≤ c) (hκ_eq : κ = kappa c)
    (hκ : 0 < κ) (hγκ : p.γ * κ < 1) (hmκ : κ * p.m ≤ 1)
    (hχ : p.χ ≤ 0) (hM : 1 ≤ M) (hu : InWaveTrapSet κ M u) (x : ℝ)
    (hV_diff : DifferentiableAt ℝ (deriv (frozenElliptic p u)) x)
    (hgap :
      -p.χ * (expDecay κ x) ^ p.m *
          (((1 + p.m * p.γ * κ ^ 2) / (1 - p.γ ^ 2 * κ ^ 2)) *
            (expDecay κ x) ^ p.γ - (u x) ^ p.γ) ≤
        expDecay κ x * (expDecay κ x) ^ p.α) :
    frozenWaveOperator p c u (expDecay κ) x ≤ 0 := by
  let E := expDecay κ x
  let V := frozenElliptic p u x
  let Vx := deriv (frozenElliptic p u) x
  let C := (1 + p.m * p.γ * κ ^ 2) / (1 - p.γ ^ 2 * κ ^ 2)
  have hE_pos : 0 < E := by
    dsimp [E]
    exact expDecay_pos κ x
  have hE_nonneg : 0 ≤ E := hE_pos.le
  have hEgamma :
      Real.exp (-(p.γ * κ) * x) = E ^ p.γ := by
    dsimp [E]
    rw [expDecay_rpow_eq κ p.γ x]
    unfold expDecay
    congr 1
    ring
  have hres :
      -(p.m * κ) * Vx + V ≤ C * E ^ p.γ := by
    dsimp [V, Vx, C]
    have h := chemotaxis_resolvent_bound p hκ hγκ hmκ hM hu x
    rw [hEgamma] at h
    convert h using 1; ring
  have hbracket :
      -(p.m * κ) * Vx + V - (u x) ^ p.γ ≤ C * E ^ p.γ - (u x) ^ p.γ := by
    linarith
  have hcoef_nonneg : 0 ≤ -p.χ * E ^ p.m := by
    exact mul_nonneg (neg_nonneg.mpr hχ)
      (Real.rpow_nonneg hE_nonneg p.m)
  have hchem_le :
      -p.χ * E ^ p.m *
          (-(p.m * κ) * Vx + V - (u x) ^ p.γ) ≤
        -p.χ * E ^ p.m * (C * E ^ p.γ - (u x) ^ p.γ) :=
    mul_le_mul_of_nonneg_left hbracket hcoef_nonneg
  rw [frozenWaveOperator_exp_full_eq p hc hκ_eq hu.cunif_bdd hu.nonneg x hV_diff]
  dsimp [E, V, Vx, C] at hchem_le hgap
  linarith

theorem frozenWaveOperator_exp_nonpos_of_chi_nonpos
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hc : 2 ≤ c) (hκ_eq : κ = kappa c)
    (hχ : p.χ ≤ 0) (hα : p.α ≤ p.m + p.γ - 1)
    (hκ : 0 < κ) (hγκ : p.γ * κ < 1) (hmκ : κ * p.m ≤ 1)
    (hM : 1 ≤ M)
    (hMbound :
      |p.χ| * ((1 + p.m * p.γ * κ ^ 2) / (1 - p.γ ^ 2 * κ ^ 2)) *
        M ^ (p.m + p.γ - p.α - 1) ≤ 1)
    (hu : InWaveTrapSet κ M u) {x : ℝ}
    (hx : expDecay κ x < M)
    (hV_diff : DifferentiableAt ℝ (deriv (frozenElliptic p u)) x) :
    frozenWaveOperator p c u (expDecay κ) x ≤ 0 := by
  apply frozenWaveOperator_exp_nonpos_of_chi_nonpos_of_resolvent_bound
    p hc hκ_eq hκ hγκ hmκ hχ hM hu x hV_diff
  let E := expDecay κ x
  let C := (1 + p.m * p.γ * κ ^ 2) / (1 - p.γ ^ 2 * κ ^ 2)
  let δ := p.m + p.γ - p.α - 1
  have hE_pos : 0 < E := expDecay_pos κ x
  have hE_nonneg : 0 ≤ E := hE_pos.le
  have hδ_nonneg : 0 ≤ δ := by
    dsimp [δ]
    linarith
  have hEδ_le_Mδ : E ^ δ ≤ M ^ δ :=
    Real.rpow_le_rpow hE_nonneg hx.le hδ_nonneg
  have hden_pos : 0 < 1 - p.γ ^ 2 * κ ^ 2 := by
    have hγ_pos : 0 < p.γ := by linarith [p.hγ]
    have hγκ_pos : 0 < p.γ * κ := mul_pos hγ_pos hκ
    have hsq : (p.γ * κ) ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one]
      rw [abs_of_pos hγκ_pos]
      exact hγκ
    nlinarith
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg
      (by
        have hm_nonneg : 0 ≤ p.m := by linarith [p.hm]
        have hγ_nonneg : 0 ≤ p.γ := by linarith [p.hγ]
        have hκsq_nonneg : 0 ≤ κ ^ 2 := sq_nonneg κ
        have hterm : 0 ≤ p.m * p.γ * κ ^ 2 :=
          mul_nonneg (mul_nonneg hm_nonneg hγ_nonneg) hκsq_nonneg
        linarith)
      hden_pos.le
  have hcoef_nonneg : 0 ≤ |p.χ| * C := mul_nonneg (abs_nonneg p.χ) hC_nonneg
  have hcoef_Eδ : |p.χ| * C * E ^ δ ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hEδ_le_Mδ hcoef_nonneg
    have hMbound' : |p.χ| * C * M ^ δ ≤ 1 := by
      dsimp [C, δ]
      exact hMbound
    exact le_trans (by simpa [mul_assoc] using hmul) hMbound'
  have hpow_split :
      E ^ p.m * E ^ p.γ = E ^ (p.α + 1) * E ^ δ := by
    dsimp [δ]
    rw [← Real.rpow_add hE_pos, ← Real.rpow_add hE_pos]
    congr 1
    ring
  have hE_pow :
      E * E ^ p.α = E ^ (p.α + 1) := by
    have : E = E ^ (1 : ℝ) := (Real.rpow_one E).symm
    nth_rw 1 [this]
    rw [← Real.rpow_add hE_pos]
    congr 1
    ring
  have hminus_chi : -p.χ = |p.χ| := by
    rw [abs_of_nonpos hχ]
  have hright_nonneg : 0 ≤ E * E ^ p.α :=
    mul_nonneg hE_nonneg (Real.rpow_nonneg hE_nonneg p.α)
  calc
    -p.χ * E ^ p.m * (C * E ^ p.γ - (u x) ^ p.γ)
        ≤ -p.χ * E ^ p.m * (C * E ^ p.γ) := by
          have hcoef : 0 ≤ -p.χ * E ^ p.m :=
            mul_nonneg (neg_nonneg.mpr hχ)
              (Real.rpow_nonneg hE_nonneg p.m)
          have hsource_nonneg : 0 ≤ (u x) ^ p.γ :=
            Real.rpow_nonneg (hu.nonneg x) p.γ
          exact mul_le_mul_of_nonneg_left (by linarith) hcoef
      _ = (|p.χ| * C * E ^ δ) * (E * E ^ p.α) := by
            rw [hminus_chi, hE_pow]
            calc
              |p.χ| * E ^ p.m * (C * E ^ p.γ)
                  = |p.χ| * C * (E ^ p.m * E ^ p.γ) := by ring
              _ = |p.χ| * C * (E ^ (p.α + 1) * E ^ δ) := by
                  rw [hpow_split]
              _ = (|p.χ| * C * E ^ δ) * E ^ (p.α + 1) := by ring_nf
      _ ≤ 1 * (E * E ^ p.α) :=
          mul_le_mul_of_nonneg_right hcoef_Eδ hright_nonneg
      _ = E * E ^ p.α := by ring

theorem frozenWaveOperator_exp_nonpos_of_chi_nonneg
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hc : 2 ≤ c) (hκ_eq : κ = kappa c)
    (hχ_nonneg : 0 ≤ p.χ) (hχ_le_one : p.χ ≤ 1)
    (hα : p.α = p.m + p.γ - 1)
    (hκ_nonneg : 0 ≤ κ) (hmκ : p.m * κ ≤ 1)
    (hu : InWaveTrapSet κ M u) {x : ℝ}
    (hV_diff : DifferentiableAt ℝ (deriv (frozenElliptic p u)) x) :
    frozenWaveOperator p c u (expDecay κ) x ≤ 0 := by
  let E := expDecay κ x
  let V := frozenElliptic p u x
  let Vx := deriv (frozenElliptic p u) x
  have hE_pos : 0 < E := expDecay_pos κ x
  have hE_nonneg : 0 ≤ E := hE_pos.le
  have hV_nonneg : 0 ≤ V := by
    dsimp [V]
    exact frozenElliptic_nonneg p hu.nonneg x
  have hVx_abs : |Vx| ≤ V := by
    dsimp [V, Vx]
    exact frozenElliptic_deriv_abs_le p hu.cunif_bdd hu.nonneg x
  have hVx_le : Vx ≤ V := le_trans (le_abs_self _) hVx_abs
  have hmk_nonneg : 0 ≤ p.m * κ :=
    mul_nonneg (le_trans zero_le_one p.hm) hκ_nonneg
  have hneg_term_lower :
      -(p.m * κ) * V ≤ -(p.m * κ) * Vx := by
    exact mul_le_mul_of_nonpos_left hVx_le (neg_nonpos.mpr hmk_nonneg)
  have hbracket_lower :
      -(p.m * κ) * Vx + V - (u x) ^ p.γ ≥ -((u x) ^ p.γ) := by
    have hnonneg_part : 0 ≤ (1 - p.m * κ) * V :=
      mul_nonneg (sub_nonneg.mpr hmκ) hV_nonneg
    nlinarith
  have hcoef_nonpos : -p.χ * E ^ p.m ≤ 0 := by
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hχ_nonneg)
      (Real.rpow_nonneg hE_nonneg p.m)
  have hchem_le_source :
      -p.χ * E ^ p.m *
          (-(p.m * κ) * Vx + V - (u x) ^ p.γ) ≤
          p.χ * E ^ p.m * (u x) ^ p.γ := by
      have hmul :=
        mul_le_mul_of_nonpos_left hbracket_lower hcoef_nonpos
      calc
        -p.χ * E ^ p.m *
            (-(p.m * κ) * Vx + V - (u x) ^ p.γ)
            ≤ -p.χ * E ^ p.m * (-(u x) ^ p.γ) := hmul
        _ = p.χ * E ^ p.m * (u x) ^ p.γ := by ring
  have huγ_le_Eγ : (u x) ^ p.γ ≤ E ^ p.γ := by
    dsimp [E, expDecay]
    simpa [neg_mul] using hu.rpow_le_exp (le_trans zero_le_one p.hγ) x
  have hcoef_source_nonneg : 0 ≤ p.χ * E ^ p.m :=
    mul_nonneg hχ_nonneg (Real.rpow_nonneg hE_nonneg p.m)
  have hchem_le_E :
      -p.χ * E ^ p.m *
          (-(p.m * κ) * Vx + V - (u x) ^ p.γ) ≤
        p.χ * E ^ p.m * E ^ p.γ := by
    exact le_trans hchem_le_source
      (mul_le_mul_of_nonneg_left huγ_le_Eγ hcoef_source_nonneg)
  have hpow_mγ :
      E ^ p.m * E ^ p.γ = E ^ (p.α + 1) := by
    rw [← Real.rpow_add hE_pos, hα]
    congr 1
    ring
  have hE_pow :
      E * E ^ p.α = E ^ (p.α + 1) := by
    have hE_one : E = E ^ (1 : ℝ) := (Real.rpow_one E).symm
    nth_rw 1 [hE_one]
    rw [← Real.rpow_add hE_pos]
    congr 1
    ring
  have hchem_le_logistic :
      -p.χ * E ^ p.m *
          (-(p.m * κ) * Vx + V - (u x) ^ p.γ) ≤
        E * E ^ p.α := by
    calc
          -p.χ * E ^ p.m *
              (-(p.m * κ) * Vx + V - (u x) ^ p.γ)
              ≤ p.χ * E ^ p.m * E ^ p.γ := hchem_le_E
          _ = p.χ * (E ^ p.m * E ^ p.γ) := by ring
          _ = p.χ * E ^ (p.α + 1) := by rw [hpow_mγ]
          _ ≤ 1 * E ^ (p.α + 1) :=
              mul_le_mul_of_nonneg_right hχ_le_one
                (Real.rpow_nonneg hE_nonneg (p.α + 1))
          _ = E * E ^ p.α := by rw [hE_pow]; ring
  rw [frozenWaveOperator_exp_full_eq p hc hκ_eq hu.cunif_bdd hu.nonneg x hV_diff]
  dsimp [E, V, Vx] at hchem_le_logistic
  linarith

theorem frozenWaveOperator_upperBarrier_exp_region_eq
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    {x : ℝ} (hx : expDecay κ x < M) :
    frozenWaveOperator p c u (upperBarrier κ M) x =
      frozenWaveOperator p c u (expDecay κ) x := by
  have hx' : Real.exp (-κ * x) < M := by
    simpa [expDecay] using hx
  have hW : upperBarrier κ M =ᶠ[𝓝 x] expDecay κ :=
    upperBarrier_eventuallyEq_exp_of_lt hx'
  have hW_deriv :
      deriv (upperBarrier κ M) x = deriv (expDecay κ) x :=
    Filter.EventuallyEq.deriv_eq hW
  have hW_two :
      iteratedDeriv 2 (upperBarrier κ M) x = iteratedDeriv 2 (expDecay κ) x := by
    rw [upperBarrier_iteratedDeriv_two_eq_exp_of_lt hx']
    exact (expDecay_iteratedDeriv_two κ x).symm
  have hW_x : upperBarrier κ M x = expDecay κ x := by
    rw [upperBarrier_eq_exp_of_exp_le (le_of_lt hx')]
    simp [expDecay]
  have hWpow :
      (fun y => (upperBarrier κ M y) ^ p.m *
          deriv (frozenElliptic p u) y) =ᶠ[𝓝 x]
        fun y => (expDecay κ y) ^ p.m *
          deriv (frozenElliptic p u) y := by
    filter_upwards [hW] with y hy
    rw [hy]
  have hchem :
      deriv
          (fun y => (upperBarrier κ M y) ^ p.m *
            deriv (frozenElliptic p u) y) x =
        deriv
          (fun y => (expDecay κ y) ^ p.m *
            deriv (frozenElliptic p u) y) x :=
    Filter.EventuallyEq.deriv_eq hWpow
  unfold frozenWaveOperator
  rw [hW_two, hW_deriv, hchem, hW_x]

theorem frozenWaveOperator_upperBarrier_exp_region_nonpos_of_chi_nonpos
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hc : 2 ≤ c) (hκ_eq : κ = kappa c)
    (hχ : p.χ ≤ 0) (hα : p.α ≤ p.m + p.γ - 1)
    (hκ : 0 < κ) (hγκ : p.γ * κ < 1) (hmκ : κ * p.m ≤ 1)
    (hM : 1 ≤ M)
    (hMbound :
      |p.χ| * ((1 + p.m * p.γ * κ ^ 2) / (1 - p.γ ^ 2 * κ ^ 2)) *
        M ^ (p.m + p.γ - p.α - 1) ≤ 1)
    (hu : InWaveTrapSet κ M u) {x : ℝ}
    (hx : expDecay κ x < M)
    (hV_diff : DifferentiableAt ℝ (deriv (frozenElliptic p u)) x) :
    frozenWaveOperator p c u (upperBarrier κ M) x ≤ 0 := by
  rw [frozenWaveOperator_upperBarrier_exp_region_eq p hx]
  exact frozenWaveOperator_exp_nonpos_of_chi_nonpos p hc hκ_eq hχ hα hκ hγκ
    hmκ hM hMbound hu hx hV_diff

theorem frozenWaveOperator_upperBarrier_exp_region_nonpos_of_chi_nonneg
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hc : 2 ≤ c) (hκ_eq : κ = kappa c)
    (hχ_nonneg : 0 ≤ p.χ) (hχ : p.χ < chiStar p)
    (hα : p.α = p.m + p.γ - 1)
    (hκ_nonneg : 0 ≤ κ) (hmκ : p.m * κ ≤ 1)
    {x : ℝ} (hx : expDecay κ x < M)
    (hu : InWaveTrapSet κ M u)
    (hV_diff : DifferentiableAt ℝ (deriv (frozenElliptic p u)) x) :
    frozenWaveOperator p c u (upperBarrier κ M) x ≤ 0 := by
  rw [frozenWaveOperator_upperBarrier_exp_region_eq p hx]
  exact frozenWaveOperator_exp_nonpos_of_chi_nonneg p hc hκ_eq hχ_nonneg
    (le_trans hχ.le (chiStar_le_one p)) hα hκ_nonneg hmκ hu hV_diff

theorem paperWaveOperator_exp_region_hdom_of_resolvent_bound
    (p : CMParams) {κ M : ℝ} {u : ℝ → ℝ}
    (hκ : 0 < κ) (hγκ : p.γ * κ < 1) (hmκ : κ * p.m ≤ 1)
    (hχ : p.χ ≤ 0) (hM : 1 ≤ M) (hu : InWaveTrapSet κ M u) (x : ℝ)
    (hgap :
      -p.χ * (expDecay κ x) ^ p.m *
          (((1 + p.m * p.γ * κ ^ 2) / (1 - p.γ ^ 2 * κ ^ 2)) *
            (expDecay κ x) ^ p.γ - (expDecay κ x) ^ p.γ) ≤
        expDecay κ x * (expDecay κ x) ^ p.α) :
    - p.χ * p.m * (expDecay κ x) ^ (p.m - 1) *
          deriv (frozenElliptic p u) x * (-κ * expDecay κ x)
        + expDecay κ x *
          (-p.χ * (expDecay κ x) ^ (p.m - 1) *
            frozenElliptic p u x
          + p.χ * (expDecay κ x) ^ (p.m + p.γ - 1)) ≤
        expDecay κ x * (expDecay κ x) ^ p.α := by
  let E := expDecay κ x
  let V := frozenElliptic p u x
  let Vx := deriv (frozenElliptic p u) x
  let C := (1 + p.m * p.γ * κ ^ 2) / (1 - p.γ ^ 2 * κ ^ 2)
  have hE_pos : 0 < E := by
    dsimp [E]
    exact expDecay_pos κ x
  have hE_nonneg : 0 ≤ E := hE_pos.le
  have hEgamma :
      Real.exp (-(p.γ * κ) * x) = E ^ p.γ := by
    dsimp [E]
    rw [expDecay_rpow_eq κ p.γ x]
    unfold expDecay
    congr 1
    ring
  have hres :
      -(κ * p.m) * Vx + V ≤ C * E ^ p.γ := by
    dsimp [V, Vx, C]
    have h := chemotaxis_resolvent_bound p hκ hγκ hmκ hM hu x
    rw [hEgamma] at h
    convert h using 1; ring
  have hbracket :
      -(κ * p.m) * Vx + V - E ^ p.γ ≤ C * E ^ p.γ - E ^ p.γ := by
    linarith
  have hcoef_nonneg : 0 ≤ -p.χ * E ^ p.m := by
    exact mul_nonneg (neg_nonneg.mpr hχ)
      (Real.rpow_nonneg hE_nonneg p.m)
  have hchem_le :
      -p.χ * E ^ p.m * (-(κ * p.m) * Vx + V - E ^ p.γ) ≤
        -p.χ * E ^ p.m * (C * E ^ p.γ - E ^ p.γ) :=
    mul_le_mul_of_nonneg_left hbracket hcoef_nonneg
  have hpow_m : E ^ (p.m - 1) * E = E ^ p.m := by
    calc
      E ^ (p.m - 1) * E = E ^ (p.m - 1) * E ^ (1 : ℝ) := by
        rw [Real.rpow_one E]
      _ = E ^ ((p.m - 1) + 1) := by
        rw [Real.rpow_add hE_pos]
      _ = E ^ p.m := by
        congr 1
        ring
  have hpow_mγ : E * E ^ (p.m + p.γ - 1) = E ^ p.m * E ^ p.γ := by
    calc
      E * E ^ (p.m + p.γ - 1) =
          E ^ (1 : ℝ) * E ^ (p.m + p.γ - 1) := by
        rw [Real.rpow_one E]
      _ = E ^ (1 + (p.m + p.γ - 1)) := by
        rw [Real.rpow_add hE_pos]
      _ = E ^ (p.m + p.γ) := by
        congr 1
        ring
      _ = E ^ p.m * E ^ p.γ := by
        rw [← Real.rpow_add hE_pos]
  have hrewrite :
      - p.χ * p.m * E ^ (p.m - 1) * Vx * (-κ * E)
        + E * (-p.χ * E ^ (p.m - 1) * V + p.χ * E ^ (p.m + p.γ - 1)) =
      -p.χ * E ^ p.m * (-(κ * p.m) * Vx + V - E ^ p.γ) := by
    calc
      - p.χ * p.m * E ^ (p.m - 1) * Vx * (-κ * E)
          + E * (-p.χ * E ^ (p.m - 1) * V + p.χ * E ^ (p.m + p.γ - 1))
          =
        - p.χ * p.m * (E ^ (p.m - 1) * E) * Vx * (-κ)
          + (-p.χ * (E ^ (p.m - 1) * E) * V
            + p.χ * (E * E ^ (p.m + p.γ - 1))) := by
            ring
      _ = -p.χ * p.m * E ^ p.m * Vx * (-κ)
          + (-p.χ * E ^ p.m * V + p.χ * (E ^ p.m * E ^ p.γ)) := by
            rw [hpow_m, hpow_mγ]
      _ = -p.χ * E ^ p.m * (-(κ * p.m) * Vx + V - E ^ p.γ) := by
            ring
  dsimp [E, V, Vx, C] at hrewrite hchem_le hgap
  rw [hrewrite]
  exact le_trans hchem_le hgap

theorem paperWaveOperator_exp_nonpos_of_chi_nonpos
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hχ : p.χ ≤ 0) (hα : p.α ≤ p.m + p.γ - 1)
    (hκ : 0 < κ) (hκ1 : κ < 1) (hγκ : p.γ * κ < 1) (hmκ : κ * p.m ≤ 1)
    (hM : 1 ≤ M)
    (hMbound : |p.χ| * (1 + p.m * p.γ * κ ^ 2) /
        (1 - p.γ ^ 2 * κ ^ 2) *
        M ^ (p.m + p.γ - p.α - 1) ≤
        1 + |p.χ| * M ^ (p.m + p.γ - p.α - 1))
    (hu : InWaveTrapSet κ M u)
    {x : ℝ} (hx : Real.exp (-κ * x) < M)
    (hc : c = κ + κ⁻¹) :
    paperWaveOperator p c u (upperBarrier κ M) x ≤ 0 := by
  apply paperWaveOperator_upperBarrier_exp_region_nonpos_of_dominance p
    (ne_of_gt hκ) hc hx
  -- Use the bridge theorem
  apply paperWaveOperator_exp_region_hdom_of_resolvent_bound p hκ hγκ hmκ hχ hM hu x
  -- hgap: paper equation (4.6)
  -- Goal: -χ · E^m · ((C-1)·E^γ) ≤ E · E^α
  -- i.e., |χ|·(C-1)·E^{m+γ} ≤ E^{α+1}
  set E := expDecay κ x
  set C := (1 + p.m * p.γ * κ ^ 2) / (1 - p.γ ^ 2 * κ ^ 2)
  set δ := p.m + p.γ - p.α - 1
  have hE_pos : 0 < E := expDecay_pos κ x
  have hE_lt_M : E < M := by simpa [E, expDecay] using hx
  have hα_le : p.α ≤ p.m + p.γ - 1 := hα
  -- Factor E^{m+γ} = E^{α+1} · E^{m+γ-α-1}
  have hexp_split :
      E ^ p.m * E ^ p.γ = E ^ (p.α + 1) * E ^ (p.m + p.γ - p.α - 1) := by
    rw [← Real.rpow_add hE_pos, ← Real.rpow_add hE_pos]
    congr 1; ring
  -- E^{m+γ-α-1} ≤ M^{m+γ-α-1} since E < M and exponent ≥ 0
  have hexp_le : 0 ≤ p.m + p.γ - p.α - 1 := by linarith
  have hE_rpow_le :
      E ^ (p.m + p.γ - p.α - 1) ≤ M ^ (p.m + p.γ - p.α - 1) :=
    Real.rpow_le_rpow hE_pos.le hE_lt_M.le hexp_le
  -- E · E^α = E^{α+1}
  have hE_pow :
      E * E ^ p.α = E ^ (p.α + 1) := by
    have : E = E ^ (1 : ℝ) := (Real.rpow_one E).symm
    nth_rw 1 [this]
    rw [← Real.rpow_add hE_pos]; congr 1; ring
  have hγ_pos : 0 < p.γ := by linarith [p.hγ]
  have hγκ_pos : 0 < p.γ * κ := mul_pos hγ_pos hκ
  have hden_pos : 0 < 1 - p.γ ^ 2 * κ ^ 2 := by
    have hsq : (p.γ * κ) ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one]
      rw [abs_of_pos hγκ_pos]
      exact hγκ
    nlinarith
  have hC_ge_one : 1 ≤ C := by
    dsimp [C]
    rw [le_div_iff₀ hden_pos]
    have hm_nonneg : 0 ≤ p.m := by linarith [p.hm]
    have hγ_nonneg : 0 ≤ p.γ := by linarith [p.hγ]
    have hk2_nonneg : 0 ≤ κ ^ 2 := sq_nonneg κ
    have hterm1 : 0 ≤ p.m * p.γ * κ ^ 2 :=
      mul_nonneg (mul_nonneg hm_nonneg hγ_nonneg) hk2_nonneg
    have hterm2 : 0 ≤ p.γ ^ 2 * κ ^ 2 :=
      mul_nonneg (sq_nonneg p.γ) hk2_nonneg
    nlinarith
  have hcoef_nonneg : 0 ≤ |p.χ| * (C - 1) := by
    exact mul_nonneg (abs_nonneg p.χ) (sub_nonneg.mpr hC_ge_one)
  have hMboundC :
      |p.χ| * C * M ^ δ ≤ 1 + |p.χ| * M ^ δ := by
    have heq :
        |p.χ| * C * M ^ δ =
          |p.χ| * (1 + p.m * p.γ * κ ^ 2) /
            (1 - p.γ ^ 2 * κ ^ 2) * M ^ δ := by
      dsimp [C]
      ring
    rw [heq]
    exact hMbound
  have hcoef_M : |p.χ| * (C - 1) * M ^ δ ≤ 1 := by
    nlinarith
  have hE_rpow_le_delta : E ^ δ ≤ M ^ δ := by
    simpa [δ] using hE_rpow_le
  have hcoef_E : |p.χ| * (C - 1) * E ^ δ ≤ 1 := by
    exact le_trans
      (mul_le_mul_of_nonneg_left hE_rpow_le_delta hcoef_nonneg) hcoef_M
  have hminus_chi : -p.χ = |p.χ| := by
    rw [abs_of_nonpos hχ]
  have hright_nonneg : 0 ≤ E * E ^ p.α := by
    exact mul_nonneg hE_pos.le (Real.rpow_nonneg hE_pos.le p.α)
  calc
    -p.χ * E ^ p.m * (C * E ^ p.γ - E ^ p.γ)
        = (|p.χ| * (C - 1) * E ^ δ) * (E * E ^ p.α) := by
          rw [hminus_chi, hE_pow]
          calc
            |p.χ| * E ^ p.m * (C * E ^ p.γ - E ^ p.γ)
                = |p.χ| * (C - 1) * (E ^ p.m * E ^ p.γ) := by ring
            _ = |p.χ| * (C - 1) *
                  (E ^ (p.α + 1) * E ^ (p.m + p.γ - p.α - 1)) := by
                rw [hexp_split]
            _ = |p.χ| * (C - 1) * (E ^ (p.α + 1) * E ^ δ) := by
                simp [δ]
            _ = (|p.χ| * (C - 1) * E ^ δ) * E ^ (p.α + 1) := by ring
    _ ≤ 1 * (E * E ^ p.α) :=
        mul_le_mul_of_nonneg_right hcoef_E hright_nonneg
    _ = E * E ^ p.α := by ring

theorem Lemma_4_1_neg_holds_away_from_interface
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hχ : p.χ ≤ 0) (hα : p.α ≤ p.m + p.γ - 1)
    (hκ : 0 < κ) (hκ1 : κ < 1) (hγκ : p.γ * κ < 1) (hmκ : κ * p.m ≤ 1)
    (hM : 1 ≤ M)
    (hMbound : |p.χ| * (1 + p.m * p.γ * κ ^ 2) /
        (1 - p.γ ^ 2 * κ ^ 2) *
        M ^ (p.m + p.γ - p.α - 1) ≤
        1 + |p.χ| * M ^ (p.m + p.γ - p.α - 1))
    (hu : InWaveTrapSet κ M u)
    (hc : c = κ + κ⁻¹) :
    ∀ x, Real.exp (-κ * x) ≠ M →
      paperWaveOperator p c u (upperBarrier κ M) x ≤ 0 := by
  intro x hneq
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · exact paperWaveOperator_exp_nonpos_of_chi_nonpos p hχ hα hκ hκ1 hγκ hmκ
      hM hMbound hu hlt hc
  · exact paperWaveOperator_upperBarrier_const_region_nonpos_neg p hχ hα hκ hM hu hgt

theorem Lemma_4_1_pos_frozen_holds_away_from_interface_at_kappa
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c = κ + κ⁻¹)
    (hχ_nonneg : 0 ≤ p.χ) (hχ : p.χ < chiStar p)
    (hα : p.α = p.m + p.γ - 1)
    (hmκ : p.m * κ ≤ 1)
    (hM : 1 ≤ M)
    (hMchi : (1 / (1 - p.χ)) ^ (1 / p.α) ≤ M)
    (hu : InWaveTrapSet κ M u) :
    ∀ x, Real.exp (-κ * x) ≠ M →
      frozenWaveOperator p c u (upperBarrier κ M) x ≤ 0 := by
  intro x hneq
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · have hx : expDecay κ x < M := by
      simpa [expDecay] using hlt
    have hc_two : 2 ≤ c :=
      (two_lt_of_pos_lt_one_kappa_speed hκ hκ1 hc).le
    have hκ_eq : κ = kappa c :=
      (kappa_eq_of_pos_lt_one_kappa_speed hκ hκ1 hc).symm
    exact frozenWaveOperator_upperBarrier_exp_region_nonpos_of_chi_nonneg
      p hc_two hκ_eq hχ_nonneg hχ hα hκ.le hmκ hx hu
      (frozenElliptic_deriv_differentiableAt p hu.cunif_bdd hu.nonneg x)
  · exact frozenWaveOperator_upperBarrier_const_region_nonpos_pos
      p hχ_nonneg hχ hα hM hMchi hu hgt

theorem Lemma_4_1_neg_frozen_holds_away_from_interface_of_plateau_source_bound
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hχ : p.χ ≤ 0) (hα : p.α ≤ p.m + p.γ - 1)
    (hκ : 0 < κ) (hκ1 : κ < 1) (hγκ : p.γ * κ < 1) (hmκ : κ * p.m ≤ 1)
    (hM : 1 ≤ M)
    (hMbound :
      |p.χ| * ((1 + p.m * p.γ * κ ^ 2) / (1 - p.γ ^ 2 * κ ^ 2)) *
        M ^ (p.m + p.γ - p.α - 1) ≤ 1)
    (hu : InWaveTrapSet κ M u) (hc : c = κ + κ⁻¹)
    (hplateau :
      ∀ x, M < Real.exp (-κ * x) →
        frozenElliptic p u x ≤ (u x) ^ p.γ) :
    ∀ x, Real.exp (-κ * x) ≠ M →
      frozenWaveOperator p c u (upperBarrier κ M) x ≤ 0 := by
  intro x hneq
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · have hx : expDecay κ x < M := by
      simpa [expDecay] using hlt
    have hc_two : 2 ≤ c :=
      (two_lt_of_pos_lt_one_kappa_speed hκ hκ1 hc).le
    have hκ_eq : κ = kappa c :=
      (kappa_eq_of_pos_lt_one_kappa_speed hκ hκ1 hc).symm
    exact frozenWaveOperator_upperBarrier_exp_region_nonpos_of_chi_nonpos
      p hc_two hκ_eq hχ hα hκ hγκ hmκ hM hMbound hu hx
      (frozenElliptic_deriv_differentiableAt p hu.cunif_bdd hu.nonneg x)
  · exact frozenWaveOperator_upperBarrier_const_region_nonpos_of_elliptic_le_source
      p hχ hM hu.cunif_bdd hu.nonneg hgt (hplateau x hgt)

theorem Lemma_4_1_strengthened_away_from_interface_direct :
    (∀ p : CMParams, p.χ ≤ 0 → p.α ≤ p.m + p.γ - 1 →
      ∀ κ M c : ℝ, 0 < κ → κ < 1 → p.γ * κ < 1 → κ * p.m ≤ 1 →
        1 ≤ M →
        |p.χ| * ((1 + p.m * p.γ * κ ^ 2) / (1 - p.γ ^ 2 * κ ^ 2)) *
          M ^ (p.m + p.γ - p.α - 1) ≤ 1 →
        c = κ + κ⁻¹ →
        ∀ u : ℝ → ℝ, InWaveTrapSet κ M u →
          (∀ x, M < Real.exp (-κ * x) →
            frozenElliptic p u x ≤ (u x) ^ p.γ) →
          ∀ x, Real.exp (-κ * x) ≠ M →
            frozenWaveOperator p c u (upperBarrier κ M) x ≤ 0) ∧
    (∀ p : CMParams, 0 ≤ p.χ → p.χ < chiStar p →
      p.α = p.m + p.γ - 1 →
      ∀ κ M c : ℝ, 0 < κ → κ < 1 → p.m * κ ≤ 1 →
        1 ≤ M →
        (1 / (1 - p.χ)) ^ (1 / p.α) ≤ M →
        c = κ + κ⁻¹ →
        ∀ u : ℝ → ℝ, InWaveTrapSet κ M u →
          ∀ x, Real.exp (-κ * x) ≠ M →
            frozenWaveOperator p c u (upperBarrier κ M) x ≤ 0) := by
  constructor
  · intro p hχ hα κ M c hκ hκ1 hγκ hmκ hM hMbound hc u hu hplateau
    exact Lemma_4_1_neg_frozen_holds_away_from_interface_of_plateau_source_bound
      p hχ hα hκ hκ1 hγκ hmκ hM hMbound hu hc hplateau
  · intro p hχ_nonneg hχ hα κ M c hκ hκ1 hmκ hM hMchi hc u hu
    exact Lemma_4_1_pos_frozen_holds_away_from_interface_at_kappa
      p hκ hκ1 hc hχ_nonneg hχ hα hmκ hM hMchi hu

def Lemma_4_2 : Prop :=
  ∀ p : CMParams, ∀ κ κtilde M c : ℝ,
    0 < κ → κ < 1 →
      κ < κtilde →
      κtilde ≤ min ((1 + p.α) * κ) (min (p.m * κ + 1 / 2) 1) →
      1 ≤ M → c = κ + κ⁻¹ →
        ∀ D : ℝ,
          subsolutionDThreshold p.χ M κ κtilde p.m p.γ c < D →
            ∀ u : ℝ → ℝ, InWaveTrapSet κ M u →
              IsFrozenSubSolutionOn p c u (lowerBarrierRaw κ κtilde D)
                (Set.Ioi (lowerBarrierXMinus κ κtilde D)) ∧
              ∀ d : ℝ, 0 < d → d ≤ constantSubsolutionThreshold p.χ κ κtilde D →
                IsFrozenSubSolutionOn p c u (fun _ => d) Set.univ

theorem not_Lemma_4_2 : ¬ Lemma_4_2 := by
  intro hL
  let u : ℝ → ℝ := lemma41CounterexampleProfile
  let V0 : ℝ :=
    frozenElliptic lemma41CounterexampleParams lemma41CounterexampleProfile (-1)
  have hV0_pos : 0 < V0 := by
    simpa [V0] using frozenElliptic_lemma41CounterexampleProfile_pos
  let p : CMParams :=
    { m := 1
      α := 1
      γ := 1
      χ := 2 / V0
      hm := by norm_num
      hα := by norm_num
      hγ := by norm_num }
  let κ : ℝ := 1 / 2
  let κtilde : ℝ := 1
  let M : ℝ := 1
  let c : ℝ := 5 / 2
  let D : ℝ :=
    subsolutionDThreshold p.χ M κ κtilde p.m p.γ c + 1
  let θ : ℝ := constantSubsolutionThreshold p.χ κ κtilde D
  let d : ℝ := θ / 2
  have htrap : InWaveTrapSet κ M u := by
    simpa [u, κ, M] using lemma41CounterexampleProfile_mem_trap
  have hDthr :
      subsolutionDThreshold p.χ M κ κtilde p.m p.γ c < D := by
    dsimp [D]
    linarith
  have hDpos : 0 < D := by
    have hthr_pos :
        0 < subsolutionDThreshold p.χ M κ κtilde p.m p.γ c := by
      apply subsolutionDThreshold_pos_of_kappa_speed
      · norm_num [M]
      · norm_num [κ]
      · norm_num [κ]
      · norm_num [κ, κtilde]
      · norm_num [κtilde]
      · norm_num [p]
      · norm_num [p]
      · norm_num [c, κ, κtilde]
    dsimp [D]
    linarith
  have hθ_pos : 0 < θ := by
    dsimp [θ]
    apply constantSubsolutionThreshold_pos
    · norm_num [κ]
    · norm_num [κ, κtilde]
    · exact hDpos
  have hd_pos : 0 < d := by
    dsimp [d]
    linarith
  have hd_le : d ≤ θ := by
    dsimp [d]
    linarith
  have hconst :
      IsFrozenSubSolutionOn p c u (fun _ => d) Set.univ := by
    exact
      (hL p κ κtilde M c
        (by norm_num [κ]) (by norm_num [κ])
        (by norm_num [κ, κtilde])
        (by norm_num [p, κ, κtilde])
        (by norm_num [M])
        (by norm_num [c, κ])
        D hDthr u htrap).2 d hd_pos (by simpa [θ] using hd_le)
  have hop := hconst (-1) trivial
  rw [frozenWaveOperator_const_eq p htrap.cunif_bdd htrap.nonneg (-1)] at hop
  have hu_neg_one : u (-1) = 0 := by
    simpa [u] using lemma41CounterexampleProfile_at_neg_one
  have hVeq : frozenElliptic p u (-1) = V0 := by
    simp [V0, p, u, lemma41CounterexampleParams, frozenElliptic]
  have hbad :
      -p.χ * (d ^ p.m *
          (frozenElliptic p u (-1) - (u (-1)) ^ p.γ)) +
        d * (1 - d ^ p.α) =
        -d * (1 + d) := by
    rw [hVeq, hu_neg_one]
    have hzero_rpow : (0 : ℝ) ^ p.γ = 0 := by
      norm_num [p]
    rw [hzero_rpow]
    norm_num [p]
    field_simp [ne_of_gt hV0_pos]
    ring
  rw [hbad] at hop
  have hneg : -d * (1 + d) < 0 := by
    have hsum_pos : 0 < 1 + d := by linarith
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hd_pos) hsum_pos
  exact not_lt_of_ge hop hneg

/-- The finite-time upper barrier from Paper1 Remark 4.2:
`\tilde U^+_{κ,M}(x) = min {M, M exp(-κx)}`. -/
def scaledUpperBarrier (κ M : ℝ) : ℝ → ℝ :=
  fun x => min M (M * Real.exp (-κ * x))

theorem scaledUpperBarrier_le_M (κ M x : ℝ) :
    scaledUpperBarrier κ M x ≤ M :=
  min_le_left _ _

theorem scaledUpperBarrier_le_scaled_exp (κ M x : ℝ) :
    scaledUpperBarrier κ M x ≤ M * Real.exp (-κ * x) :=
  min_le_right _ _

/-- The finite-time trapping set `\tilde E_{κ,M,T}` from Paper1 Remark 4.2. -/
def InTimeWaveTrapSet
    (κ M T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) T →
    IsCUnifBdd (u t) ∧
      ∀ x : ℝ, 0 ≤ u t x ∧ u t x ≤ scaledUpperBarrier κ M x

theorem InTimeWaveTrapSet.slice_cunif
    {κ M T : ℝ} {u : ℝ → ℝ → ℝ}
    (h : InTimeWaveTrapSet κ M T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IsCUnifBdd (u t) :=
  (h t ht).1

theorem InTimeWaveTrapSet.nonneg
    {κ M T : ℝ} {u : ℝ → ℝ → ℝ}
    (h : InTimeWaveTrapSet κ M T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : ℝ) :
    0 ≤ u t x :=
  ((h t ht).2 x).1

theorem InTimeWaveTrapSet.le_scaledUpperBarrier
    {κ M T : ℝ} {u : ℝ → ℝ → ℝ}
    (h : InTimeWaveTrapSet κ M T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : ℝ) :
    u t x ≤ scaledUpperBarrier κ M x :=
  ((h t ht).2 x).2

theorem InTimeWaveTrapSet.le_M
    {κ M T : ℝ} {u : ℝ → ℝ → ℝ}
    (h : InTimeWaveTrapSet κ M T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : ℝ) :
    u t x ≤ M :=
  le_trans (h.le_scaledUpperBarrier ht x) (scaledUpperBarrier_le_M κ M x)

def MChi (p : CMParams) : ℝ :=
  if p.χ ≤ 0 then 1 else (1 / (1 - p.χ)) ^ (1 / p.α)

theorem MChi_eq_one_of_chi_nonpos (p : CMParams) (hχ : p.χ ≤ 0) :
    MChi p = 1 := by
  simp [MChi, hχ]

theorem MChi_eq_rpow_of_chi_pos (p : CMParams) (hχ : 0 < p.χ) :
    MChi p = (1 / (1 - p.χ)) ^ (1 / p.α) := by
  simp [MChi, not_le.mpr hχ]

theorem MChi_eq_rpow_of_chi_nonneg_lt_one
    (p : CMParams) (hχ_nonneg : 0 ≤ p.χ) (_hχ_lt : p.χ < 1) :
    MChi p = (1 / (1 - p.χ)) ^ (1 / p.α) := by
  by_cases hχ_zero : p.χ = 0
  · have hχ_nonpos : p.χ ≤ 0 := by linarith
    simp [MChi_eq_one_of_chi_nonpos p hχ_nonpos, hχ_zero]
  · exact
      MChi_eq_rpow_of_chi_pos p
        (lt_of_le_of_ne hχ_nonneg (Ne.symm hχ_zero))

theorem MChi_pos_of_chi_lt_one (p : CMParams) (hχ : p.χ < 1) :
    0 < MChi p := by
  by_cases hχ_nonpos : p.χ ≤ 0
  · simp [MChi, hχ_nonpos]
  · have hχ_pos : 0 < p.χ := lt_of_not_ge hχ_nonpos
    have hden_pos : 0 < 1 - p.χ := by linarith
    rw [MChi_eq_rpow_of_chi_pos p hχ_pos]
    exact Real.rpow_pos_of_pos (div_pos one_pos hden_pos) _

theorem one_le_MChi_of_chi_nonneg_lt_one
    (p : CMParams) (hχ_nonneg : 0 ≤ p.χ) (hχ_lt : p.χ < 1) :
    1 ≤ MChi p := by
  by_cases hχ_zero : p.χ = 0
  · have hχ_nonpos : p.χ ≤ 0 := by linarith
    simp [MChi_eq_one_of_chi_nonpos p hχ_nonpos]
  · have hχ_pos : 0 < p.χ := lt_of_le_of_ne hχ_nonneg (Ne.symm hχ_zero)
    have hden_pos : 0 < 1 - p.χ := by linarith
    have hbase : 1 ≤ 1 / (1 - p.χ) := by
      rw [le_div_iff₀ hden_pos]
      linarith
    have hα_pos : 0 < p.α := lt_of_lt_of_le one_pos p.hα
    have hexp_nonneg : 0 ≤ 1 / p.α := by positivity
    rw [MChi_eq_rpow_of_chi_pos p hχ_pos]
    exact Real.one_le_rpow hbase hexp_nonneg

theorem MChi_nonneg_of_chi_lt_one (p : CMParams) (hχ : p.χ < 1) :
    0 ≤ MChi p :=
  (MChi_pos_of_chi_lt_one p hχ).le

def HasWaveUpperTailBound (p : CMParams) (c : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ x, 0 < U x ∧ U x ≤ min (MChi p) (Real.exp (-(kappa c) * x))

def HasStrictWaveUpperTailBound (p : CMParams) (c : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ x, 0 < U x ∧ U x < min (MChi p) (Real.exp (-(kappa c) * x))

theorem HasStrictWaveUpperTailBound.hasWaveUpperTailBound
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasStrictWaveUpperTailBound p c U) :
    HasWaveUpperTailBound p c U := by
  intro x
  exact ⟨(h x).1, (h x).2.le⟩

theorem HasWaveUpperTailBound.pos {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) (x : ℝ) :
    0 < U x :=
  (h x).1

theorem HasWaveUpperTailBound.le_MChi {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) (x : ℝ) :
    U x ≤ MChi p :=
  le_trans (h x).2 (min_le_left _ _)

theorem HasWaveUpperTailBound.le_exp {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) (x : ℝ) :
    U x ≤ Real.exp (-(kappa c) * x) :=
  le_trans (h x).2 (min_le_right _ _)

theorem HasWaveUpperTailBound.isBddFun
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) :
    IsBddFun U := by
  refine ⟨MChi p, ?_⟩
  intro x
  rw [abs_of_nonneg (h.pos x).le]
  exact h.le_MChi x

theorem HasWaveUpperTailBound.isCUnifBdd_of_continuous
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) (hU_cont : Continuous U) :
    IsCUnifBdd U :=
  ⟨hU_cont, h.isBddFun⟩

theorem HasStrictWaveUpperTailBound.isBddFun
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasStrictWaveUpperTailBound p c U) :
    IsBddFun U :=
  h.hasWaveUpperTailBound.isBddFun

theorem HasStrictWaveUpperTailBound.isCUnifBdd_of_continuous
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasStrictWaveUpperTailBound p c U) (hU_cont : Continuous U) :
    IsCUnifBdd U :=
  h.hasWaveUpperTailBound.isCUnifBdd_of_continuous hU_cont

theorem HasWaveUpperTailBound.abs_sub_le_two_MChi
    {p : CMParams} {c : ℝ} {U₁ U₂ : ℝ → ℝ}
    (h₁ : HasWaveUpperTailBound p c U₁)
    (h₂ : HasWaveUpperTailBound p c U₂) (x : ℝ) :
    |U₂ x - U₁ x| ≤ 2 * MChi p := by
  have hM_pos : 0 < MChi p :=
    lt_of_lt_of_le (h₁.pos x) (h₁.le_MChi x)
  rw [abs_sub_le_iff]
  constructor <;> linarith [h₁.pos x, h₂.pos x, h₁.le_MChi x, h₂.le_MChi x, hM_pos]

theorem HasWaveUpperTailBound.inWaveTrapSet
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) (hU : IsCUnifBdd U) :
    InWaveTrapSet (kappa c) (MChi p) U := by
  refine ⟨hU, ?_⟩
  intro x
  exact ⟨(h.pos x).le, by simpa [upperBarrier] using (h x).2⟩

theorem HasWaveUpperTailBound.rpow_le_MChi
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ} {a : ℝ}
    (h : HasWaveUpperTailBound p c U) (ha : 0 ≤ a) (x : ℝ) :
    (U x) ^ a ≤ (MChi p) ^ a :=
  Real.rpow_le_rpow (h.pos x).le (h.le_MChi x) ha

theorem HasWaveUpperTailBound.rpow_le_exp
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ} {a : ℝ}
    (h : HasWaveUpperTailBound p c U) (ha : 0 ≤ a) (x : ℝ) :
    (U x) ^ a ≤ (Real.exp (-(kappa c) * x)) ^ a :=
  Real.rpow_le_rpow (h.pos x).le (h.le_exp x) ha

theorem HasWaveUpperTailBound.rpow_le_exp_mul
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ} {a : ℝ}
    (h : HasWaveUpperTailBound p c U) (ha : 0 ≤ a) (x : ℝ) :
    (U x) ^ a ≤ Real.exp (-(kappa c) * a * x) := by
  calc
    (U x) ^ a ≤ (Real.exp (-(kappa c) * x)) ^ a := h.rpow_le_exp ha x
    _ = Real.exp (-(kappa c) * a * x) := by
      rw [← Real.exp_mul]
      congr 1
      ring

theorem HasWaveUpperTailBound.rpow_le_MChi_gamma
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) (x : ℝ) :
    (U x) ^ p.γ ≤ (MChi p) ^ p.γ :=
  h.rpow_le_MChi (le_trans zero_le_one p.hγ) x

theorem ShenUpperBoundPositive.hasStrictWaveUpperTailBound
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : ShenUpperBoundPositive p c U)
    (hχ_nonneg : 0 ≤ p.χ) (hχ_lt : p.χ < 1) :
    HasStrictWaveUpperTailBound p c U := by
  intro x
  refine ⟨(h x).1, ?_⟩
  rw [MChi_eq_rpow_of_chi_nonneg_lt_one p hχ_nonneg hχ_lt]
  exact (h x).2

def WaveDerivativeTendsZero (U : ℝ → ℝ) : Prop :=
  Tendsto (fun x => deriv U x) atBot (𝓝 0) ∧
    Tendsto (fun x => deriv U x) atTop (𝓝 0)

theorem Lemma_5_1_signal_bound_for_frozenElliptic
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hbound : HasWaveUpperTailBound p c U) :
    ∀ x,
      |frozenElliptic p U x| ≤ (MChi p) ^ p.γ ∧
        |deriv (frozenElliptic p U) x| ≤ (MChi p) ^ p.γ := by
  intro x
  have hM_pos : 0 < MChi p :=
    lt_of_lt_of_le (hbound.pos 0) (hbound.le_MChi 0)
  have htrap : InWaveTrapSet (kappa c) (MChi p) U :=
    hbound.inWaveTrapSet hU
  have hU_nonneg : ∀ y, 0 ≤ U y := fun y => (hbound.pos y).le
  have hV_nonneg : 0 ≤ frozenElliptic p U x :=
    frozenElliptic_nonneg p hU_nonneg x
  have hV_le : frozenElliptic p U x ≤ (MChi p) ^ p.γ :=
    frozenElliptic_le_rpow_of_inWaveTrapSet p hM_pos htrap x
  have hV_abs : |frozenElliptic p U x| ≤ (MChi p) ^ p.γ := by
    simpa [abs_of_nonneg hV_nonneg] using hV_le
  have hV_deriv_abs :
      |deriv (frozenElliptic p U) x| ≤ frozenElliptic p U x :=
    frozenElliptic_deriv_abs_le p hU hU_nonneg x
  exact ⟨hV_abs, le_trans hV_deriv_abs hV_le⟩

theorem gamma_mul_kappa_lt_one_of_gamma_add_inv_lt_speed
    {c gamma : ℝ} (hc : 2 < c) (hgamma : 1 ≤ gamma)
    (hspeed : gamma + gamma⁻¹ < c) :
    gamma * kappa c < 1 := by
  by_contra hnot
  push Not at hnot
  have hk_pos : 0 < kappa c := kappa_pos_of_two_lt hc
  have hk_lt_one : kappa c < 1 := kappa_lt_one_of_two_lt hc
  have hgamma_pos : 0 < gamma := lt_of_lt_of_le zero_lt_one hgamma
  have hgamma_ne : gamma ≠ 0 := ne_of_gt hgamma_pos
  have hk_ne : kappa c ≠ 0 := ne_of_gt hk_pos
  have hgamma_ge_k : kappa c ≤ gamma :=
    le_trans hk_lt_one.le hgamma
  have hdiff :
      gamma * kappa c * (gamma + gamma⁻¹) -
          gamma * kappa c * (kappa c + (kappa c)⁻¹) =
        (gamma - kappa c) * (gamma * kappa c - 1) := by
    field_simp [hgamma_ne, hk_ne]
    ring
  have hnonneg :
      0 ≤ gamma * kappa c * (gamma + gamma⁻¹) -
        gamma * kappa c * (kappa c + (kappa c)⁻¹) := by
    rw [hdiff]
    exact mul_nonneg (sub_nonneg.mpr hgamma_ge_k)
      (sub_nonneg.mpr hnot)
  have hsum_le : kappa c + (kappa c)⁻¹ ≤ gamma + gamma⁻¹ := by
    have hmul :
        gamma * kappa c * (kappa c + (kappa c)⁻¹) ≤
          gamma * kappa c * (gamma + gamma⁻¹) := by
      linarith
    exact le_of_mul_le_mul_left hmul (mul_pos hgamma_pos hk_pos)
  have hc_eq : kappa c + (kappa c)⁻¹ = c :=
    kappa_add_inv_eq_of_two_lt hc
  linarith

theorem Lemma_5_1_exponential_signal_bound_for_frozenElliptic
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hc : 2 < c) (hspeed : p.γ + p.γ⁻¹ < c)
    (hU : IsCUnifBdd U) (hbound : HasWaveUpperTailBound p c U) :
    ∀ x,
      |frozenElliptic p U x| ≤
        min ((MChi p) ^ p.γ)
          ((1 / (1 - (kappa c) ^ 2 * p.γ ^ 2)) *
            Real.exp (-(kappa c) * p.γ * x)) ∧
      |deriv (frozenElliptic p U) x| ≤
        min ((MChi p) ^ p.γ)
          ((1 / (1 - (kappa c) ^ 2 * p.γ ^ 2)) *
            Real.exp (-(kappa c) * p.γ * x)) := by
  intro x
  have hM_pos : 0 < MChi p :=
    lt_of_lt_of_le (hbound.pos 0) (hbound.le_MChi 0)
  have hM_nonneg : 0 ≤ (MChi p) ^ p.γ :=
    Real.rpow_nonneg hM_pos.le p.γ
  have hU_nonneg : ∀ y, 0 ≤ U y := fun y => (hbound.pos y).le
  have hgamma_pos : 0 < p.γ := lt_of_lt_of_le zero_lt_one p.hγ
  have hk_pos : 0 < kappa c := kappa_pos_of_two_lt hc
  have hkg_pos : 0 < kappa c * p.γ := mul_pos hk_pos hgamma_pos
  have hkg_lt_one : kappa c * p.γ < 1 := by
    have h := gamma_mul_kappa_lt_one_of_gamma_add_inv_lt_speed
      (c := c) (gamma := p.γ) hc p.hγ hspeed
    rwa [mul_comm] at h
  have hpow_le_M : ∀ y, (U y) ^ p.γ ≤ (MChi p) ^ p.γ :=
    fun y => hbound.rpow_le_MChi_gamma y
  have hpow_le_exp : ∀ y, (U y) ^ p.γ ≤
      Real.exp (-(kappa c * p.γ) * y) := by
    intro y
    have h := hbound.rpow_le_exp_mul (le_trans zero_le_one p.hγ) y
    convert h using 1
    ring_nf
  have hV_le_raw :
      frozenElliptic p U x ≤
        min ((MChi p) ^ p.γ)
          (1 / (1 - (kappa c * p.γ) ^ 2) *
            Real.exp (-(kappa c * p.γ) * x)) := by
    unfold frozenElliptic
    exact Psi_le_min_const_exp_of_nonneg_le hM_nonneg hkg_pos hkg_lt_one
      (hU.1.rpow_const (fun _ => Or.inr (le_trans zero_le_one p.hγ)))
      (fun y => Real.rpow_nonneg (hU_nonneg y) p.γ)
      hpow_le_M hpow_le_exp x
  have hV_le :
      frozenElliptic p U x ≤
        min ((MChi p) ^ p.γ)
          ((1 / (1 - (kappa c) ^ 2 * p.γ ^ 2)) *
            Real.exp (-(kappa c) * p.γ * x)) := by
    convert hV_le_raw using 2; ring_nf
  have hV_nonneg : 0 ≤ frozenElliptic p U x :=
    frozenElliptic_nonneg p hU_nonneg x
  have hV_abs :
      |frozenElliptic p U x| ≤
        min ((MChi p) ^ p.γ)
          ((1 / (1 - (kappa c) ^ 2 * p.γ ^ 2)) *
            Real.exp (-(kappa c) * p.γ * x)) := by
    simpa [abs_of_nonneg hV_nonneg] using hV_le
  have hV_deriv_abs :
      |deriv (frozenElliptic p U) x| ≤ frozenElliptic p U x :=
    frozenElliptic_deriv_abs_le p hU hU_nonneg x
  exact ⟨hV_abs, le_trans hV_deriv_abs hV_le⟩

theorem Lemma_5_1_exponential_signal_bound_for_frozenElliptic_of_continuous
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hc : 2 < c) (hspeed : p.γ + p.γ⁻¹ < c)
    (hU_cont : Continuous U) (hbound : HasWaveUpperTailBound p c U) :
    ∀ x,
      |frozenElliptic p U x| ≤
        min ((MChi p) ^ p.γ)
          ((1 / (1 - (kappa c) ^ 2 * p.γ ^ 2)) *
            Real.exp (-(kappa c) * p.γ * x)) ∧
      |deriv (frozenElliptic p U) x| ≤
        min ((MChi p) ^ p.γ)
          ((1 / (1 - (kappa c) ^ 2 * p.γ ^ 2)) *
            Real.exp (-(kappa c) * p.γ * x)) :=
  Lemma_5_1_exponential_signal_bound_for_frozenElliptic
    p hc hspeed (hbound.isCUnifBdd_of_continuous hU_cont) hbound

/-- The signal-estimate part of Lemma 5.1 in the fixed-point case
`V = frozenElliptic p U`, recorded in the same conjunctive shape as the first
two conclusions of the full lemma. -/
theorem Lemma_5_1.fixed_point_signal_statement
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hc : 2 < c) (hU : IsCUnifBdd U)
    (hbound : HasWaveUpperTailBound p c U) :
    (∀ x,
      |frozenElliptic p U x| ≤ (MChi p) ^ p.γ ∧
        |deriv (frozenElliptic p U) x| ≤ (MChi p) ^ p.γ) ∧
    (p.γ + p.γ⁻¹ < c →
      ∀ x,
        |frozenElliptic p U x| ≤
          min ((MChi p) ^ p.γ)
            ((1 / (1 - (kappa c) ^ 2 * p.γ ^ 2)) *
              Real.exp (-(kappa c) * p.γ * x)) ∧
        |deriv (frozenElliptic p U) x| ≤
          min ((MChi p) ^ p.γ)
            ((1 / (1 - (kappa c) ^ 2 * p.γ ^ 2)) *
              Real.exp (-(kappa c) * p.γ * x))) := by
  refine ⟨?_, ?_⟩
  · exact Lemma_5_1_signal_bound_for_frozenElliptic p hU hbound
  · intro hspeed
    exact Lemma_5_1_exponential_signal_bound_for_frozenElliptic
      p hc hspeed hU hbound

theorem Lemma_5_1.fixed_point_signal_statement_of_continuous
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hc : 2 < c) (hU_cont : Continuous U)
    (hbound : HasWaveUpperTailBound p c U) :
    (∀ x,
      |frozenElliptic p U x| ≤ (MChi p) ^ p.γ ∧
        |deriv (frozenElliptic p U) x| ≤ (MChi p) ^ p.γ) ∧
    (p.γ + p.γ⁻¹ < c →
      ∀ x,
        |frozenElliptic p U x| ≤
          min ((MChi p) ^ p.γ)
            ((1 / (1 - (kappa c) ^ 2 * p.γ ^ 2)) *
              Real.exp (-(kappa c) * p.γ * x)) ∧
        |deriv (frozenElliptic p U) x| ≤
          min ((MChi p) ^ p.γ)
            ((1 / (1 - (kappa c) ^ 2 * p.γ ^ 2)) *
              Real.exp (-(kappa c) * p.γ * x))) :=
  Lemma_5_1.fixed_point_signal_statement p hc
    (hbound.isCUnifBdd_of_continuous hU_cont) hbound

/-- Fixed-point version of the full Lemma 5.1 conclusion.  The two signal
estimate components are proved from the `Psi` kernel; the remaining `U'`
components are kept as explicit derivative hypotheses. -/
theorem Lemma_5_1.fixed_point_conclusion_of_wave_derivative_bounds
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hc : 2 < c) (hU : IsCUnifBdd U)
    (hbound : HasWaveUpperTailBound p c U)
    (hderiv_tends : WaveDerivativeTendsZero U)
    (hderiv_bound :
      c > p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1) →
        ∃ B > 0, ∀ x, |deriv U x| ≤ B)
    (hderiv_exp :
      c > max (p.γ + p.γ⁻¹) (p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1)) →
        ∃ B1 B2, ∀ x,
          |deriv U x| ≤
            B1 * Real.exp (-(kappa c) * x) +
              B2 * Real.exp (-(kappa c) * p.γ * x)) :
    (∀ x,
      |frozenElliptic p U x| ≤ (MChi p) ^ p.γ ∧
        |deriv (frozenElliptic p U) x| ≤ (MChi p) ^ p.γ) ∧
    (p.γ + p.γ⁻¹ < c →
      ∀ x,
        |frozenElliptic p U x| ≤
          min ((MChi p) ^ p.γ)
            ((1 / (1 - (kappa c) ^ 2 * p.γ ^ 2)) *
              Real.exp (-(kappa c) * p.γ * x)) ∧
        |deriv (frozenElliptic p U) x| ≤
          min ((MChi p) ^ p.γ)
            ((1 / (1 - (kappa c) ^ 2 * p.γ ^ 2)) *
              Real.exp (-(kappa c) * p.γ * x))) ∧
    WaveDerivativeTendsZero U ∧
    (c > p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1) →
      ∃ B > 0, ∀ x, |deriv U x| ≤ B) ∧
    (c > max (p.γ + p.γ⁻¹) (p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1)) →
      ∃ B1 B2, ∀ x,
        |deriv U x| ≤
          B1 * Real.exp (-(kappa c) * x) +
            B2 * Real.exp (-(kappa c) * p.γ * x)) := by
  rcases Lemma_5_1.fixed_point_signal_statement p hc hU hbound with
    ⟨hsignal, hexpSignal⟩
  exact ⟨hsignal, hexpSignal, hderiv_tends, hderiv_bound, hderiv_exp⟩

theorem Lemma_5_1_resolvent_identified_direct
    {p : CMParams} {c : ℝ} (hc : 2 < c)
    {U V : ℝ → ℝ}
    (_hTW : IsTravelingWave p c U V)
    (hV : V = frozenElliptic p U)
    (hU_cont : Continuous U)
    (hbound : HasWaveUpperTailBound p c U)
    (hderiv_tends : WaveDerivativeTendsZero U)
    (hderiv_bound :
      c > p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1) →
        ∃ B > 0, ∀ x, |deriv U x| ≤ B)
    (hderiv_exp :
      c > max (p.γ + p.γ⁻¹) (p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1)) →
        ∃ B1 B2, ∀ x,
          |deriv U x| ≤
            B1 * Real.exp (-(kappa c) * x) +
              B2 * Real.exp (-(kappa c) * p.γ * x)) :
    (∀ x,
      |V x| ≤ (MChi p) ^ p.γ ∧
        |deriv V x| ≤ (MChi p) ^ p.γ) ∧
    (p.γ + p.γ⁻¹ < c →
      ∀ x,
        |V x| ≤
          min ((MChi p) ^ p.γ)
            ((1 / (1 - (kappa c) ^ 2 * p.γ ^ 2)) *
              Real.exp (-(kappa c) * p.γ * x)) ∧
        |deriv V x| ≤
          min ((MChi p) ^ p.γ)
            ((1 / (1 - (kappa c) ^ 2 * p.γ ^ 2)) *
              Real.exp (-(kappa c) * p.γ * x))) ∧
    WaveDerivativeTendsZero U ∧
    (c > p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1) →
      ∃ B > 0, ∀ x, |deriv U x| ≤ B) ∧
    (c > max (p.γ + p.γ⁻¹)
        (p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1)) →
      ∃ B1 B2, ∀ x,
        |deriv U x| ≤
          B1 * Real.exp (-(kappa c) * x) +
            B2 * Real.exp (-(kappa c) * p.γ * x)) := by
  have hU : IsCUnifBdd U := hbound.isCUnifBdd_of_continuous hU_cont
  subst V
  exact Lemma_5_1.fixed_point_conclusion_of_wave_derivative_bounds
    p hc hU hbound hderiv_tends hderiv_bound hderiv_exp

/-- The explicit log-derivative bound from Paper1 Lemma 5.2. -/
def logDerivativeBoundFormula (p : CMParams) (c : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (c + |p.χ| * p.m * (MChi p) ^ (p.m + p.γ - 1) +
      Real.sqrt
        ((c + |p.χ| * p.m * (MChi p) ^ (p.m + p.γ - 1)) ^ 2 +
          4 * |p.χ| * (MChi p) ^ (p.m + p.γ - 1) +
          4 * (MChi p) ^ p.α))

theorem logDerivativeBoundFormula_nonneg_of_speed
    (p : CMParams) {c : ℝ}
    (hMChi_nonneg : 0 ≤ MChi p)
    (hspeed :
      c > max (p.γ + p.γ⁻¹) (p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1))) :
    0 ≤ logDerivativeBoundFormula p c := by
  unfold logDerivativeBoundFormula
  have hgamma_pos : 0 < p.γ := lt_of_lt_of_le zero_lt_one p.hγ
  have hgamma_inv_pos : 0 < p.γ⁻¹ := inv_pos.mpr hgamma_pos
  have hc_pos : 0 < c := by
    have hsum_pos : 0 < p.γ + p.γ⁻¹ := add_pos hgamma_pos hgamma_inv_pos
    exact lt_trans hsum_pos (lt_of_le_of_lt (le_max_left _ _) hspeed)
  have hchi_nonneg : 0 ≤ |p.χ| * p.m * (MChi p) ^ (p.m + p.γ - 1) := by
    have hm_nonneg : 0 ≤ p.m := le_trans zero_le_one p.hm
    exact mul_nonneg (mul_nonneg (abs_nonneg p.χ) hm_nonneg)
      (Real.rpow_nonneg hMChi_nonneg _)
  have hsum_nonneg :
      0 ≤
        c + |p.χ| * p.m * (MChi p) ^ (p.m + p.γ - 1) +
          Real.sqrt
        ((c + |p.χ| * p.m * (MChi p) ^ (p.m + p.γ - 1)) ^ 2 +
              4 * |p.χ| * (MChi p) ^ (p.m + p.γ - 1) +
              4 * (MChi p) ^ p.α) := by
    have hleft :
        0 ≤ c + |p.χ| * p.m * (MChi p) ^ (p.m + p.γ - 1) := by
      linarith
    exact add_nonneg hleft (Real.sqrt_nonneg _)
  exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hsum_nonneg

theorem Lemma_5_2_explicit.nonincreasing_profile_branch
    {p : CMParams} {c : ℝ}
    (hspeed :
      c > max (p.γ + p.γ⁻¹) (p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1)))
    {U : ℝ → ℝ}
    (hMChi_nonneg : 0 ≤ MChi p)
    (hpos : ∀ x, 0 < U x)
    (hmono : ∀ x, deriv U x ≤ 0) :
    ∀ x, deriv U x / U x ≤ logDerivativeBoundFormula p c := by
  intro x
  have hratio_nonpos : deriv U x / U x ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (hmono x) (hpos x).le
  exact le_trans hratio_nonpos
    (logDerivativeBoundFormula_nonneg_of_speed p hMChi_nonneg hspeed)

theorem Lemma_5_2_explicit.nonincreasing_branch
    {p : CMParams} {c : ℝ}
    (hspeed :
      c > max (p.γ + p.γ⁻¹) (p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1)))
    {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hmono : ∀ x, deriv U x ≤ 0) :
    ∀ x, deriv U x / U x ≤ logDerivativeBoundFormula p c := by
  have hMChi_nonneg : 0 ≤ MChi p := by
    linarith [hbound.pos 0, hbound.le_MChi 0]
  exact Lemma_5_2_explicit.nonincreasing_profile_branch
    hspeed hMChi_nonneg hTW.U_pos hmono

theorem Lemma_5_2.nonincreasing_branch
    {p : CMParams} {c : ℝ}
    (hspeed :
      c > max (p.γ + p.γ⁻¹) (p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1)))
    {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hmono : ∀ x, deriv U x ≤ 0) :
    ∃ B > 0, ∀ x, deriv U x / U x ≤ B := by
  refine ⟨max (logDerivativeBoundFormula p c) 1, ?_, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  · intro x
    exact le_trans
      (Lemma_5_2_explicit.nonincreasing_branch hspeed hTW hbound hmono x)
      (le_max_left _ _)

/-- The constant `M'_{\chi,m,\alpha,\gamma}` from Paper1 Remark 5.1. -/
def remark51MPrime (p : CMParams) : ℝ :=
  |p.χ| * (MChi p) ^ (p.m + p.γ) + (MChi p) ^ (1 + p.α)

/-- The quantity `|χ|^σ` used throughout Paper1 Remarks 5.1--5.2.

This is a real power.  In particular, it is not the product `|χ| * σ`.
The distinction is essential in Section 5, where the paper later sets
`σ = 1/6`. -/
noncomputable def remark5ChiSigma (p : CMParams) (sigma : ℝ) : ℝ :=
  |p.χ| ^ sigma

theorem remark5ChiSigma_nonneg (p : CMParams) (sigma : ℝ) :
    0 ≤ remark5ChiSigma p sigma := by
  exact Real.rpow_nonneg (abs_nonneg p.χ) sigma

theorem remark5ChiSigma_pos {p : CMParams} (sigma : ℝ) (hχ : p.χ ≠ 0) :
    0 < remark5ChiSigma p sigma := by
  exact Real.rpow_pos_of_pos (abs_pos.mpr hχ) sigma

/-- The stronger speed hypothesis used in Paper1 Remarks 5.1 and 5.2. -/
def remark5SpeedCondition (p : CMParams) (c sigma : ℝ) : Prop :=
  c >
    max
      (p.γ + remark5ChiSigma p sigma + 1 / (p.γ + remark5ChiSigma p sigma))
      (p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1) +
        remark5ChiSigma p sigma)

theorem remark5SpeedCondition.gt_first
    {p : CMParams} {c sigma : ℝ}
    (h : remark5SpeedCondition p c sigma) :
    p.γ + remark5ChiSigma p sigma + 1 / (p.γ + remark5ChiSigma p sigma) < c :=
  lt_of_le_of_lt (le_max_left _ _) h

theorem remark5SpeedCondition.gt_second
    {p : CMParams} {c sigma : ℝ}
    (h : remark5SpeedCondition p c sigma) :
    p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1) +
        remark5ChiSigma p sigma < c :=
  lt_of_le_of_lt (le_max_right _ _) h

/-! ### Proof of Remark 5.1: explicit derivative bounds for traveling waves

The argument is a maximum principle on the expanded ODE:
  U'' + (c - χmU^{m-1}V')U' = χU^m(V-U^γ) - U(1-U^α)
The effective drift ≥ |χ|σ (from speed condition) and the RHS ≤ M'.
Since U'→0 at ±∞, sup|U'| ≤ M'/(|χ|σ).
The exponential tail bound uses the decay of U and V for x ≥ 0. -/

/-- Maximum principle for first-order linear ODE: if v' = -a·v + g with
a ≥ a₀ > 0, |g| ≤ G, and v → 0 at ±∞, then |v| ≤ G/a₀.

Proof: if sup v > 0, the sup is attained at an interior x₀ where
v'(x₀) = 0, giving v(x₀) = g(x₀)/a(x₀) ≤ G/a₀. Similarly for inf. -/
theorem first_order_ode_sup_bound
    {v a g : ℝ → ℝ} {a₀ G : ℝ}
    (ha₀ : 0 < a₀) (hG : 0 ≤ G)
    (ha : ∀ x, a₀ ≤ a x)
    (hg : ∀ x, |g x| ≤ G)
    (hode : ∀ x, deriv v x = -a x * v x + g x)
    (hlim_top : Tendsto v atTop (𝓝 0))
    (hlim_bot : Tendsto v atBot (𝓝 0))
    (hv_cont : Continuous v) (hv_diff : Differentiable ℝ v) :
    ∀ x, |v x| ≤ G / a₀ := by
  have _ := hv_diff
  have hv_cocompact : Tendsto v (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop]; exact hlim_bot.sup hlim_top
  -- Helper: v x ≤ G/a₀ (upper bound via max principle)
  have hupper : ∀ x, v x ≤ G / a₀ := by
    intro x
    by_contra hx; push Not at hx
    have hvx_pos : 0 < v x := lt_of_le_of_lt (div_nonneg hG ha₀.le) hx
    have hcocompact_le : ∀ᶠ y in cocompact ℝ, v y ≤ v x :=
      (hv_cocompact.eventually (Iio_mem_nhds hvx_pos)).mono
        fun y hy => le_of_lt (by simpa using hy)
    rcases hv_cont.exists_forall_ge' x hcocompact_le with ⟨x₀, hmax⟩
    have hLocalMax : IsLocalMax v x₀ :=
      IsMaxOn.isLocalMax (fun y _ => hmax y) Filter.univ_mem
    have hode_at := hode x₀
    rw [hLocalMax.deriv_eq_zero] at hode_at
    have hav : a x₀ * v x₀ = g x₀ := by linarith
    have hvx₀_pos : 0 < v x₀ := lt_of_lt_of_le hvx_pos (hmax x)
    have : v x₀ * a₀ ≤ G := calc
      v x₀ * a₀ ≤ v x₀ * a x₀ :=
        mul_le_mul_of_nonneg_left (ha x₀) hvx₀_pos.le
      _ = g x₀ := by rw [mul_comm]; exact hav
      _ ≤ |g x₀| := le_abs_self _
      _ ≤ G := hg x₀
    linarith [hmax x, le_div_iff₀ ha₀ |>.mpr this]
  -- Lower bound: -v satisfies same ODE with -g
  have hlower : ∀ x, -(G / a₀) ≤ v x := by
    intro x
    have hnv_upper : ∀ y, -v y ≤ G / a₀ := by
      have hnv_ode : ∀ y, deriv (-v) y = -a y * (-v y) + (-g y) := by
        intro y; simp [hode y]; ring
      have hnv_cocompact : Tendsto (-v) (cocompact ℝ) (𝓝 0) := by
        have hsimpa := hv_cocompact.neg
        first
          | exact hsimpa
          | (have hsimpa := hsimpa;
             simp only [cocompact_eq_atBot_atTop, neg_zero, tendsto_sup] at hsimpa ⊢; exact hsimpa)
      intro y
      by_contra hy; push Not at hy
      have hnvy_pos : 0 < (-v) y :=
        lt_of_le_of_lt (div_nonneg hG ha₀.le) hy
      have hcocompact_le : ∀ᶠ z in cocompact ℝ, (-v) z ≤ (-v) y :=
        (hnv_cocompact.eventually (Iio_mem_nhds hnvy_pos)).mono
          fun z hz => le_of_lt (by simpa using hz)
      rcases hv_cont.neg.exists_forall_ge' y hcocompact_le with ⟨y₀, hmax⟩
      have hLocalMax : IsLocalMax (-v) y₀ :=
        IsMaxOn.isLocalMax (fun z _ => hmax z) Filter.univ_mem
      have hode_at := hnv_ode y₀
      rw [hLocalMax.deriv_eq_zero] at hode_at
      have hav : a y₀ * (-v y₀) = -g y₀ := by linarith
      have hnvy₀_pos : 0 < (-v) y₀ := lt_of_lt_of_le hnvy_pos (hmax y)
      have : (-v y₀) * a₀ ≤ G := calc
        (-v y₀) * a₀ ≤ (-v y₀) * a y₀ :=
          mul_le_mul_of_nonneg_left (ha y₀) hnvy₀_pos.le
        _ = -g y₀ := by rw [mul_comm]; exact hav
        _ ≤ |g y₀| := neg_le_abs (g y₀)
        _ ≤ G := hg y₀
      have h3 : -v y₀ ≤ G / a₀ := (le_div_iff₀ ha₀).mpr this
      have h4 : -v y ≤ -v y₀ := hmax y
      linarith
    linarith [hnv_upper x]
  intro x
  exact abs_le.mpr ⟨by linarith [hlower x], hupper x⟩

/-- Chemotaxis derivative expansion via product rule + V'' substitution.
For a traveling wave (U,V), the chemotaxis term `deriv (U^m · V')` admits
a closed-form expansion using `ode_V` (which gives V'' = V - U^γ)
and the product rule, provided U and V' are differentiable at x. -/
theorem wave_chemotaxis_deriv_expand
    (p : CMParams) {U V : ℝ → ℝ} {x : ℝ}
    (hU_diff : DifferentiableAt ℝ U x)
    (hVderiv_diff : DifferentiableAt ℝ (deriv V) x)
    (hU_nonneg : 0 ≤ U x)
    (hode_V : iteratedDeriv 2 V x = V x - (U x) ^ p.γ) :
    deriv (fun y => (U y) ^ p.m * deriv V y) x =
      deriv U x * p.m * (U x) ^ (p.m - 1) * deriv V x +
        (U x) ^ p.m * (V x - (U x) ^ p.γ) := by
  have _ := hU_nonneg
  have hU_pow_deriv : HasDerivAt (fun y => (U y) ^ p.m)
      (deriv U x * p.m * (U x) ^ (p.m - 1)) x :=
    hU_diff.hasDerivAt.rpow_const (Or.inr p.hm)
  have hiD2 : iteratedDeriv 2 V x = deriv (deriv V) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  have hV_deriv : HasDerivAt (deriv V) (V x - (U x) ^ p.γ) x := by
    have h : deriv (deriv V) x = V x - (U x) ^ p.γ := by
      rw [← hiD2]; exact hode_V
    exact hVderiv_diff.hasDerivAt.congr_deriv h
  have hprod := hU_pow_deriv.mul hV_deriv
  have hfun_eq :
      (fun y => (U y) ^ p.m * deriv V y) =
      (fun y => (U y) ^ p.m) * deriv V := by
    ext y; simp [Pi.mul_apply]
  rw [hfun_eq, hprod.deriv]

/-- MChi ≥ 1 for any traveling wave with tail bound (since U → 1 at -∞). -/
theorem MChi_ge_one_of_travelingWave
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V) (hbound : HasWaveUpperTailBound p c U) :
    1 ≤ MChi p := by
  by_contra hcontra
  push Not at hcontra
  have hU_to_one : Tendsto U atBot (𝓝 1) := hTW.lim_neg_inf.1
  have hev : ∀ᶠ N in atBot, MChi p < U N :=
    hU_to_one (Ioi_mem_nhds hcontra)
  obtain ⟨N, hN⟩ := hev.exists
  exact absurd (hbound.le_MChi N) (not_le.mpr hN)

/-- Drift lower bound: c - χ·m·U^{m-1}·V' ≥ |χ|·σ
under the speed condition and bounded V'. -/
theorem wave_drift_lower_bound
    {p : CMParams} {c sigma : ℝ}
    (hsigma : 0 < sigma)
    (hspeed : remark5SpeedCondition p c sigma)
    {U V : ℝ → ℝ}
    (hU_nn : ∀ x, 0 ≤ U x) (hU_le : ∀ x, U x ≤ MChi p)
    (hMChi_pos : 0 < MChi p)
    (hV'_abs : ∀ x, |deriv V x| ≤ (MChi p) ^ p.γ) (x : ℝ) :
    remark5ChiSigma p sigma ≤
      c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x := by
  have _ := hsigma
  have hm_pos : 0 < p.m := lt_of_lt_of_le zero_lt_one p.hm
  have hUm_nn : 0 ≤ (U x) ^ (p.m - 1) := Real.rpow_nonneg (hU_nn x) _
  have hUm_le : (U x) ^ (p.m - 1) ≤ (MChi p) ^ (p.m - 1) :=
    Real.rpow_le_rpow (hU_nn x) (hU_le x) (by linarith [p.hm])
  have hMpow_nn : 0 ≤ (MChi p) ^ p.γ := Real.rpow_nonneg hMChi_pos.le _
  have hMpow_nn2 : 0 ≤ (MChi p) ^ (p.m - 1) := Real.rpow_nonneg hMChi_pos.le _
  -- |χ * m * U^{m-1} * V'| ≤ m * |χ| * MChi^{m+γ-1}
  have hbound_prod : |p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x| ≤
      p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1) := by
    have hkey : (U x) ^ (p.m - 1) * |deriv V x| ≤
        (MChi p) ^ (p.m + p.γ - 1) := by
      have hprod_le : (U x) ^ (p.m - 1) * |deriv V x| ≤
          (MChi p) ^ (p.m - 1) * (MChi p) ^ p.γ :=
        mul_le_mul hUm_le (hV'_abs x) (abs_nonneg _) hMpow_nn2
      have hM_eq : (MChi p) ^ (p.m - 1) * (MChi p) ^ p.γ =
          (MChi p) ^ (p.m + p.γ - 1) := by
        rw [← Real.rpow_add hMChi_pos]; ring_nf
      linarith
    calc |p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x|
        = |p.χ| * p.m * ((U x) ^ (p.m - 1) * |deriv V x|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hm_pos,
              abs_of_nonneg hUm_nn]; ring
      _ ≤ |p.χ| * p.m * ((MChi p) ^ (p.m + p.γ - 1)) :=
            mul_le_mul_of_nonneg_left hkey
              (mul_nonneg (abs_nonneg _) hm_pos.le)
      _ = p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1) := by ring
  have hspeed2 : p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1) + remark5ChiSigma p sigma < c :=
    hspeed.gt_second
  have hX_le_abs : p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x ≤
      |p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x| := le_abs_self _
  linarith [hX_le_abs, hbound_prod, hspeed2]

/-- Source upper bound: |χU^m(V-U^γ) - U(1-U^α)| ≤ M'. -/
theorem wave_source_upper_bound
    {p : CMParams} {U V : ℝ → ℝ}
    (hU_nn : ∀ x, 0 ≤ U x) (hU_le : ∀ x, U x ≤ MChi p)
    (hMChi_pos : 0 < MChi p) (hMChi_ge_one : 1 ≤ MChi p)
    (hV_nn : ∀ x, 0 ≤ V x)
    (hV_abs : ∀ x, |V x| ≤ (MChi p) ^ p.γ) (x : ℝ) :
    |p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) -
        U x * (1 - (U x) ^ p.α)| ≤ remark51MPrime p := by
  have hm_pos : 0 < p.m := lt_of_lt_of_le zero_lt_one p.hm
  have hα_pos : 0 < p.α := lt_of_lt_of_le zero_lt_one p.hα
  have hγ_pos : 0 < p.γ := lt_of_lt_of_le zero_lt_one p.hγ
  have hMChi_pow_nn : ∀ r : ℝ, 0 ≤ (MChi p) ^ r := fun r =>
    Real.rpow_nonneg hMChi_pos.le _
  have hUγ_nn : 0 ≤ (U x) ^ p.γ := Real.rpow_nonneg (hU_nn x) _
  have hUγ_le : (U x) ^ p.γ ≤ (MChi p) ^ p.γ :=
    Real.rpow_le_rpow (hU_nn x) (hU_le x) hγ_pos.le
  have hUm_nn : 0 ≤ (U x) ^ p.m := Real.rpow_nonneg (hU_nn x) _
  have hUm_le : (U x) ^ p.m ≤ (MChi p) ^ p.m :=
    Real.rpow_le_rpow (hU_nn x) (hU_le x) hm_pos.le
  have hUα_nn : 0 ≤ (U x) ^ p.α := Real.rpow_nonneg (hU_nn x) _
  have hUα_le : (U x) ^ p.α ≤ (MChi p) ^ p.α :=
    Real.rpow_le_rpow (hU_nn x) (hU_le x) hα_pos.le
  have hMα_ge_one : 1 ≤ (MChi p) ^ p.α :=
    Real.one_le_rpow hMChi_ge_one hα_pos.le
  -- |V - U^γ| ≤ MChi^γ (using V ≥ 0 and V ≤ MChi^γ, similarly for U^γ)
  have hV_le : V x ≤ (MChi p) ^ p.γ := by
    have := (abs_le.mp (hV_abs x)).2; linarith
  have hVUγ_abs : |V x - (U x) ^ p.γ| ≤ (MChi p) ^ p.γ := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [hV_nn x, hUγ_le]
    · linarith [hV_le, hUγ_nn]
  -- |χ * U^m * (V - U^γ)| ≤ |χ| * MChi^{m+γ}
  have hchem : |p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ)| ≤
      |p.χ| * (MChi p) ^ (p.m + p.γ) := by
    have hUm_VUγ : (U x) ^ p.m * |V x - (U x) ^ p.γ| ≤
        (MChi p) ^ (p.m + p.γ) := by
      have hprod : (U x) ^ p.m * |V x - (U x) ^ p.γ| ≤
          (MChi p) ^ p.m * (MChi p) ^ p.γ :=
        mul_le_mul hUm_le hVUγ_abs (abs_nonneg _) (hMChi_pow_nn _)
      have hM_eq : (MChi p) ^ p.m * (MChi p) ^ p.γ =
          (MChi p) ^ (p.m + p.γ) := (Real.rpow_add hMChi_pos _ _).symm
      linarith
    calc |p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ)|
        = |p.χ| * ((U x) ^ p.m * |V x - (U x) ^ p.γ|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hUm_nn]; ring
      _ ≤ |p.χ| * (MChi p) ^ (p.m + p.γ) :=
          mul_le_mul_of_nonneg_left hUm_VUγ (abs_nonneg _)
  -- |U(1-U^α)| ≤ MChi^{1+α}
  have hreact : |U x * (1 - (U x) ^ p.α)| ≤ (MChi p) ^ (1 + p.α) := by
    have h1Uα_abs : |1 - (U x) ^ p.α| ≤ (MChi p) ^ p.α := by
      rw [abs_le]; constructor <;> linarith
    have hU_h : U x * |1 - (U x) ^ p.α| ≤ (MChi p) ^ (1 + p.α) := by
      have : U x * |1 - (U x) ^ p.α| ≤ MChi p * (MChi p) ^ p.α :=
        mul_le_mul (hU_le x) h1Uα_abs (abs_nonneg _) hMChi_pos.le
      have hM_eq : MChi p * (MChi p) ^ p.α = (MChi p) ^ (1 + p.α) := by
        rw [Real.rpow_add hMChi_pos, Real.rpow_one]
      linarith
    rw [abs_mul, abs_of_nonneg (hU_nn x)]; exact hU_h
  unfold remark51MPrime
  calc |p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) -
          U x * (1 - (U x) ^ p.α)|
      ≤ |p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ)| +
          |U x * (1 - (U x) ^ p.α)| := abs_sub _ _
    _ ≤ |p.χ| * (MChi p) ^ (p.m + p.γ) + (MChi p) ^ (1 + p.α) := by linarith

/-- Smooth version of Remark 5.1 Part 1: bound |U'| globally.
The smoothness assumptions are typically derivable from the existence
construction (Schauder), but `IsTravelingWave` alone does not include
them. -/
theorem remark_5_1_smooth_part1
    (p : CMParams) (c sigma : ℝ)
    (hsigma : 0 < sigma) (hχ : p.χ ≠ 0)
    (hspeed : remark5SpeedCondition p c sigma)
    (U V : ℝ → ℝ)
    (hTW : IsTravelingWave p c U V) (hbound : HasWaveUpperTailBound p c U)
    (hU_diff : ∀ x, DifferentiableAt ℝ U x)
    (hVderiv_diff : ∀ x, DifferentiableAt ℝ (deriv V) x)
    (hderiv_U_cont : Continuous (deriv U))
    (hderiv_U_diff : Differentiable ℝ (deriv U))
    (hderiv_U_tendszero :
      Tendsto (deriv U) atTop (𝓝 0) ∧ Tendsto (deriv U) atBot (𝓝 0))
    (hV_nn : ∀ x, 0 ≤ V x)
    (hV_bound : ∀ x, |V x| ≤ (MChi p) ^ p.γ ∧
        |deriv V x| ≤ (MChi p) ^ p.γ) :
    ∀ x, |deriv U x| ≤ remark51MPrime p / (remark5ChiSigma p sigma) := by
  have hMChi_pos : 0 < MChi p :=
    lt_of_lt_of_le (hbound.pos 0) (hbound.le_MChi 0)
  have hχσ_pos : 0 < remark5ChiSigma p sigma := remark5ChiSigma_pos sigma hχ
  have hMChi_ge_one : 1 ≤ MChi p := MChi_ge_one_of_travelingWave hTW hbound
  have hU_nn : ∀ x, 0 ≤ U x := fun x => (hbound.pos x).le
  have hU_le : ∀ x, U x ≤ MChi p := fun x => hbound.le_MChi x
  set a : ℝ → ℝ := fun x => c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x
    with ha_def
  set g : ℝ → ℝ := fun x =>
    p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) - U x * (1 - (U x) ^ p.α)
    with hg_def
  have ha_lb : ∀ x, remark5ChiSigma p sigma ≤ a x := fun x =>
    wave_drift_lower_bound hsigma hspeed hU_nn hU_le hMChi_pos
      (fun y => (hV_bound y).2) x
  have hg_ub : ∀ x, |g x| ≤ remark51MPrime p := fun x =>
    wave_source_upper_bound hU_nn hU_le hMChi_pos hMChi_ge_one hV_nn
      (fun y => (hV_bound y).1) x
  have hM'_nn : 0 ≤ remark51MPrime p := by
    unfold remark51MPrime
    exact add_nonneg (mul_nonneg (abs_nonneg _)
      (Real.rpow_nonneg hMChi_pos.le _))
      (Real.rpow_nonneg hMChi_pos.le _)
  -- ODE identity: (deriv U)' = -a · deriv U + g
  have hode : ∀ x, deriv (deriv U) x = -a x * deriv U x + g x := by
    intro x
    have hchem := wave_chemotaxis_deriv_expand p (hU_diff x)
      (hVderiv_diff x) (hU_nn x)
      (by have := hTW.ode_V x; linarith)
    have hode_U_x := hTW.ode_U x
    rw [hchem] at hode_U_x
    have hiD2 : iteratedDeriv 2 U x = deriv (deriv U) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
        iteratedDeriv_one]
    rw [hiD2] at hode_U_x
    simp only [ha_def, hg_def]
    linarith
  -- Apply first_order_ode_sup_bound
  exact first_order_ode_sup_bound hχσ_pos hM'_nn ha_lb hg_ub hode
    hderiv_U_tendszero.1 hderiv_U_tendszero.2
    hderiv_U_cont hderiv_U_diff

/-- Regularity hypotheses for traveling waves needed by Remark 5.1.
These follow from ODE bootstrap and Lemma 5.1 signal estimates,
but are not part of the bare `IsTravelingWave` structure. -/
structure TravelingWaveRegularity
    (p : CMParams) (c : ℝ) (U V : ℝ → ℝ) : Prop where
  U_diff : ∀ x, DifferentiableAt ℝ U x
  U_cont : Continuous U
  V_diff : ∀ x, DifferentiableAt ℝ V x
  V_deriv_diff : ∀ x, DifferentiableAt ℝ (deriv V) x
  deriv_U_cont : Continuous (deriv U)
  deriv_U_diff : Differentiable ℝ (deriv U)
  deriv_U_tendszero :
    Tendsto (deriv U) atTop (𝓝 0) ∧ Tendsto (deriv U) atBot (𝓝 0)
  V_nn : ∀ x, 0 ≤ V x
  V_bound : ∀ x, |V x| ≤ (MChi p) ^ p.γ ∧
      |deriv V x| ≤ (MChi p) ^ p.γ

/-- Duhamel bound for first-order linear ODE v' = -a·v + g with a ≥ a₀ > 0
and |g| ≤ G: for x ≥ x₀, |v(x)| ≤ |v(x₀)|·exp(-a₀(x-x₀)) + (G/a₀)·(1 - exp(-a₀(x-x₀))).

Proof uses Mathlib's `le_gronwallBound_of_liminf_deriv_right_le` applied
to f = |v| with right-slope bound -a₀·|v| + G. Slope bound by case
analysis on sign of v(y):
- v(y) > 0: |v| = v in right neighborhood, slope → v'(y) ≤ -a₀·|v y| + G.
- v(y) < 0: |v| = -v in right neighborhood, slope → -v'(y) ≤ -a₀·|v y| + G.
- v(y) = 0: |v(z)| = |slope of v · (z-y) + o(z-y)|, slope → |v'(y)| = |g(y)| ≤ G.
-/
theorem first_order_ode_duhamel_bound_on_Icc
    {v a g : ℝ → ℝ} {a₀ G : ℝ} (x₀ x_target : ℝ)
    (ha₀ : 0 < a₀) (hG : 0 ≤ G)
    (ha : ∀ y ∈ Set.Icc x₀ x_target, a₀ ≤ a y)
    (hg : ∀ y ∈ Set.Icc x₀ x_target, |g y| ≤ G)
    (hode : ∀ y ∈ Set.Icc x₀ x_target,
      deriv v y = -a y * v y + g y)
    (hv_diff : Differentiable ℝ v)
    (hx_target : x₀ ≤ x_target) :
    |v x_target| ≤ |v x₀| * Real.exp (-a₀ * (x_target - x₀)) +
        G / a₀ * (1 - Real.exp (-a₀ * (x_target - x₀))) := by
  have _ := hG
  set f : ℝ → ℝ := fun y => |v y|
  set f_bnd : ℝ → ℝ := fun y => -a₀ * |v y| + G
  have hf_cont : ContinuousOn f (Set.Icc x₀ x_target) :=
    hv_diff.continuous.norm.continuousOn
  have ha_f : f x₀ ≤ |v x₀| := le_refl _
  have hbound : ∀ y ∈ Set.Ico x₀ x_target, f_bnd y ≤ -a₀ * f y + G :=
    fun y _ => le_refl _
  have hslope : ∀ y ∈ Set.Ico x₀ x_target, ∀ r, f_bnd y < r →
      ∃ᶠ z in 𝓝[>] y, (z - y)⁻¹ * (f z - f y) < r := by
    intro y hy r hr
    have hyIcc : y ∈ Set.Icc x₀ x_target := ⟨hy.1, hy.2.le⟩
    have hv_y_at : HasDerivAt v (deriv v y) y := (hv_diff y).hasDerivAt
    have hv_y_eq : deriv v y = -a y * v y + g y := hode y hyIcc
    rcases lt_trichotomy (v y) 0 with hvy_neg | hvy_zero | hvy_pos
    · -- v y < 0
      have habs_at : HasDerivAt (fun z => |v z|) (-deriv v y) y := by
        have := (hasDerivAt_abs_neg hvy_neg).comp y hv_y_at
        have hsimpa := this
        first
          | exact hsimpa
          | (have hsimpa := hsimpa; simp only [neg_mul, one_mul] at hsimpa ⊢; exact hsimpa)
      have hbound_val : -deriv v y ≤ f_bnd y := by
        rw [hv_y_eq]
        have habs_vy : |v y| = -v y := abs_of_neg hvy_neg
        have hg_neg : -g y ≤ G := neg_le_abs (g y) |>.trans (hg y hyIcc)
        change -(-a y * v y + g y) ≤ -a₀ * |v y| + G
        rw [habs_vy]
        nlinarith [ha y hyIcc]
      have hslope_tendsto := habs_at.hasDerivWithinAt (s := Set.Ici y)
      have := hslope_tendsto.liminf_right_slope_le
        (lt_of_le_of_lt hbound_val hr)
      exact this.mono fun z hz => by
        rw [slope] at hz; simpa [f, sub_smul, smul_eq_mul] using hz
    · -- v y = 0
      have hv_y_eq' : deriv v y = g y := by rw [hv_y_eq, hvy_zero]; ring
      have hvy_abs_zero : |v y| = 0 := by rw [hvy_zero]; exact abs_zero
      have hf_bnd_eq : f_bnd y = G := by
        change -a₀ * |v y| + G = G
        rw [hvy_abs_zero]; ring
      rw [hf_bnd_eq] at hr
      have habs_lt : |deriv v y| < r := by
        rw [hv_y_eq']; exact lt_of_le_of_lt (hg y hyIcc) hr
      have hv_y_within : HasDerivWithinAt v (deriv v y) (Set.Ici y) y :=
        hv_y_at.hasDerivWithinAt
      have hnorm_slope : ∀ᶠ z in 𝓝[Set.Ici y] y,
          ‖z - y‖⁻¹ * ‖v z - v y‖ < r := by
        apply hv_y_within.limsup_norm_slope_le
        rw [Real.norm_eq_abs]; exact habs_lt
      have h_ev : ∀ᶠ z in 𝓝[Set.Ioi y] y,
          (z - y)⁻¹ * (f z - f y) < r := by
        have hsub : 𝓝[Set.Ioi y] y ≤ 𝓝[Set.Ici y] y :=
          nhdsWithin_mono _ Set.Ioi_subset_Ici_self
        have hnorm_slope' : ∀ᶠ z in 𝓝[Set.Ioi y] y,
            ‖z - y‖⁻¹ * ‖v z - v y‖ < r := Filter.Eventually.filter_mono hsub hnorm_slope
        filter_upwards [hnorm_slope',
          self_mem_nhdsWithin (s := Set.Ioi y) (a := y)] with z hz hz_in
        have hzy : 0 < z - y := by
          have : y < z := hz_in
          linarith
        have hnorm_zy : ‖z - y‖ = z - y := by
          rw [Real.norm_eq_abs, abs_of_pos hzy]
        have hvz_minus : v z - v y = v z := by rw [hvy_zero]; ring
        have hnorm_vzy : ‖v z - v y‖ = |v z| := by
          rw [hvz_minus]; rfl
        rw [hnorm_zy, hnorm_vzy] at hz
        change (z - y)⁻¹ * (f z - f y) < r
        change (z - y)⁻¹ * (|v z| - |v y|) < r
        rw [hvy_abs_zero, sub_zero]
        exact hz
      exact h_ev.frequently
    · -- v y > 0
      have habs_at : HasDerivAt (fun z => |v z|) (deriv v y) y := by
        have := (hasDerivAt_abs_pos hvy_pos).comp y hv_y_at
        have hsimpa := this
        first
          | exact hsimpa
          | (have hsimpa := hsimpa; simp only [one_mul] at hsimpa ⊢; exact hsimpa)
      have hbound_val : deriv v y ≤ f_bnd y := by
        rw [hv_y_eq]
        have habs_vy : |v y| = v y := abs_of_pos hvy_pos
        have hg_pos : g y ≤ G := (le_abs_self _).trans (hg y hyIcc)
        change -a y * v y + g y ≤ -a₀ * |v y| + G
        rw [habs_vy]
        nlinarith [ha y hyIcc]
      have hslope_tendsto := habs_at.hasDerivWithinAt (s := Set.Ici y)
      have := hslope_tendsto.liminf_right_slope_le
        (lt_of_le_of_lt hbound_val hr)
      exact this.mono fun z hz => by
        rw [slope] at hz; simpa [f, sub_smul, smul_eq_mul] using hz
  have hgronwall := le_gronwallBound_of_liminf_deriv_right_le
    hf_cont hslope ha_f hbound x_target ⟨hx_target, le_refl _⟩
  -- Convert gronwallBound form
  have hK_ne : (-a₀ : ℝ) ≠ 0 := by linarith
  rw [gronwallBound_of_K_ne_0 hK_ne] at hgronwall
  change f x_target ≤ |v x₀| * Real.exp (-a₀ * (x_target - x₀)) +
      G / a₀ * (1 - Real.exp (-a₀ * (x_target - x₀)))
  have hsimp : G / (-a₀) * (Real.exp (-a₀ * (x_target - x₀)) - 1) =
      G / a₀ * (1 - Real.exp (-a₀ * (x_target - x₀))) := by
    field_simp
    ring
  linarith [hgronwall, hsimp]

/-- For a traveling wave with regularity, the weighted derivative
w(x) := U'(x) · exp(κx) satisfies the first-order linear ODE
w'(x) = -(c - κ - χ·m·U^{m-1}·V')·w(x) + g_w(x)
where g_w(x) := (χ·U^m·(V - U^γ) - U·(1 - U^α))·exp(κx).

This is derived from the wave ODE iteratedDeriv 2 U + c·U' = χ·(U^m V')' - U(1-U^α)
and the product rule (deriv (U' · exp(κx)) = U'' · exp + κ · U' · exp). -/
theorem wave_weighted_derivative_ode
    (p : CMParams) (c : ℝ) (U V : ℝ → ℝ)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V) (x : ℝ) :
    deriv (fun y => deriv U y * Real.exp (kappa c * y)) x =
      -(c - kappa c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) *
        (deriv U x * Real.exp (kappa c * x)) +
      (p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) -
        U x * (1 - (U x) ^ p.α)) * Real.exp (kappa c * x) := by
  have hU_nn : ∀ y, 0 ≤ U y := fun y => le_of_lt (hTW.U_pos y)
  -- Exp derivative
  have hexp_at : HasDerivAt (fun y => Real.exp (kappa c * y))
      (kappa c * Real.exp (kappa c * x)) x := by
    have h1 : HasDerivAt (fun y => kappa c * y) (kappa c) x := by
      simpa using (hasDerivAt_id x).const_mul (kappa c)
    have h2 := h1.exp
    convert h2 using 1; ring
  -- deriv U at x via reg
  have hUd_at : HasDerivAt (deriv U) (deriv (deriv U) x) x :=
    (hreg.deriv_U_diff x).hasDerivAt
  -- Product rule for U' * exp
  have hw_at : HasDerivAt (fun y => deriv U y * Real.exp (kappa c * y))
      (deriv (deriv U) x * Real.exp (kappa c * x) +
       deriv U x * (kappa c * Real.exp (kappa c * x))) x := hUd_at.mul hexp_at
  -- Chemotaxis expansion
  have hchem := wave_chemotaxis_deriv_expand p (hreg.U_diff x)
    (hreg.V_deriv_diff x) (hU_nn x)
    (by have := hTW.ode_V x; linarith)
  have hiD2 : iteratedDeriv 2 U x = deriv (deriv U) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hode_U := hTW.ode_U x
  rw [hchem, hiD2] at hode_U
  -- Solve for deriv (deriv U) x
  have hdd : deriv (deriv U) x =
      -(c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) * deriv U x +
        (p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) -
          U x * (1 - (U x) ^ p.α)) := by linarith
  rw [hw_at.deriv, hdd]
  ring

/-- Global bound on the weighted source g_w(x) = g₀(x)·exp(κx).
For x ≤ 0: |g_w(x)| ≤ M'·exp(κx) ≤ M'.
For x ≥ 0: |g_w(x)| ≤ |χ|·(K_V+1) + 2, using exponential signal decay
of V (Lemma 5.1's hV_exp). -/
theorem wave_weighted_source_upper_bound_global
    {p : CMParams} {c : ℝ}
    {U V : ℝ → ℝ}
    (hU_nn : ∀ x, 0 ≤ U x) (hU_le : ∀ x, U x ≤ MChi p)
    (hMChi_pos : 0 < MChi p) (hMChi_ge_one : 1 ≤ MChi p)
    (hV_nn : ∀ x, 0 ≤ V x)
    (hV_abs : ∀ x, |V x| ≤ (MChi p) ^ p.γ)
    (hbound : HasWaveUpperTailBound p c U)
    (hV_exp : ∀ x, |V x| ≤ (1 / (1 - (kappa c) ^ 2 * p.γ ^ 2)) *
        Real.exp (-(kappa c) * p.γ * x))
    (hκ_pos : 0 < kappa c) :
    ∀ x,
      |(p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) -
        U x * (1 - (U x) ^ p.α)) * Real.exp (kappa c * x)| ≤
        max (remark51MPrime p) (max 0
          (|p.χ| * (1 / (1 - kappa c ^ 2 * p.γ ^ 2) + 1) + 2)) := by
  set g_w : ℝ → ℝ := fun x =>
    (p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) -
      U x * (1 - (U x) ^ p.α)) * Real.exp (kappa c * x)
  let K_V : ℝ := 1 / (1 - kappa c ^ 2 * p.γ ^ 2)
  let G_pos : ℝ := |p.χ| * (K_V + 1) + 2
  have hM'_nn : 0 ≤ remark51MPrime p := by
    unfold remark51MPrime
    exact add_nonneg (mul_nonneg (abs_nonneg _)
      (Real.rpow_nonneg hMChi_pos.le _))
      (Real.rpow_nonneg hMChi_pos.le _)
  intro x
  by_cases hx_nn : 0 ≤ x
  · -- x ≥ 0
    have hU_exp : U x ≤ Real.exp (-(kappa c) * x) := hbound.le_exp x
    have hV_bound_exp := hV_exp x
    have hexp_nn : 0 ≤ Real.exp (kappa c * x) := (Real.exp_pos _).le
    have hm_pos : 0 < p.m := lt_of_lt_of_le zero_lt_one p.hm
    have hγ_pos : 0 < p.γ := lt_of_lt_of_le zero_lt_one p.hγ
    have hα_pos : 0 < p.α := lt_of_lt_of_le zero_lt_one p.hα
    have hU_nn_x : 0 ≤ U x := hU_nn x
    -- U^m ≤ exp(-κmx), U^γ ≤ exp(-κγx)
    have hUm_bound : (U x) ^ p.m ≤ Real.exp (-(kappa c * p.m * x)) := by
      have h1 : (U x) ^ p.m ≤ (Real.exp (-(kappa c) * x)) ^ p.m :=
        Real.rpow_le_rpow hU_nn_x hU_exp hm_pos.le
      have h2 : (Real.exp (-(kappa c) * x)) ^ p.m =
          Real.exp (-(kappa c * p.m * x)) := by
        rw [← Real.exp_mul]; ring_nf
      rw [← h2]; exact h1
    have hUγ_bound : (U x) ^ p.γ ≤ Real.exp (-(kappa c * p.γ * x)) := by
      have h1 : (U x) ^ p.γ ≤ (Real.exp (-(kappa c) * x)) ^ p.γ :=
        Real.rpow_le_rpow hU_nn_x hU_exp hγ_pos.le
      have h2 : (Real.exp (-(kappa c) * x)) ^ p.γ =
          Real.exp (-(kappa c * p.γ * x)) := by
        rw [← Real.exp_mul]; ring_nf
      rw [← h2]; exact h1
    have hK_V_nn : 0 ≤ K_V := by
      have h := hV_exp 0
      have hzero : -kappa c * p.γ * 0 = 0 := by ring
      rw [hzero, Real.exp_zero, mul_one] at h
      exact le_trans (abs_nonneg _) h
    have hKV1_nn : 0 ≤ K_V + 1 := by linarith
    have hUm_nn : 0 ≤ (U x) ^ p.m := Real.rpow_nonneg hU_nn_x _
    have hUγ_nn : 0 ≤ (U x) ^ p.γ := Real.rpow_nonneg hU_nn_x _
    have hUγ_le_exp : (U x) ^ p.γ ≤ Real.exp (-(kappa c) * p.γ * x) := by
      have h_eq : -(kappa c * p.γ * x) = -(kappa c) * p.γ * x := by ring
      rw [← h_eq]; exact hUγ_bound
    have hUm_le_exp : (U x) ^ p.m ≤ Real.exp (-(kappa c) * p.m * x) := by
      have h_eq : -(kappa c * p.m * x) = -(kappa c) * p.m * x := by ring
      rw [← h_eq]; exact hUm_bound
    have hV_minus_bound : |V x - (U x) ^ p.γ| ≤
        (K_V + 1) * Real.exp (-(kappa c) * p.γ * x) := by
      calc |V x - (U x) ^ p.γ|
          ≤ |V x| + |(U x) ^ p.γ| := abs_sub _ _
        _ = |V x| + (U x) ^ p.γ := by rw [abs_of_nonneg hUγ_nn]
        _ ≤ K_V * Real.exp (-(kappa c) * p.γ * x) +
            Real.exp (-(kappa c) * p.γ * x) := by
            linarith [hV_bound_exp, hUγ_le_exp]
        _ = (K_V + 1) * Real.exp (-(kappa c) * p.γ * x) := by ring
    have hexp_chain : (U x) ^ p.m *
        ((K_V + 1) * Real.exp (-(kappa c) * p.γ * x)) *
        Real.exp (kappa c * x) ≤ K_V + 1 := by
      have hcombine : (U x) ^ p.m *
          ((K_V + 1) * Real.exp (-(kappa c) * p.γ * x)) *
          Real.exp (kappa c * x) ≤
          Real.exp (-(kappa c) * p.m * x) *
          ((K_V + 1) * Real.exp (-(kappa c) * p.γ * x)) *
          Real.exp (kappa c * x) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hUm_le_exp
            (mul_nonneg hKV1_nn (Real.exp_pos _).le))
          (Real.exp_pos _).le
      have hexp_collapse : Real.exp (-(kappa c) * p.m * x) *
          ((K_V + 1) * Real.exp (-(kappa c) * p.γ * x)) *
          Real.exp (kappa c * x) =
          (K_V + 1) * Real.exp ((1 - p.m - p.γ) * kappa c * x) := by
        rw [show -(kappa c) * p.m * x = -(kappa c * p.m * x) from by ring,
            show -(kappa c) * p.γ * x = -(kappa c * p.γ * x) from by ring]
        rw [show Real.exp (-(kappa c * p.m * x)) *
                ((K_V + 1) * Real.exp (-(kappa c * p.γ * x))) *
                Real.exp (kappa c * x) =
                (K_V + 1) *
                (Real.exp (-(kappa c * p.m * x)) *
                 Real.exp (-(kappa c * p.γ * x)) *
                 Real.exp (kappa c * x)) from by ring]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring_nf
      rw [hexp_collapse] at hcombine
      have hexp_le_one : Real.exp ((1 - p.m - p.γ) * kappa c * x) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hmγ : 1 - p.m - p.γ ≤ 0 := by linarith [p.hm, p.hγ]
        have h1 : (1 - p.m - p.γ) * kappa c ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hmγ hκ_pos.le
        exact mul_nonpos_of_nonpos_of_nonneg h1 hx_nn
      have : (K_V + 1) * Real.exp ((1 - p.m - p.γ) * kappa c * x) ≤
          (K_V + 1) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le_one hKV1_nn
      linarith
    have hT1 : |p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ)| *
        Real.exp (kappa c * x) ≤ |p.χ| * (K_V + 1) := by
      have habs_rewrite : |p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ)| =
          |p.χ| * (U x) ^ p.m * |V x - (U x) ^ p.γ| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hUm_nn]
      rw [habs_rewrite]
      calc |p.χ| * (U x) ^ p.m * |V x - (U x) ^ p.γ| * Real.exp (kappa c * x)
          ≤ |p.χ| * (U x) ^ p.m *
              ((K_V + 1) * Real.exp (-(kappa c) * p.γ * x)) *
              Real.exp (kappa c * x) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            apply mul_le_mul_of_nonneg_left hV_minus_bound
            exact mul_nonneg (abs_nonneg _) hUm_nn
        _ = |p.χ| * ((U x) ^ p.m *
              ((K_V + 1) * Real.exp (-(kappa c) * p.γ * x)) *
              Real.exp (kappa c * x)) := by ring
        _ ≤ |p.χ| * (K_V + 1) :=
            mul_le_mul_of_nonneg_left hexp_chain (abs_nonneg _)
    have hUα_nn : 0 ≤ (U x) ^ p.α := Real.rpow_nonneg hU_nn_x _
    have hUα_le_one : (U x) ^ p.α ≤ 1 := by
      have hU_le_one : U x ≤ 1 := by
        have h := hbound.le_exp x
        have : Real.exp (-(kappa c) * x) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hk : 0 ≤ kappa c := hκ_pos.le
          nlinarith [hx_nn]
        linarith
      exact Real.rpow_le_one hU_nn_x hU_le_one hα_pos.le
    have h1Uα_abs : |1 - (U x) ^ p.α| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    have hT2 : |U x * (1 - (U x) ^ p.α)| * Real.exp (kappa c * x) ≤ 2 := by
      have hU_x_le : U x ≤ Real.exp (-(kappa c) * x) := hbound.le_exp x
      have hU_exp_eq : Real.exp (-(kappa c) * x) * Real.exp (kappa c * x) = 1 := by
        rw [← Real.exp_add]
        rw [show -(kappa c) * x + kappa c * x = 0 from by ring, Real.exp_zero]
      calc |U x * (1 - (U x) ^ p.α)| * Real.exp (kappa c * x)
          = U x * |1 - (U x) ^ p.α| * Real.exp (kappa c * x) := by
            rw [abs_mul, abs_of_nonneg hU_nn_x]
        _ ≤ U x * 2 * Real.exp (kappa c * x) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1Uα_abs hU_nn_x)
              (Real.exp_pos _).le
        _ = 2 * (U x * Real.exp (kappa c * x)) := by ring
        _ ≤ 2 * (Real.exp (-(kappa c) * x) * Real.exp (kappa c * x)) := by
            apply mul_le_mul_of_nonneg_left
            · exact mul_le_mul_of_nonneg_right hU_x_le (Real.exp_pos _).le
            · norm_num
        _ = 2 * 1 := by rw [hU_exp_eq]
        _ = 2 := by ring
    change |g_w x| ≤ max (remark51MPrime p) (max 0 G_pos)
    have hg_w_G_pos : |g_w x| ≤ G_pos := by
      change |(p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) -
            U x * (1 - (U x) ^ p.α)) * Real.exp (kappa c * x)| ≤
          |p.χ| * (K_V + 1) + 2
      calc |(p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) -
              U x * (1 - (U x) ^ p.α)) * Real.exp (kappa c * x)|
          = |p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) -
              U x * (1 - (U x) ^ p.α)| *
            Real.exp (kappa c * x) := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ (|p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ)| +
              |U x * (1 - (U x) ^ p.α)|) * Real.exp (kappa c * x) :=
            mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le
        _ = |p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ)| * Real.exp (kappa c * x) +
            |U x * (1 - (U x) ^ p.α)| * Real.exp (kappa c * x) := by ring
        _ ≤ |p.χ| * (K_V + 1) + 2 := by linarith
    calc |g_w x|
        ≤ G_pos := hg_w_G_pos
      _ ≤ max 0 G_pos := le_max_right _ _
      _ ≤ max (remark51MPrime p) (max 0 G_pos) := le_max_right _ _
  · -- x < 0: |g_w(x)| ≤ M' (via exp(κx) ≤ 1)
    push Not at hx_nn
    have hsource := wave_source_upper_bound hU_nn hU_le hMChi_pos
      hMChi_ge_one hV_nn hV_abs x
    have hexp_le_one : Real.exp (kappa c * x) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : kappa c * x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hκ_pos.le hx_nn.le
      exact this
    change |g_w x| ≤ max (remark51MPrime p) (max 0 G_pos)
    have hg_w_eq : |g_w x| =
        |p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) -
          U x * (1 - (U x) ^ p.α)| * Real.exp (kappa c * x) := by
      change |(_) * Real.exp (kappa c * x)| = _
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |g_w x|
        = |p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) -
            U x * (1 - (U x) ^ p.α)| * Real.exp (kappa c * x) := hg_w_eq
      _ ≤ remark51MPrime p * Real.exp (kappa c * x) :=
          mul_le_mul_of_nonneg_right hsource (Real.exp_pos _).le
      _ ≤ remark51MPrime p * 1 :=
          mul_le_mul_of_nonneg_left hexp_le_one hM'_nn
      _ = remark51MPrime p := by ring
      _ ≤ max (remark51MPrime p) (max 0 G_pos) := le_max_left _ _

/-- Uniqueness of bounded solutions of W'' = W on ℝ.

If W is C² with W''(x) = W(x) for all x, and both W and W' are bounded,
then W ≡ 0.

Proof: Define u(x) := (W(x) + W'(x))·e^{-x}. Compute deriv u = 0 from
W'' = W, so u is constant. From u(x) = u(0) and u(x) = (W+W')·e^{-x},
get W(x) + W'(x) = u(0)·e^x. Boundedness of W + W' at x → +∞ forces
u(0) = 0, so W + W' ≡ 0. Symmetric argument with v(x) := (W-W')·e^x
gives W - W' ≡ 0. Hence W ≡ 0. -/
theorem bounded_solution_unique_of_iteratedDeriv_two_eq
    {W : ℝ → ℝ}
    (hW_diff : Differentiable ℝ W)
    (hW'_diff : Differentiable ℝ (deriv W))
    (hW_eq : ∀ x, deriv (deriv W) x = W x)
    (hW_bdd : ∃ M : ℝ, ∀ x, |W x| ≤ M)
    (hW'_bdd : ∃ M : ℝ, ∀ x, |deriv W x| ≤ M) :
    ∀ x, W x = 0 := by
  -- Step 1: define u(x) = (W(x) + W'(x))·e^{-x}
  set u : ℝ → ℝ := fun x => (W x + deriv W x) * Real.exp (-x) with hu_def
  -- Step 2: deriv u x = 0 (from W'' = W and chain rule)
  have hexp_neg_at : ∀ x, HasDerivAt (fun y => Real.exp (-y))
      (-Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun y => -y) (-1 : ℝ) x := by
      have hsimpa := (hasDerivAt_id x).neg
      exact hsimpa
    convert h1.exp using 1; ring
  have hexp_neg_diff : Differentiable ℝ (fun y => Real.exp (-y)) :=
    fun x => (hexp_neg_at x).differentiableAt
  have hu_diff : Differentiable ℝ u :=
    fun x => ((hW_diff x).add (hW'_diff x)).mul (hexp_neg_diff x)
  have hu_deriv : ∀ x, deriv u x = 0 := by
    intro x
    have hWplus_at : HasDerivAt (fun y => W y + deriv W y)
        (deriv W x + deriv (deriv W) x) x :=
      (hW_diff x).hasDerivAt.add (hW'_diff x).hasDerivAt
    have hu_at : HasDerivAt u
        ((deriv W x + deriv (deriv W) x) * Real.exp (-x) +
         (W x + deriv W x) * (-Real.exp (-x))) x :=
      hWplus_at.mul (hexp_neg_at x)
    rw [hu_at.deriv, hW_eq x]
    ring
  -- Step 3: u is constant
  have hu_const : ∀ x, u x = u 0 :=
    fun x => is_const_of_deriv_eq_zero hu_diff hu_deriv x 0
  -- Step 4: u(x) = u(0) implies W(x) + W'(x) = u(0)·e^x
  have hWW' : ∀ x, W x + deriv W x = u 0 * Real.exp x := by
    intro x
    have h_eq : (W x + deriv W x) * Real.exp (-x) = u 0 := hu_const x
    have hexp_inv_mul : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc W x + deriv W x
        = (W x + deriv W x) * 1 := by ring
      _ = (W x + deriv W x) * (Real.exp (-x) * Real.exp x) := by
          rw [hexp_inv_mul]
      _ = ((W x + deriv W x) * Real.exp (-x)) * Real.exp x := by ring
      _ = u 0 * Real.exp x := by rw [h_eq]
  -- Step 5: boundedness of W + W' at +∞ forces u(0) = 0
  have hu0_zero : u 0 = 0 := by
    by_contra hu0_ne
    -- u 0 ≠ 0. Then |W + W'| = |u 0| · exp x grows unboundedly.
    obtain ⟨MW, hMW⟩ := hW_bdd
    obtain ⟨MW', hMW'⟩ := hW'_bdd
    -- |W + W'| ≤ MW + MW' globally
    have hWW'_bdd : ∀ x, |W x + deriv W x| ≤ MW + MW' := fun x => by
      have h1 : |W x + deriv W x| ≤ |W x| + |deriv W x| := abs_add_le _ _
      linarith [hMW x, hMW' x]
    -- Pick x large enough that |u 0| · exp x > MW + MW'
    have hu0_pos : 0 < |u 0| := abs_pos.mpr hu0_ne
    -- exp grows to ∞, so eventually exp x > (MW+MW')/|u 0|
    have hMW_nn : 0 ≤ MW + MW' := by
      have := hMW 0; have := hMW' 0
      linarith [abs_nonneg (W 0), abs_nonneg (deriv W 0)]
    have hgoal : ∃ x : ℝ, (MW + MW') / |u 0| < Real.exp x := by
      have := Real.tendsto_exp_atTop
      obtain ⟨x, hx⟩ := (this.eventually_gt_atTop ((MW + MW') / |u 0|)).exists
      exact ⟨x, hx⟩
    obtain ⟨x, hx⟩ := hgoal
    have h1 : MW + MW' < |u 0| * Real.exp x := by
      rw [div_lt_iff₀ hu0_pos] at hx
      linarith
    -- But W + W' = u 0 · exp x, so |W + W'| = |u 0| · exp x
    have h2 : |W x + deriv W x| = |u 0| * Real.exp x := by
      rw [hWW' x, abs_mul, abs_of_pos (Real.exp_pos _)]
    -- Combining: MW + MW' < |W x + deriv W x| ≤ MW + MW'. Contradiction.
    linarith [hWW'_bdd x, h2, h1]
  -- Step 6: W + W' ≡ 0
  have hWW'_zero : ∀ x, W x + deriv W x = 0 := fun x => by
    rw [hWW' x, hu0_zero]; simp
  -- Step 7: symmetric argument with v(x) = (W - W')·e^x gives W - W' ≡ 0
  set v : ℝ → ℝ := fun x => (W x - deriv W x) * Real.exp x with hv_def
  have hexp_at : ∀ x, HasDerivAt (fun y => Real.exp y) (Real.exp x) x :=
    fun x => Real.hasDerivAt_exp x
  have hv_diff : Differentiable ℝ v :=
    fun x => ((hW_diff x).sub (hW'_diff x)).mul (hexp_at x).differentiableAt
  have hv_deriv : ∀ x, deriv v x = 0 := by
    intro x
    have hWminus_at : HasDerivAt (fun y => W y - deriv W y)
        (deriv W x - deriv (deriv W) x) x :=
      (hW_diff x).hasDerivAt.sub (hW'_diff x).hasDerivAt
    have hv_at : HasDerivAt v
        ((deriv W x - deriv (deriv W) x) * Real.exp x +
         (W x - deriv W x) * Real.exp x) x :=
      hWminus_at.mul (hexp_at x)
    rw [hv_at.deriv, hW_eq x]
    ring
  have hv_const : ∀ x, v x = v 0 :=
    fun x => is_const_of_deriv_eq_zero hv_diff hv_deriv x 0
  have hWmW'_eq : ∀ x, W x - deriv W x = v 0 * Real.exp (-x) := by
    intro x
    have h_eq : (W x - deriv W x) * Real.exp x = v 0 := hv_const x
    have hexp_inv_mul : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc W x - deriv W x
        = (W x - deriv W x) * 1 := by ring
      _ = (W x - deriv W x) * (Real.exp x * Real.exp (-x)) := by
          rw [hexp_inv_mul]
      _ = ((W x - deriv W x) * Real.exp x) * Real.exp (-x) := by ring
      _ = v 0 * Real.exp (-x) := by rw [h_eq]
  have hv0_zero : v 0 = 0 := by
    by_contra hv0_ne
    obtain ⟨MW, hMW⟩ := hW_bdd
    obtain ⟨MW', hMW'⟩ := hW'_bdd
    have hWmW'_bdd : ∀ x, |W x - deriv W x| ≤ MW + MW' := fun x => by
      have h1 : |W x - deriv W x| ≤ |W x| + |deriv W x| := abs_sub _ _
      linarith [hMW x, hMW' x]
    have hv0_pos : 0 < |v 0| := abs_pos.mpr hv0_ne
    -- Find x with exp(-x) > (MW+MW')/|v 0|.
    -- exp(-x) → +∞ as x → -∞, so take x very negative.
    have hcompose : Tendsto (fun x : ℝ => Real.exp (-x)) atBot atTop := by
      have h1 : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
      exact Real.tendsto_exp_atTop.comp h1
    obtain ⟨x, hx⟩ :=
      (hcompose.eventually_gt_atTop ((MW + MW') / |v 0|)).exists
    have h1 : MW + MW' < |v 0| * Real.exp (-x) := by
      rw [div_lt_iff₀ hv0_pos] at hx
      linarith
    have h2 : |W x - deriv W x| = |v 0| * Real.exp (-x) := by
      rw [hWmW'_eq x, abs_mul, abs_of_pos (Real.exp_pos _)]
    linarith [hWmW'_bdd x, h2, h1]
  have hWmW' : ∀ x, W x - deriv W x = 0 := fun x => by
    rw [hWmW'_eq x, hv0_zero]; simp
  -- Step 8: combine to get W ≡ 0
  intro x
  have hsum : (W x + deriv W x) + (W x - deriv W x) = 0 := by
    rw [hWW'_zero x, hWmW' x]; ring
  linarith

/-- V = frozenElliptic p U for any traveling wave with bounded V, V'.

This is the application of `bounded_solution_unique_of_iteratedDeriv_two_eq`
to W := V - frozenElliptic p U, which satisfies W'' = W (from the V-ODE).
Boundedness of V and V' (signal bounds) gives boundedness of W and W',
forcing W ≡ 0. -/
theorem IsTravelingWave.V_eq_frozenElliptic
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hU_cont : Continuous U)
    (hV_diff : Differentiable ℝ V)
    (hV_deriv_diff : Differentiable ℝ (deriv V))
    (hV_bdd : ∃ M : ℝ, ∀ x, |V x| ≤ M)
    (hV'_bdd : ∃ M : ℝ, ∀ x, |deriv V x| ≤ M) :
    V = frozenElliptic p U := by
  have hU_bdd : IsCUnifBdd U := hbound.isCUnifBdd_of_continuous hU_cont
  have hU_nn : ∀ x, 0 ≤ U x := fun x => (hbound.pos x).le
  -- W := V - frozenElliptic p U
  set W : ℝ → ℝ := fun x => V x - frozenElliptic p U x with hW_def
  have hFE_diff : Differentiable ℝ (frozenElliptic p U) :=
    frozenElliptic_differentiable p hU_bdd hU_nn
  have hW_diff : Differentiable ℝ W :=
    fun x => (hV_diff x).sub (hFE_diff x)
  -- For deriv W = deriv V - deriv (frozenElliptic):
  have hderivW_eq : deriv W = fun x => deriv V x - deriv (frozenElliptic p U) x := by
    funext x
    have hV_at : HasDerivAt V (deriv V x) x := (hV_diff x).hasDerivAt
    have hFE_at : HasDerivAt (frozenElliptic p U) (deriv (frozenElliptic p U) x) x :=
      (hFE_diff x).hasDerivAt
    exact (hV_at.sub hFE_at).deriv
  have hW'_diff : Differentiable ℝ (deriv W) := by
    rw [hderivW_eq]
    exact fun x => (hV_deriv_diff x).sub
      (frozenElliptic_deriv_differentiableAt p hU_bdd hU_nn x)
  -- W satisfies W'' = W (from both V and frozenElliptic solving V'' - V + U^γ = 0)
  have hW_eq : ∀ x, deriv (deriv W) x = W x := by
    intro x
    rw [hderivW_eq]
    have h1 : HasDerivAt (deriv V) (deriv (deriv V) x) x :=
      (hV_deriv_diff x).hasDerivAt
    have h2 : HasDerivAt (deriv (frozenElliptic p U))
        (deriv (deriv (frozenElliptic p U)) x) x :=
      (frozenElliptic_deriv_differentiableAt p hU_bdd hU_nn x).hasDerivAt
    have h_sub_at : HasDerivAt (fun y => deriv V y - deriv (frozenElliptic p U) y)
        (deriv (deriv V) x - deriv (deriv (frozenElliptic p U)) x) x := h1.sub h2
    rw [h_sub_at.deriv]
    have hiD2V : iteratedDeriv 2 V x = deriv (deriv V) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hiD2FE : iteratedDeriv 2 (frozenElliptic p U) x =
        deriv (deriv (frozenElliptic p U)) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hode_V := hTW.ode_V x
    have hode_FE := frozenElliptic_iteratedDeriv_two_eq p hU_bdd hU_nn x
    rw [hiD2V] at hode_V
    rw [hiD2FE] at hode_FE
    change deriv (deriv V) x - deriv (deriv (frozenElliptic p U)) x =
      V x - frozenElliptic p U x
    linarith
  -- frozenElliptic and its derivative bounded by MChi^γ (Lemma 5.1 signal)
  have hsignal := Lemma_5_1_signal_bound_for_frozenElliptic p hU_bdd hbound
  have hFE_bdd : ∃ M : ℝ, ∀ x, |frozenElliptic p U x| ≤ M :=
    ⟨(MChi p) ^ p.γ, fun x => (hsignal x).1⟩
  have hFE'_bdd : ∃ M : ℝ, ∀ x, |deriv (frozenElliptic p U) x| ≤ M :=
    ⟨(MChi p) ^ p.γ, fun x => (hsignal x).2⟩
  obtain ⟨MV, hMV⟩ := hV_bdd
  obtain ⟨MFE, hMFE⟩ := hFE_bdd
  have hW_bdd : ∃ M : ℝ, ∀ x, |W x| ≤ M := ⟨MV + MFE, fun x => by
    have h1 : |W x| ≤ |V x| + |frozenElliptic p U x| := by
      rw [hW_def]; exact abs_sub _ _
    linarith [hMV x, hMFE x]⟩
  obtain ⟨MV', hMV'⟩ := hV'_bdd
  obtain ⟨MFE', hMFE'⟩ := hFE'_bdd
  have hW'_bdd : ∃ M : ℝ, ∀ x, |deriv W x| ≤ M := ⟨MV' + MFE', fun x => by
    rw [hderivW_eq]
    have h1 : |deriv V x - deriv (frozenElliptic p U) x| ≤
      |deriv V x| + |deriv (frozenElliptic p U) x| := abs_sub _ _
    linarith [hMV' x, hMFE' x]⟩
  have hW_zero : ∀ x, W x = 0 :=
    bounded_solution_unique_of_iteratedDeriv_two_eq hW_diff hW'_diff hW_eq hW_bdd hW'_bdd
  funext x
  have := hW_zero x
  simp [hW_def] at this
  linarith

/-- Helper for elliptic regularity bridge: if V is differentiable everywhere
and V' is differentiable everywhere AND V satisfies the iteratedDeriv ODE,
then V is C² classically and matches frozenElliptic.

This isolates the regularity hypothesis to just V_diff + V_deriv_diff
(provided by TravelingWaveRegularity). The actual ODE bootstrap of these
from continuity + ode is the missing piece. -/
theorem V_eq_frozenElliptic_under_C2
    (p : CMParams) {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hU_cont : Continuous U)
    (hV_diff : Differentiable ℝ V)
    (hV_deriv_diff : Differentiable ℝ (deriv V))
    (hV_bdd : ∃ M : ℝ, ∀ x, |V x| ≤ M)
    (hV_deriv_bdd : ∃ M : ℝ, ∀ x, |deriv V x| ≤ M) :
    V = frozenElliptic p U :=
  IsTravelingWave.V_eq_frozenElliptic hTW hbound hU_cont
    (fun x => hV_diff x) (fun x => hV_deriv_diff x) hV_bdd hV_deriv_bdd

/-- TravelingWaveRegularity provides everything V_eq_frozenElliptic needs.
This is the cleanest bridge from the regularity hypothesis to V = frozenElliptic. -/
theorem V_eq_frozenElliptic_of_TravelingWaveRegularity
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V) :
    V = frozenElliptic p U := by
  have hV_bdd : ∃ M : ℝ, ∀ x, |V x| ≤ M :=
    ⟨(MChi p) ^ p.γ, fun x => (hreg.V_bound x).1⟩
  have hV_deriv_bdd : ∃ M : ℝ, ∀ x, |deriv V x| ≤ M :=
    ⟨(MChi p) ^ p.γ, fun x => (hreg.V_bound x).2⟩
  exact V_eq_frozenElliptic_under_C2 p hTW hbound hreg.U_cont
    (fun x => hreg.V_diff x) (fun x => hreg.V_deriv_diff x) hV_bdd hV_deriv_bdd

/-- W = V - FE is C² globally if V and FE both are. -/
theorem W_C2_globally_of_V_C2_globally
    {V FE : ℝ → ℝ}
    (hV_diff : Differentiable ℝ V)
    (hV_deriv_diff : Differentiable ℝ (deriv V))
    (hFE_diff : Differentiable ℝ FE)
    (hFE_deriv_diff : Differentiable ℝ (deriv FE)) :
    Differentiable ℝ (fun y => V y - FE y) ∧
    Differentiable ℝ (deriv (fun y => V y - FE y)) := by
  refine ⟨hV_diff.sub hFE_diff, ?_⟩
  have h_deriv_eq : deriv (fun y => V y - FE y) = fun y => deriv V y - deriv FE y := by
    funext y
    exact deriv_sub (hV_diff y) (hFE_diff y)
  rw [h_deriv_eq]
  exact hV_deriv_diff.sub hFE_deriv_diff

/-- frozenElliptic is bounded (signal bound from Lemma 5.1). -/
theorem frozenElliptic_bounded
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hbound : HasWaveUpperTailBound p c U) :
    ∃ M : ℝ, ∀ x, |frozenElliptic p U x| ≤ M := by
  refine ⟨(MChi p) ^ p.γ, fun x => ?_⟩
  exact (Lemma_5_1_signal_bound_for_frozenElliptic p hU hbound x).1

/-- deriv frozenElliptic is bounded. -/
theorem frozenElliptic_deriv_bounded
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hbound : HasWaveUpperTailBound p c U) :
    ∃ M : ℝ, ∀ x, |deriv (frozenElliptic p U) x| ≤ M := by
  refine ⟨(MChi p) ^ p.γ, fun x => ?_⟩
  exact (Lemma_5_1_signal_bound_for_frozenElliptic p hU hbound x).2

/-- KEY APPLICATION: Under V's C² regularity (Differentiable + deriv V Differentiable)
+ V bounded + deriv V bounded + V satisfies the iteratedDeriv ODE + frozenElliptic
satisfies its ODE: V = frozenElliptic p U.

This uses bounded_solution_unique_of_iteratedDeriv_two_eq.
Currently this requires V C² as input — the regularity bootstrap from continuous to
C² is the missing piece (requires Picard-Lindelöf application). -/
theorem V_eq_frozenElliptic_strong
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hbound : HasWaveUpperTailBound p c U)
    (hU_cont : Continuous U)
    (hode_V : ∀ x, iteratedDeriv 2 V x - V x + (U x) ^ p.γ = 0)
    (hV_diff : Differentiable ℝ V)
    (hV_deriv_diff : Differentiable ℝ (deriv V))
    (hV_bdd : ∃ M : ℝ, ∀ x, |V x| ≤ M)
    (hV_deriv_bdd : ∃ M : ℝ, ∀ x, |deriv V x| ≤ M) :
    V = frozenElliptic p U := by
  have hU_bdd : IsCUnifBdd U := hbound.isCUnifBdd_of_continuous hU_cont
  have hU_nn : ∀ x, 0 ≤ U x := fun x => (hbound.pos x).le
  -- W = V - frozenElliptic
  set W : ℝ → ℝ := fun x => V x - frozenElliptic p U x with hW_def
  -- W is C² globally
  have hW_C2 : Differentiable ℝ W ∧ Differentiable ℝ (deriv W) :=
    W_C2_globally_of_V_C2_globally hV_diff hV_deriv_diff
      (frozenElliptic_differentiable p hU_bdd hU_nn)
      (fun x => frozenElliptic_deriv_differentiableAt p hU_bdd hU_nn x)
  -- W satisfies W'' = W
  have hW_ode : ∀ x, deriv (deriv W) x = W x := by
    intro x
    have hV_eq : deriv (deriv V) x = V x - (U x) ^ p.γ := by
      have h := hode_V x
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
      linarith
    have hFE_eq : deriv (deriv (frozenElliptic p U)) x =
        frozenElliptic p U x - (U x) ^ p.γ :=
      frozenElliptic_deriv_deriv_eq p hU_bdd hU_nn x
    have h_deriv_W_eq : deriv W = fun y => deriv V y - deriv (frozenElliptic p U) y := by
      funext y
      exact deriv_sub (hV_diff y) (frozenElliptic_differentiable p hU_bdd hU_nn y)
    have h_dd_W : deriv (deriv W) x = deriv (deriv V) x - deriv (deriv (frozenElliptic p U)) x := by
      rw [h_deriv_W_eq]
      exact deriv_sub (hV_deriv_diff x) (frozenElliptic_deriv_differentiableAt p hU_bdd hU_nn x)
    rw [h_dd_W, hV_eq, hFE_eq]
    change V x - (U x) ^ p.γ - (frozenElliptic p U x - (U x) ^ p.γ) = W x
    rw [hW_def]; ring
  -- W bounded
  have hW_bdd : ∃ M : ℝ, ∀ x, |W x| ≤ M := by
    obtain ⟨MV, hMV⟩ := hV_bdd
    have hFE := frozenElliptic_bounded p hU_bdd hbound
    obtain ⟨MFE, hMFE⟩ := hFE
    refine ⟨MV + MFE, fun x => ?_⟩
    have h1 : |W x| ≤ |V x| + |frozenElliptic p U x| := by
      rw [hW_def]; exact abs_sub _ _
    linarith [hMV x, hMFE x]
  -- deriv W bounded
  have hW_deriv_bdd : ∃ M : ℝ, ∀ x, |deriv W x| ≤ M := by
    obtain ⟨MV', hMV'⟩ := hV_deriv_bdd
    have hFE := frozenElliptic_deriv_bounded p hU_bdd hbound
    obtain ⟨MFE', hMFE'⟩ := hFE
    refine ⟨MV' + MFE', fun x => ?_⟩
    have h_deriv_W_eq : deriv W x = deriv V x - deriv (frozenElliptic p U) x :=
      deriv_sub (hV_diff x) (frozenElliptic_differentiable p hU_bdd hU_nn x)
    rw [h_deriv_W_eq]
    have h1 : |deriv V x - deriv (frozenElliptic p U) x| ≤
        |deriv V x| + |deriv (frozenElliptic p U) x| := abs_sub _ _
    linarith [hMV' x, hMFE' x]
  -- iteratedDeriv 2 W x = W x (using deriv (deriv W) form)
  have hW_iD2 : ∀ x, deriv (deriv W) x = W x := hW_ode
  -- Apply bounded_solution_unique
  have h_W_zero : ∀ x, W x = 0 :=
    bounded_solution_unique_of_iteratedDeriv_two_eq hW_C2.1 hW_C2.2 hW_iD2
      hW_bdd hW_deriv_bdd
  funext x
  have := h_W_zero x
  change V x = frozenElliptic p U x
  rw [hW_def] at this
  linarith

/-- TravelingWaveRegularity directly gives V bounded. -/
theorem V_bdd_of_TravelingWaveRegularity
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V) :
    ∃ M : ℝ, ∀ x, |V x| ≤ M :=
  ⟨(MChi p) ^ p.γ, fun x => (hreg.V_bound x).1⟩

/-- TravelingWaveRegularity directly gives deriv V bounded. -/
theorem V_deriv_bdd_of_TravelingWaveRegularity
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V) :
    ∃ M : ℝ, ∀ x, |deriv V x| ≤ M :=
  ⟨(MChi p) ^ p.γ, fun x => (hreg.V_bound x).2⟩

/-- Cleanest bridge IsTravelingWave + Regularity → V = frozenElliptic. -/
theorem IsTravelingWave.V_eq_frozenElliptic_full
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V) :
    V = frozenElliptic p U :=
  V_eq_frozenElliptic_strong hbound hreg.U_cont hTW.ode_V
    (fun x => hreg.V_diff x) (fun x => hreg.V_deriv_diff x)
    (V_bdd_of_TravelingWaveRegularity hreg)
    (V_deriv_bdd_of_TravelingWaveRegularity hreg)

/-- IsTravelingWave + HasWaveUpperTailBound: U bounded continuous, so IsCUnifBdd. -/
theorem U_isCUnifBdd_of_continuous
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (hbound : HasWaveUpperTailBound p c U)
    (hU_cont : Continuous U) :
    IsCUnifBdd U :=
  hbound.isCUnifBdd_of_continuous hU_cont

theorem remark51MPrime_nonneg_of_MChi_pos
    (p : CMParams) (hM : 0 < MChi p) :
    0 ≤ remark51MPrime p := by
  unfold remark51MPrime
  exact add_nonneg
    (mul_nonneg (abs_nonneg p.χ) (Real.rpow_pos_of_pos hM _).le)
    (Real.rpow_pos_of_pos hM _).le

def Remark52GammaSpeedAlgebra : Prop :=
  ∀ p : CMParams, ∀ c sigma : ℝ,
    0 < sigma → p.χ ≠ 0 → remark5SpeedCondition p c sigma →
      p.γ + p.γ⁻¹ < c

/-- The corrected real-power speed condition implies the first speed
inequality used in Lemma 5.2.  The former product transcription
`|chi| * sigma` made this true paper implication appear to fail. -/
theorem remark5SpeedCondition_implies_gammaSpeed :
    Remark52GammaSpeedAlgebra := by
  intro p c sigma _hsigma _hχ hspeed
  have hγ_pos : 0 < p.γ := lt_of_lt_of_le zero_lt_one p.hγ
  have hs_nn : 0 ≤ remark5ChiSigma p sigma :=
    remark5ChiSigma_nonneg p sigma
  have hsum_pos : 0 < p.γ + remark5ChiSigma p sigma :=
    add_pos_of_pos_of_nonneg hγ_pos hs_nn
  have hprod :
      1 ≤ p.γ * (p.γ + remark5ChiSigma p sigma) := by
    nlinarith [p.hγ]
  have halg :
      p.γ + p.γ⁻¹ ≤
        p.γ + remark5ChiSigma p sigma +
          (p.γ + remark5ChiSigma p sigma)⁻¹ := by
    apply le_of_mul_le_mul_right _ (mul_pos hγ_pos hsum_pos)
    field_simp
    nlinarith
  exact lt_of_le_of_lt halg (by simpa [one_div] using hspeed.gt_first)

theorem remark5SpeedCondition_implies_Lemma_5_2_speed :
    ∀ p : CMParams, ∀ c sigma : ℝ,
      0 < sigma → p.χ ≠ 0 → remark5SpeedCondition p c sigma →
        c > max (p.γ + p.γ⁻¹)
          (p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1)) := by
  intro p c sigma hsigma hχ hspeed
  apply max_lt
  · exact remark5SpeedCondition_implies_gammaSpeed
      p c sigma hsigma hχ hspeed
  · have hs_nn : 0 ≤ remark5ChiSigma p sigma :=
      remark5ChiSigma_nonneg p sigma
    linarith [hspeed.gt_second]

def Lemma_5_3 : Prop :=
  ∀ gamma M eta : ℝ,
    1 ≤ gamma → 1 ≤ M → 0 < eta → eta < 1 →
      ∀ u1 u2 : ℝ → ℝ,
        IsCUnifBdd u1 → IsCUnifBdd u2 →
        (∀ x, 0 ≤ u1 x ∧ u1 x ≤ M) →
        (∀ x, 0 ≤ u2 x ∧ u2 x ≤ M) →
        Integrable
          (fun x => Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2) →
          let v := Psi (fun x => u2 x ^ gamma - u1 x ^ gamma) 1 1
          let U := fun x => Real.exp (eta * x) * (u2 x - u1 x)
          let V := fun x => Real.exp (eta * x) * v x
          (∫ x : ℝ, |V x| ^ 2 ≤
              gamma ^ 2 * M ^ (2 * (gamma - 1)) / (1 - eta) ^ 2 *
                ∫ x : ℝ, |U x| ^ 2) ∧
            (∫ x : ℝ, |deriv V x| ^ 2 ≤
              gamma ^ 2 * M ^ (2 * (gamma - 1)) / (1 - eta ^ 2) *
                ∫ x : ℝ, |U x| ^ 2)

/-- Paper1 Proposition 1.1: global existence and boundedness of Cauchy solutions. -/
def Proposition_1_1 : Prop :=
  (∀ p : CMParams, p.χ ≤ 0 →
    ∀ u₀ : ℝ → ℝ, PaperNonnegativeInitialDatum u₀ →
      ∃ u v : ℝ → ℝ → ℝ,
        IsGlobalNonnegativeCauchySolutionFrom p u₀ u v ∧
        (∀ M, (∀ x, u₀ x ≤ M) →
          ∀ t x, 0 ≤ t → u t x ≤ max 1 M) ∧
        UniformLimsupLe u 1) ∧
  (∀ p : CMParams,
    (0 < p.χ ∧ p.α > p.m + p.γ - 1) ∨
      (0 < p.χ ∧
        p.χ < min
          ((p.m + p.γ - 1) / (2 * p.m - 1))
          ((p.m + p.γ - 1) / (p.γ - 1)) ∧
        p.α = p.m + p.γ - 1) →
    ∀ u₀ : ℝ → ℝ, PaperNonnegativeInitialDatum u₀ →
      ∃ u v : ℝ → ℝ → ℝ,
        IsGlobalNonnegativeCauchySolutionFrom p u₀ u v ∧
        UniformEventuallyBounded u ∧
        (0 < p.χ → p.χ < 1 → UniformLimsupLe u ((1 / (1 - p.χ)) ^ (1 / p.α))))

/-- Paper1 Proposition 1.2: stability of the positive constant solution. -/
def Proposition_1_2 : Prop :=
  (∀ p : CMParams, p.χ ≤ 0 →
    ∀ u₀ : ℝ → ℝ, PaperNonnegativeInitialDatum u₀ → UniformlyPositive u₀ →
      ∃ u v : ℝ → ℝ → ℝ,
        IsGlobalCauchySolutionFrom p u₀ u v ∧
        UniformConvergesToConstant u 1) ∧
  (∀ p : CMParams, 0 < p.χ → p.χ < (1 / 2 : ℝ) →
    p.m + p.γ - 1 ≤ p.α →
    ∀ u₀ : ℝ → ℝ, PaperNonnegativeInitialDatum u₀ → UniformlyPositive u₀ →
      ∃ u v : ℝ → ℝ → ℝ,
        IsGlobalCauchySolutionFrom p u₀ u v ∧
        UniformConvergesToConstant u 1)

/-- Paper1 Theorem 1.1: existence of traveling waves. -/
def Theorem_1_1 : Prop :=
  (∀ p : CMParams, p.α ≤ p.m + p.γ - 1 → p.χ ≤ 0 →
    ∀ c : ℝ, cStarLower p < c →
      ∃ U V : ℝ → ℝ,
        IsMonotoneTravelingWave p c U V ∧
        ShenUpperBoundNegative c U ∧
        ∀ κ₁, kappa c < κ₁ →
          κ₁ < min ((1 + p.α) * kappa c) (min (p.m * kappa c + 1 / 2) 1) →
          HasWaveRightTailAsymptotic c κ₁ U) ∧
  (∀ p : CMParams, p.α = p.m + p.γ - 1 →
    0 ≤ p.χ → p.χ < min (1 / 2 : ℝ) (chiStar p) →
    ∀ c : ℝ, 2 < c →
      ∃ U V : ℝ → ℝ,
        IsTravelingWave p c U V ∧
        ShenUpperBoundPositive p c U ∧
        ∀ κ₁, kappa c < κ₁ →
          κ₁ < min ((1 + p.α) * kappa c) (min (p.m * kappa c + 1 / 2) 1) →
          HasWaveRightTailAsymptotic c κ₁ U)

def StableWaveParameterRegime (p : CMParams) : Prop :=
  (p.χ < 0 ∧ p.α ≤ p.m + p.γ - 1) ∨
    (0 ≤ p.χ ∧ p.χ < chiStar p ∧ p.α = p.m + p.γ - 1)

theorem StableWaveParameterRegime.alpha_le
    {p : CMParams} (h : StableWaveParameterRegime p) :
    p.α ≤ p.m + p.γ - 1 := by
  rcases h with hneg | hpos
  · exact hneg.2
  · exact le_of_eq hpos.2.2

theorem StableWaveParameterRegime.positive_branch_of_chi_nonneg
    {p : CMParams} (h : StableWaveParameterRegime p) (hχ_nonneg : 0 ≤ p.χ) :
    p.χ < chiStar p ∧ p.α = p.m + p.γ - 1 := by
  rcases h with hneg | hpos
  · linarith
  · exact ⟨hpos.2.1, hpos.2.2⟩

theorem StableWaveParameterRegime.MChi_eq_one_of_chi_neg
    {p : CMParams} (_h : StableWaveParameterRegime p) (hχ : p.χ < 0) :
    MChi p = 1 :=
  MChi_eq_one_of_chi_nonpos p (le_of_lt hχ)

def stabilitySpeedBaseline (p : CMParams) : ℝ :=
  1 + |p.χ| ^ (1 / 6 : ℝ) + (1 + |p.χ| ^ (1 / 6 : ℝ))⁻¹

/-- The paper's `c**_{χ,m,α,γ} - γ - γ⁻¹ = O(|χ|^{1/6})`
as `χ → 0`, represented by an explicit big-O bound for a threshold family. -/
def StabilitySpeedThresholdFamilyAsymptotic
    (p : CMParams) (cStarStar : ℝ → ℝ) : Prop :=
  ∃ A > 0, ∃ δ > 0, ∀ χ : ℝ, |χ| < δ →
    |cStarStar χ - (p.γ + p.γ⁻¹)| ≤ A * |χ| ^ (1 / 6 : ℝ)

theorem stabilitySpeedBaseline_eq_cStarStar (p : CMParams) :
    stabilitySpeedBaseline p = cStarStar p := by
  simp [stabilitySpeedBaseline, cStarStar, one_div]

theorem two_le_stabilitySpeedBaseline (p : CMParams) :
    2 ≤ stabilitySpeedBaseline p := by
  rw [stabilitySpeedBaseline_eq_cStarStar]
  exact cStarStar_ge_two p

theorem two_lt_of_stabilitySpeedBaseline_lt
    {p : CMParams} {threshold : ℝ → ℝ} {c : ℝ}
    (hlower : stabilitySpeedBaseline p ≤ threshold p.χ)
    (hc : threshold p.χ < c) :
    2 < c :=
  lt_of_le_of_lt (two_le_stabilitySpeedBaseline p) (lt_of_le_of_lt hlower hc)

theorem StableWaveParameterRegime.chi_lt_one
    {p : CMParams} (h : StableWaveParameterRegime p) :
    p.χ < 1 := by
  rcases h with h | h
  · linarith [h.1]
  · exact lt_of_lt_of_le h.2.1 (chiStar_le_one p)

theorem StableWaveParameterRegime.MChi_pos
    {p : CMParams} (h : StableWaveParameterRegime p) :
    0 < MChi p :=
  MChi_pos_of_chi_lt_one p h.chi_lt_one

/-- A non-projection uniqueness bridge: once stability (or another argument)
has shown that the moving frame generated by `U₂` converges uniformly to `U₁`,
the two profiles are equal.  If both signals are identified with the same
elliptic resolvent, the signal profiles are equal as well. -/
theorem Theorem_1_3_profile_eq_of_uniform_movingFrame_and_resolvent
    {p : CMParams} {c : ℝ} {U₁ V₁ U₂ V₂ : ℝ → ℝ}
    (hconv : UniformMovingFrameConvergence c (fun t x => U₂ (x - c * t)) U₁)
    (hV₁ : V₁ = frozenElliptic p U₁)
    (hV₂ : V₂ = frozenElliptic p U₂) :
    (∀ x, U₁ x = U₂ x) ∧ (∀ x, V₁ x = V₂ x) := by
  have hU₂₁ : ∀ x, U₂ x = U₁ x :=
    UniformMovingFrameConvergence.profile_eq_of_movingFrame hconv
  have hU_fun : U₂ = U₁ := funext hU₂₁
  constructor
  · intro x
    exact (hU₂₁ x).symm
  · intro x
    rw [hV₁, hV₂, hU_fun]

end

end Chemotaxis.Paper1
