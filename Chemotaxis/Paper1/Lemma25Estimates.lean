/-
  Chemotaxis/Paper1/Lemma25Estimates.lean

  Auxiliary estimates for Lemma 2.5.
-/
import Chemotaxis.Paper1.TravelingWaveEstimates
import Chemotaxis.PDE.Interval.ResolventEstimate

open Chemotaxis.Paper1
open Chemotaxis.PDE.ResolventEstimate

open Filter Topology MeasureTheory

noncomputable section

namespace Chemotaxis.Paper1

/-! ### Laplace-kernel integral with the integration variable in front -/


lemma integral_exp_combine_eq
    {c k : ℝ} (hk_lt : k < c) (y : ℝ) :
    (∫ x : ℝ, Real.exp ((k - c) * |x - y|)) = 2 / (c - k) := by
  simpa [Chemotaxis.PDE.ResolventEstimate.wholeLineResolventWeightConstant] using
    Chemotaxis.PDE.ResolventEstimate.weightedResolventKernelEnvelope_integral_eq
      hk_lt y

/-! ### Weight transfer for Lemma 2.5

For a `c`-positive resolvent kernel and an exponential weight ψ whose
log-derivative is bounded by `k < c`,
`∫ exp(-c|x-y|) · ψ(x) dx ≤ ψ(y) · 2/(c-k)`. -/

theorem kernel_weight_integral_le_psi
    (psi : ExponentialWeight) {c k : ℝ} (hc : 0 < c) (hk_nn : 0 ≤ k)
    (hk_lt : k < c)
    (hk_bound : ∀ z, |deriv psi.weight z| ≤ k * psi.weight z) (y : ℝ) :
    ∫ x : ℝ, Real.exp (-c * |x - y|) * psi.weight x ≤
      psi.weight y * (2 / (c - k)) := by
  have _ := hc
  have hpw : ∀ x : ℝ,
      Real.exp (-c * |x - y|) * psi.weight x ≤
        psi.weight y * Real.exp ((k - c) * |x - y|) := by
    intro x
    have hψ_le := psi.weight_ratio_le hk_nn hk_bound x y
    have hexp_nonneg : 0 ≤ Real.exp (-c * |x - y|) := (Real.exp_pos _).le
    have h1 : Real.exp (-c * |x - y|) * psi.weight x ≤
        Real.exp (-c * |x - y|) * (psi.weight y * Real.exp (k * |x - y|)) :=
      mul_le_mul_of_nonneg_left hψ_le hexp_nonneg
    have h_rearrange :
        Real.exp (-c * |x - y|) * (psi.weight y * Real.exp (k * |x - y|)) =
          psi.weight y * Real.exp ((k - c) * |x - y|) := by
      rw [← mul_assoc, mul_comm (Real.exp (-c * |x - y|)) (psi.weight y),
        mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [h_rearrange] at h1
    exact h1
  have h_RHS_int : Integrable
      (fun x : ℝ => psi.weight y * Real.exp ((k - c) * |x - y|)) :=
    (weightedResolventKernelEnvelope_integrable hk_lt y).const_mul (psi.weight y)
  have h_LHS_int : Integrable
      (fun x : ℝ => Real.exp (-c * |x - y|) * psi.weight x) := by
    refine h_RHS_int.mono' ?_ ?_
    · have h_meas_left : Measurable (fun x : ℝ => Real.exp (-c * |x - y|)) := by
        fun_prop
      have h_meas_psi : Measurable psi.weight :=
        (psi.smooth.differentiable two_ne_zero).continuous.measurable
      exact (h_meas_left.mul h_meas_psi).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      have hpos : 0 ≤ Real.exp (-c * |x - y|) * psi.weight x :=
        mul_nonneg (Real.exp_pos _).le (psi.pos x).le
      rw [Real.norm_eq_abs, abs_of_nonneg hpos]
      exact hpw x
  have hint :
      ∫ x, Real.exp (-c * |x - y|) * psi.weight x ≤
        ∫ x, psi.weight y * Real.exp ((k - c) * |x - y|) :=
    MeasureTheory.integral_mono h_LHS_int h_RHS_int hpw
  rw [MeasureTheory.integral_const_mul, integral_exp_combine_eq hk_lt y] at hint
  exact hint

/-! ### Combined Jensen + weight-transfer step

Convolves Jensen on `Ψ^p` with `kernel_weight_integral_le_psi` to bound
the ψ-weighted L^p norm of `Ψ(u^γ)` by a multiple of the ψ-weighted L^p
norm of `u^γ`.  Constant depends on `(l, μ, p, k)` where `k < √l`
controls the ψ log-derivative. -/

/-! ### Pointwise gradient bound times weight -/

theorem psi_deriv_pExp_weighted_le
    (psi : ExponentialWeight) {pExp l mu : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hpExp : 0 < pExp)
    {u : ℝ → ℝ} (hu : IsCUnifBdd u) (hu_nn : ∀ y, 0 ≤ u y) :
    ∀ x : ℝ,
      |deriv (fun z => Psi u l mu z) x| ^ pExp * psi.weight x ≤
        (Real.sqrt l) ^ pExp * (Psi u l mu x) ^ pExp * psi.weight x := by
  intro x
  have hdrv_le := Psi_deriv_abs_rpow_le_Psi_rpow hl hmu hpExp hu hu_nn x
  have hψ_nn : 0 ≤ psi.weight x := (psi.pos x).le
  exact mul_le_mul_of_nonneg_right hdrv_le hψ_nn

/-! ### Pointwise combined estimate (Jensen ∘ deriv-bound) -/

/-- Pointwise combined estimate: at each x,
`|Ψ'(u)(x)|^p · ψ(x) ≤ √l^p · const_J · ψ(x) · ∫_y K_{x-y} u(y)^p dy`. -/
theorem psi_deriv_pExp_weighted_le_kernel_weighted
    (psi : ExponentialWeight) {pExp l mu : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hpExp : 1 ≤ pExp)
    {u : ℝ → ℝ} (hu : IsCUnifBdd u) (hu_nn : ∀ y, 0 ≤ u y) :
    ∀ x : ℝ,
      |deriv (fun z => Psi u l mu z) x| ^ pExp * psi.weight x ≤
        (Real.sqrt l) ^ pExp *
          ((mu / (2 * Real.sqrt l)) ^ pExp *
              (2 / Real.sqrt l) ^ (pExp - 1) *
              (∫ y : ℝ, Real.exp (-Real.sqrt l * |x - y|) * (u y) ^ pExp)) *
          psi.weight x := by
  intro x
  have hpExp_pos : 0 < pExp := lt_of_lt_of_le zero_lt_one hpExp
  have hψ_nn : 0 ≤ psi.weight x := (psi.pos x).le
  have hsqrt_nn : 0 ≤ (Real.sqrt l) ^ pExp :=
    Real.rpow_nonneg (Real.sqrt_nonneg l) pExp
  have hPsi_nn : 0 ≤ (Psi u l mu x) ^ pExp :=
    Real.rpow_nonneg (Psi_nonneg hl hmu hu_nn x) pExp
  have h1 := psi_deriv_pExp_weighted_le psi hl hmu hpExp_pos hu hu_nn x
  have h2 : (Psi u l mu x) ^ pExp ≤
      (mu / (2 * Real.sqrt l)) ^ pExp *
          (2 / Real.sqrt l) ^ (pExp - 1) *
          ∫ y : ℝ, Real.exp (-Real.sqrt l * |x - y|) * (u y) ^ pExp :=
    lemma_2_5_jensenStep u l mu pExp hl hmu hpExp hu hu_nn x
  calc |deriv (fun z => Psi u l mu z) x| ^ pExp * psi.weight x
      ≤ (Real.sqrt l) ^ pExp * (Psi u l mu x) ^ pExp * psi.weight x := h1
    _ ≤ (Real.sqrt l) ^ pExp *
          ((mu / (2 * Real.sqrt l)) ^ pExp *
              (2 / Real.sqrt l) ^ (pExp - 1) *
              ∫ y : ℝ, Real.exp (-Real.sqrt l * |x - y|) * (u y) ^ pExp) *
          psi.weight x := by
        have hmul := mul_le_mul_of_nonneg_left h2 hsqrt_nn
        exact mul_le_mul_of_nonneg_right hmul hψ_nn

/-! ### Integrated form of step 2c (with explicit integrability hypotheses) -/

/-- Integrated combined estimate, given integrability on both sides.  Once
the integrability hypotheses are discharged from Fubini + the
hypothesis `Integrable (u^p · ψ)`, this completes the chain. -/
theorem psi_deriv_pExp_integral_le_kernel_weighted_integral
    (psi : ExponentialWeight) {pExp l mu : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hpExp : 1 ≤ pExp)
    {u : ℝ → ℝ} (hu : IsCUnifBdd u) (hu_nn : ∀ y, 0 ≤ u y)
    (hLHS_int :
      Integrable
        (fun x : ℝ =>
          |deriv (fun z => Psi u l mu z) x| ^ pExp * psi.weight x))
    (hRHS_int :
      Integrable
        (fun x : ℝ =>
          (Real.sqrt l) ^ pExp *
            ((mu / (2 * Real.sqrt l)) ^ pExp *
                (2 / Real.sqrt l) ^ (pExp - 1) *
                (∫ y : ℝ,
                  Real.exp (-Real.sqrt l * |x - y|) * (u y) ^ pExp)) *
            psi.weight x)) :
    ∫ x : ℝ, |deriv (fun z => Psi u l mu z) x| ^ pExp * psi.weight x ≤
      ∫ x : ℝ,
        (Real.sqrt l) ^ pExp *
          ((mu / (2 * Real.sqrt l)) ^ pExp *
              (2 / Real.sqrt l) ^ (pExp - 1) *
              (∫ y : ℝ,
                Real.exp (-Real.sqrt l * |x - y|) * (u y) ^ pExp)) *
          psi.weight x := by
  refine MeasureTheory.integral_mono hLHS_int hRHS_int ?_
  intro x
  exact psi_deriv_pExp_weighted_le_kernel_weighted psi hl hmu hpExp hu hu_nn x

/-! ### Fubini-conditional final assembly -/

/-- Conditional Lemma 2.5 with explicit k < √l:  given that the
double-integral form on the right is already known to equal the expected
ψ-weighted form (via Fubini + `kernel_weight_integral_le_psi`), the
combined integral inequality lifts step 2c to its weighted target.
The conditional hypothesis `hFubini_le` packages the Fubini and
weight-transfer reductions in a single inequality so this lemma can be
used while the Fubini bookkeeping is built up. -/
theorem Lemma_2_5_with_explicit_k_via_Fubini_hypothesis
    (psi : ExponentialWeight) {pExp gamma l mu : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hpExp : 1 ≤ pExp)
    {u : ℝ → ℝ} (hu : IsCUnifBdd (fun y => (u y) ^ gamma))
    (hu_nn : ∀ y, 0 ≤ (u y) ^ gamma)
    (hLHS_int :
      Integrable
        (fun x : ℝ =>
          |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
            psi.weight x))
    (hRHS_int :
      Integrable
        (fun x : ℝ =>
          (Real.sqrt l) ^ pExp *
            ((mu / (2 * Real.sqrt l)) ^ pExp *
                (2 / Real.sqrt l) ^ (pExp - 1) *
                (∫ y : ℝ,
                  Real.exp (-Real.sqrt l * |x - y|) * ((u y) ^ gamma) ^ pExp)) *
            psi.weight x))
    {C : ℝ}
    (hFubini_le :
      (∫ x : ℝ,
        (Real.sqrt l) ^ pExp *
          ((mu / (2 * Real.sqrt l)) ^ pExp *
              (2 / Real.sqrt l) ^ (pExp - 1) *
              (∫ y : ℝ,
                Real.exp (-Real.sqrt l * |x - y|) * ((u y) ^ gamma) ^ pExp)) *
          psi.weight x) ≤
        C * ∫ x : ℝ, ((u x) ^ gamma) ^ pExp * psi.weight x) :
    ∫ x : ℝ,
        |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
          psi.weight x ≤
      C * ∫ x : ℝ, ((u x) ^ gamma) ^ pExp * psi.weight x := by
  have hstep3 :=
    psi_deriv_pExp_integral_le_kernel_weighted_integral
      (psi := psi) (pExp := pExp) (l := l) (mu := mu)
      hl hmu hpExp hu hu_nn hLHS_int hRHS_int
  exact le_trans hstep3 hFubini_le

/-! ### Domination integrand for joint Fubini -/

/-! ### Integrability of ExponentialWeight on the line -/

/-- An `ExponentialWeight` ψ is integrable on `ℝ` (Lebesgue measure): the
`decay` field gives `ψ(x) ≤ exp(-k|x|)` for some `k > 0`, and the
exponential bound is integrable. -/
theorem ExponentialWeight.integrable (psi : ExponentialWeight) :
    Integrable psi.weight := by
  obtain ⟨k, hk_pos, hψ_le⟩ := psi.decay
  have h_meas : Measurable psi.weight :=
    (psi.smooth.differentiable two_ne_zero).continuous.measurable
  have h_exp_int : Integrable (fun x : ℝ => Real.exp (-k * |x|)) := by
    have : (fun x : ℝ => Real.exp (-k * |x|)) =
        (fun x : ℝ => Real.exp (-k * |0 - x|)) := by
      funext x; rw [zero_sub, abs_neg]
    rw [this]
    exact _root_.Chemotaxis.Paper1.kernel_exp_neg_mul_abs_integrable hk_pos 0
  refine h_exp_int.mono' h_meas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (psi.pos x).le]
  exact hψ_le x

/-! ### Integrability of `ψ(x) · K_{x-y}` for each `y` -/

/-- For each `y ∈ ℝ`, the function `x ↦ ψ(x) · exp(-c|x-y|)` is
integrable on `ℝ` (dominated by `ψ` × bounded factor `exp ≤ 1`). -/
theorem ExponentialWeight.kernel_integrable
    (psi : ExponentialWeight) {c : ℝ} (_hc : 0 < c) (y : ℝ) :
    Integrable (fun x : ℝ => psi.weight x * Real.exp (-c * |x - y|)) := by
  have hψ_int : Integrable psi.weight := psi.integrable
  have h_meas_psi : Measurable psi.weight :=
    (psi.smooth.differentiable two_ne_zero).continuous.measurable
  have h_meas_exp : Measurable (fun x : ℝ => Real.exp (-c * |x - y|)) := by
    fun_prop
  refine hψ_int.mono' (h_meas_psi.mul h_meas_exp).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  have hψ_nn : 0 ≤ psi.weight x := (psi.pos x).le
  have hexp_nn : 0 ≤ Real.exp (-c * |x - y|) := (Real.exp_pos _).le
  have hexp_le_one : Real.exp (-c * |x - y|) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have habs_nn : 0 ≤ |x - y| := abs_nonneg _
    have hc_nn : 0 ≤ c := _hc.le
    nlinarith
  have hLHS_nn : 0 ≤ psi.weight x * Real.exp (-c * |x - y|) :=
    mul_nonneg hψ_nn hexp_nn
  rw [Real.norm_eq_abs, abs_of_nonneg hLHS_nn]
  have h1 := mul_le_mul_of_nonneg_left hexp_le_one hψ_nn
  linarith

/-! ### Named derivative envelope for `ExponentialWeight` -/

/-! ### Joint integrability of `ψ(x) · K_{x-y} · v(y)` -/

/-- The joint function `(x, y) ↦ ψ(x) · exp(-c|x-y|) · v(y)` is integrable
on `volume.prod volume`, provided `ψ` has log-derivative bounded by `k < c`
and `ψ · v` is integrable.  Proven via `integrable_prod_iff'` with
domination by `kernel_weight_integral_le_psi`. -/
theorem joint_kernel_weight_v_integrable
    (psi : ExponentialWeight) {c k : ℝ} (hc : 0 < c) (hk_nn : 0 ≤ k)
    (hk_lt : k < c)
    (hk_bound : ∀ z, |deriv psi.weight z| ≤ k * psi.weight z)
    {v : ℝ → ℝ} (hv_nn : ∀ y, 0 ≤ v y) (hv_meas : Measurable v)
    (hv_int : Integrable (fun y : ℝ => psi.weight y * v y)) :
    Integrable
      (Function.uncurry
        (fun x y : ℝ => psi.weight x * Real.exp (-c * |x - y|) * v y))
      (MeasureTheory.Measure.prod MeasureTheory.volume MeasureTheory.volume) := by
  have h_meas_psi : Measurable psi.weight :=
    (psi.smooth.differentiable two_ne_zero).continuous.measurable
  have h_meas_uncurry :
      Measurable
        (Function.uncurry
          (fun x y : ℝ => psi.weight x * Real.exp (-c * |x - y|) * v y)) := by
    unfold Function.uncurry
    have hf : Measurable (fun p : ℝ × ℝ => psi.weight p.1) :=
      h_meas_psi.comp measurable_fst
    have hg : Measurable (fun p : ℝ × ℝ => Real.exp (-c * |p.1 - p.2|)) := by
      fun_prop
    have hh : Measurable (fun p : ℝ × ℝ => v p.2) :=
      hv_meas.comp measurable_snd
    exact (hf.mul hg).mul hh
  refine (MeasureTheory.integrable_prod_iff' h_meas_uncurry.aestronglyMeasurable).mpr
    ⟨?_, ?_⟩
  · -- ∀ᵐ y, Integrable (fun x => f(x, y))
    refine Filter.Eventually.of_forall fun y => ?_
    -- f(x, y) = ψ(x) · exp(-c|x-y|) · v(y) = (ψ(x) · exp(-c|x-y|)) · v(y)
    have h_eq :
        (fun x : ℝ =>
          Function.uncurry
            (fun x y : ℝ => psi.weight x * Real.exp (-c * |x - y|) * v y)
            (x, y)) =
          (fun x : ℝ => v y * (psi.weight x * Real.exp (-c * |x - y|))) := by
      funext x
      unfold Function.uncurry
      ring
    rw [h_eq]
    exact (psi.kernel_integrable hc y).const_mul (v y)
  · -- Integrable (fun y => ∫ x, ‖f(x, y)‖)
    -- Bound by v(y) · ψ(y) · 2/(c-k)
    have h_bound : ∀ y, ∫ x, ‖Function.uncurry
        (fun x y : ℝ => psi.weight x * Real.exp (-c * |x - y|) * v y) (x, y)‖ ≤
          v y * (psi.weight y * (2 / (c - k))) := by
      intro y
      have h_nonneg : ∀ x : ℝ,
          0 ≤ Function.uncurry
            (fun x y : ℝ => psi.weight x * Real.exp (-c * |x - y|) * v y)
            (x, y) := by
        intro x
        unfold Function.uncurry
        exact mul_nonneg (mul_nonneg (psi.pos x).le (Real.exp_pos _).le) (hv_nn y)
      have h_norm_eq :
          (fun x : ℝ => ‖Function.uncurry
            (fun x y : ℝ => psi.weight x * Real.exp (-c * |x - y|) * v y)
            (x, y)‖) =
            (fun x : ℝ => v y * (psi.weight x * Real.exp (-c * |x - y|))) := by
        funext x
        rw [Real.norm_eq_abs, abs_of_nonneg (h_nonneg x)]
        unfold Function.uncurry
        ring
      rw [h_norm_eq]
      rw [MeasureTheory.integral_const_mul]
      have h_kw_raw :=
        kernel_weight_integral_le_psi psi hc hk_nn hk_lt hk_bound y
      -- h_kw_raw integrand is `exp(-c|x-y|) * ψ(x)`; flip to `ψ(x) * exp(-c|x-y|)`
      have h_kw :
          ∫ x : ℝ, psi.weight x * Real.exp (-c * |x - y|) ≤
            psi.weight y * (2 / (c - k)) := by
        have h_eq :
            (fun x : ℝ => psi.weight x * Real.exp (-c * |x - y|)) =
              (fun x : ℝ => Real.exp (-c * |x - y|) * psi.weight x) := by
          funext x; ring
        rw [h_eq]
        exact h_kw_raw
      exact mul_le_mul_of_nonneg_left h_kw (hv_nn y)
    -- Now show Integrable (fun y => ∫ x, ‖...‖)
    set g : ℝ → ℝ := fun y => 2 / (c - k) * (psi.weight y * v y) with hg_def
    have hg_int : Integrable g := hv_int.const_mul (2 / (c - k))
    refine MeasureTheory.Integrable.mono' hg_int ?_ ?_
    · -- AEStronglyMeasurable of (fun y => ∫ x, ‖...‖ ∂volume)
      have h_unc_norm_strong : StronglyMeasurable
          (Function.uncurry
            (fun x y : ℝ => ‖psi.weight x * Real.exp (-c * |x - y|) * v y‖)) :=
        h_meas_uncurry.norm.stronglyMeasurable
      exact (MeasureTheory.StronglyMeasurable.integral_prod_left
        h_unc_norm_strong).aestronglyMeasurable
    · -- ∀ᵐ y, ‖∫ x, ‖f‖‖ ≤ g y
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs]
      have h_int_nn : 0 ≤ ∫ x, ‖Function.uncurry
          (fun x y : ℝ => psi.weight x * Real.exp (-c * |x - y|) * v y)
          (x, y)‖ :=
        MeasureTheory.integral_nonneg (fun x => norm_nonneg _)
      rw [abs_of_nonneg h_int_nn]
      have h_g_eq : g y = v y * (psi.weight y * (2 / (c - k))) := by
        change 2 / (c - k) * (psi.weight y * v y) =
          v y * (psi.weight y * (2 / (c - k)))
        ring
      rw [h_g_eq]
      exact h_bound y

/-! ### Fubini swap + weight transfer (the Step 6 reduction) -/

/-- The Fubini + weight-transfer step:
`∫_x ψ(x) · (∫_y K_{x-y} · v(y) dy) dx ≤ ψ(y)-weighted ∫ v · 2/(c-k)`.
Joint integrability comes from `joint_kernel_weight_v_integrable`;
the inner ∫ y bound comes from `kernel_weight_integral_le_psi`. -/
theorem kernel_v_psi_double_integral_le
    (psi : ExponentialWeight) {c k : ℝ} (hc : 0 < c) (hk_nn : 0 ≤ k)
    (hk_lt : k < c)
    (hk_bound : ∀ z, |deriv psi.weight z| ≤ k * psi.weight z)
    {v : ℝ → ℝ} (hv_nn : ∀ y, 0 ≤ v y) (hv_meas : Measurable v)
    (hv_int : Integrable (fun y : ℝ => psi.weight y * v y)) :
    (∫ x : ℝ, psi.weight x *
        (∫ y : ℝ, Real.exp (-c * |x - y|) * v y)) ≤
      2 / (c - k) * ∫ y : ℝ, psi.weight y * v y := by
  set f : ℝ → ℝ → ℝ :=
    fun x y => psi.weight x * Real.exp (-c * |x - y|) * v y
  have hjoint :=
    joint_kernel_weight_v_integrable psi hc hk_nn hk_lt hk_bound hv_nn hv_meas hv_int
  -- LHS: ψ(x) · ∫_y K(x,y) · v(y) dy = ∫_y f(x,y) dy
  have hLHS_eq :
      (fun x : ℝ => psi.weight x *
        (∫ y : ℝ, Real.exp (-c * |x - y|) * v y)) =
        (fun x : ℝ => ∫ y : ℝ, f x y) := by
    funext x
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext y
    change psi.weight x * (Real.exp (-c * |x - y|) * v y) =
      psi.weight x * Real.exp (-c * |x - y|) * v y
    ring
  rw [hLHS_eq]
  -- Apply Fubini swap
  rw [MeasureTheory.integral_integral_swap hjoint]
  -- Now: ∫_y ∫_x f(x,y) dx dy ≤ ∫_y ψ(y) · v(y) · 2/(c-k) dy
  -- Inner: ∫_x f(x,y) = ∫_x ψ(x) K(x,y) v(y) dx = v(y) · ∫_x ψ(x) K(x,y) dx ≤ v(y) · ψ(y) · 2/(c-k)
  have h_inner_bound : ∀ y : ℝ,
      ∫ x : ℝ, f x y ≤ v y * (psi.weight y * (2 / (c - k))) := by
    intro y
    have h_eq :
        (fun x : ℝ => f x y) =
          (fun x : ℝ => v y * (psi.weight x * Real.exp (-c * |x - y|))) := by
      funext x
      change psi.weight x * Real.exp (-c * |x - y|) * v y =
        v y * (psi.weight x * Real.exp (-c * |x - y|))
      ring
    rw [h_eq, MeasureTheory.integral_const_mul]
    have h_kw_raw :=
      kernel_weight_integral_le_psi psi hc hk_nn hk_lt hk_bound y
    have h_kw :
        ∫ x : ℝ, psi.weight x * Real.exp (-c * |x - y|) ≤
          psi.weight y * (2 / (c - k)) := by
      have h_flip :
          (fun x : ℝ => psi.weight x * Real.exp (-c * |x - y|)) =
            (fun x : ℝ => Real.exp (-c * |x - y|) * psi.weight x) := by
        funext x; ring
      rw [h_flip]
      exact h_kw_raw
    exact mul_le_mul_of_nonneg_left h_kw (hv_nn y)
  have hint_LHS : Integrable (fun y : ℝ => ∫ x : ℝ, f x y) :=
    hjoint.integral_prod_right
  have hint_RHS : Integrable
      (fun y : ℝ => v y * (psi.weight y * (2 / (c - k)))) := by
    have : (fun y : ℝ => v y * (psi.weight y * (2 / (c - k)))) =
        (fun y : ℝ => (2 / (c - k)) * (psi.weight y * v y)) := by
      funext y; ring
    rw [this]
    exact hv_int.const_mul _
  have hbound :
      ∫ y : ℝ, ∫ x : ℝ, f x y ≤
        ∫ y : ℝ, v y * (psi.weight y * (2 / (c - k))) :=
    MeasureTheory.integral_mono hint_LHS hint_RHS h_inner_bound
  -- Simplify RHS to 2/(c-k) · ∫ψv
  have hRHS_eq :
      ∫ y : ℝ, v y * (psi.weight y * (2 / (c - k))) =
        2 / (c - k) * ∫ y : ℝ, psi.weight y * v y := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext y; ring
  rw [hRHS_eq] at hbound
  exact hbound

/-! ### RHS integrability discharge for Step 4 -/

/-- The RHS function `(√l)^p · C_J · (∫_y K v) · ψ(x)` is integrable in x.
Reduces via `Integrable.integral_prod_left` on the joint integrability
from `joint_kernel_weight_v_integrable`. -/
theorem psi_kernel_v_integral_integrable
    (psi : ExponentialWeight) {c k : ℝ} (hc : 0 < c) (hk_nn : 0 ≤ k)
    (hk_lt : k < c)
    (hk_bound : ∀ z, |deriv psi.weight z| ≤ k * psi.weight z)
    {v : ℝ → ℝ} (hv_nn : ∀ y, 0 ≤ v y) (hv_meas : Measurable v)
    (hv_int : Integrable (fun y : ℝ => psi.weight y * v y)) :
    Integrable
      (fun x : ℝ => psi.weight x *
        (∫ y : ℝ, Real.exp (-c * |x - y|) * v y)) := by
  set f : ℝ → ℝ → ℝ :=
    fun x y => psi.weight x * Real.exp (-c * |x - y|) * v y
  have hjoint :=
    joint_kernel_weight_v_integrable psi hc hk_nn hk_lt hk_bound hv_nn hv_meas hv_int
  -- Show the function in x equals (fun x => ∫ y, f x y)
  have h_eq :
      (fun x : ℝ => psi.weight x *
        (∫ y : ℝ, Real.exp (-c * |x - y|) * v y)) =
        (fun x : ℝ => ∫ y : ℝ, f x y) := by
    funext x
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext y
    change psi.weight x * (Real.exp (-c * |x - y|) * v y) =
      psi.weight x * Real.exp (-c * |x - y|) * v y
    ring
  rw [h_eq]
  exact hjoint.integral_prod_left

/-! ### Final Lemma 2.5 with explicit k -/

/-- **Lemma 2.5 with explicit `k < √l`**: full weighted resolvent-gradient
estimate, assembled from the step 2c pointwise bound, step 7a RHS
integrability, step 6 Fubini swap + weight transfer, and step 4 le_trans
wrapper.  Constant `C := √l^p · (μ/(2√l))^p · (2/√l)^(p-1) · 2/(√l - k)`. -/
theorem Lemma_2_5_with_explicit_k
    (psi : ExponentialWeight) {pExp gamma l mu k : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hpExp : 1 ≤ pExp)
    (hgamma : 0 < gamma) (hk_nn : 0 ≤ k)
    (hk_lt : k < Real.sqrt l)
    (hk_bound : ∀ z, |deriv psi.weight z| ≤ k * psi.weight z)
    {u : ℝ → ℝ} (hu : IsCUnifBdd u) (hu_nn : ∀ y, 0 ≤ u y)
    (hint_hyp :
      Integrable
        (fun x : ℝ => ((u x) ^ gamma) ^ pExp * psi.weight x)) :
    Integrable
      (fun x : ℝ =>
        |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
          psi.weight x) ∧
    ∫ x : ℝ,
        |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
          psi.weight x ≤
      ((Real.sqrt l) ^ pExp *
          ((mu / (2 * Real.sqrt l)) ^ pExp *
            (2 / Real.sqrt l) ^ (pExp - 1) *
            (2 / (Real.sqrt l - k)))) *
        ∫ x : ℝ, ((u x) ^ gamma) ^ pExp * psi.weight x := by
  set c : ℝ := Real.sqrt l with hc_def
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hl
  have hpExp_pos : 0 < pExp := lt_of_lt_of_le zero_lt_one hpExp
  have hu_gamma_nn : ∀ y, 0 ≤ (u y) ^ gamma := fun y =>
    Real.rpow_nonneg (hu_nn y) gamma
  have hu_gamma_bdd : IsCUnifBdd (fun y => (u y) ^ gamma) := by
    rcases hu.2 with ⟨M, hM⟩
    exact ⟨hu.1.rpow_const (fun y => Or.inr hgamma.le),
      ⟨M ^ gamma, fun y => by
        rw [abs_of_nonneg (hu_gamma_nn y)]
        have hM_nn : 0 ≤ M := le_trans (abs_nonneg (u 0)) (hM 0)
        exact Real.rpow_le_rpow (hu_nn y)
          (by simpa [abs_of_nonneg (hu_nn y)] using hM y) hgamma.le⟩⟩
  set v : ℝ → ℝ := fun y => ((u y) ^ gamma) ^ pExp with hv_def
  have hv_nn : ∀ y, 0 ≤ v y := fun y => Real.rpow_nonneg (hu_gamma_nn y) pExp
  have h_u_gamma_cont : Continuous (fun y => (u y) ^ gamma) :=
    hu.1.rpow_const (fun y => Or.inr hgamma.le)
  have h_v_cont : Continuous v := by
    rw [hv_def]
    exact h_u_gamma_cont.rpow_const (fun y => Or.inr hpExp_pos.le)
  have hv_meas : Measurable v := h_v_cont.measurable
  have hv_int :
      Integrable (fun y : ℝ => psi.weight y * v y) := by
    have h_eq : (fun x : ℝ => ((u x) ^ gamma) ^ pExp * psi.weight x) =
        (fun y : ℝ => psi.weight y * v y) := by
      funext y
      show ((u y) ^ gamma) ^ pExp * psi.weight y = psi.weight y * v y
      rw [hv_def]; ring
    rw [h_eq] at hint_hyp
    exact hint_hyp
  have hRHS_int_bare :
      Integrable
        (fun x : ℝ => psi.weight x *
          (∫ y : ℝ, Real.exp (-c * |x - y|) * v y)) :=
    psi_kernel_v_integral_integrable psi hc_pos hk_nn hk_lt hk_bound hv_nn hv_meas hv_int
  set Cinner : ℝ :=
    (mu / (2 * Real.sqrt l)) ^ pExp *
      (2 / Real.sqrt l) ^ (pExp - 1) with hCinner_def
  set Couter : ℝ := (Real.sqrt l) ^ pExp with hCouter_def
  have hRHS_int_full :
      Integrable
        (fun x : ℝ =>
          Couter *
            (Cinner *
              (∫ y : ℝ,
                Real.exp (-Real.sqrt l * |x - y|) * ((u y) ^ gamma) ^ pExp)) *
            psi.weight x) := by
    have h_eq :
        (fun x : ℝ =>
            Couter *
              (Cinner *
                (∫ y : ℝ,
                  Real.exp (-Real.sqrt l * |x - y|) * ((u y) ^ gamma) ^ pExp)) *
              psi.weight x) =
          (fun x : ℝ =>
            (Couter * Cinner) *
              (psi.weight x *
                (∫ y : ℝ,
                  Real.exp (-c * |x - y|) * v y))) := by
      funext x
      show Couter *
            (Cinner *
              (∫ y : ℝ,
                Real.exp (-Real.sqrt l * |x - y|) * ((u y) ^ gamma) ^ pExp)) *
            psi.weight x =
          (Couter * Cinner) *
            (psi.weight x *
              (∫ y : ℝ,
                Real.exp (-c * |x - y|) * v y))
      rw [hc_def, hv_def]
      ring
    rw [h_eq]
    exact hRHS_int_bare.const_mul (Couter * Cinner)
  have h_deriv_meas :
      Measurable (deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z)) :=
    measurable_deriv _
  have h_psi_meas : Measurable psi.weight :=
    (psi.smooth.differentiable two_ne_zero).continuous.measurable
  have h_abs_meas : Measurable
      (fun x : ℝ => |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x|) := by
    have := h_deriv_meas.norm
    simpa [Real.norm_eq_abs] using this
  have h_abs_pow_meas : Measurable
      (fun x : ℝ =>
        |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp) :=
    h_abs_meas.pow_const pExp
  have hLHS_meas :
      Measurable
        (fun x : ℝ =>
          |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
            psi.weight x) :=
    h_abs_pow_meas.mul h_psi_meas
  have hLHS_int :
      Integrable
        (fun x : ℝ =>
          |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
            psi.weight x) := by
    refine hRHS_int_full.mono' hLHS_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    have hbd := psi_deriv_pExp_weighted_le_kernel_weighted psi (u := fun y => (u y)^gamma)
      hl hmu hpExp hu_gamma_bdd hu_gamma_nn x
    have hψ_nn : 0 ≤ psi.weight x := (psi.pos x).le
    have h_LHS_nn :
        0 ≤ |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
            psi.weight x :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) pExp) hψ_nn
    rw [Real.norm_eq_abs, abs_of_nonneg h_LHS_nn]
    change |deriv _ x| ^ pExp * psi.weight x ≤
        Couter *
          (Cinner *
            (∫ y : ℝ, Real.exp (-Real.sqrt l * |x - y|) * ((u y) ^ gamma) ^ pExp)) *
          psi.weight x
    rw [hCouter_def, hCinner_def]
    exact hbd
  have hFub := kernel_v_psi_double_integral_le psi hc_pos hk_nn hk_lt hk_bound
    hv_nn hv_meas hv_int
  set C : ℝ := Couter * Cinner * (2 / (c - k)) with hC_def
  have hCinner_nn : 0 ≤ Cinner := by
    rw [hCinner_def]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (by positivity) _)
  have hCouter_nn : 0 ≤ Couter := by
    rw [hCouter_def]
    exact Real.rpow_nonneg (Real.sqrt_nonneg l) _
  have hC_outer_inner_nn : 0 ≤ Couter * Cinner := mul_nonneg hCouter_nn hCinner_nn
  have hFub_scaled :
      (Couter * Cinner) *
        (∫ x : ℝ, psi.weight x *
          (∫ y : ℝ, Real.exp (-c * |x - y|) * v y)) ≤
      C * ∫ y : ℝ, psi.weight y * v y := by
    rw [hC_def]
    have := mul_le_mul_of_nonneg_left hFub hC_outer_inner_nn
    linarith
  have hRHS_int_eq :
      ∫ x : ℝ,
          Couter *
            (Cinner *
              (∫ y : ℝ,
                Real.exp (-Real.sqrt l * |x - y|) * ((u y) ^ gamma) ^ pExp)) *
            psi.weight x =
        (Couter * Cinner) *
          ∫ x : ℝ, psi.weight x *
            (∫ y : ℝ, Real.exp (-c * |x - y|) * v y) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext x
    rw [hc_def, hv_def]
    ring
  have hFub_le :
      (∫ x : ℝ,
        Couter *
          (Cinner *
            (∫ y : ℝ,
              Real.exp (-Real.sqrt l * |x - y|) * ((u y) ^ gamma) ^ pExp)) *
          psi.weight x) ≤
      C * ∫ y : ℝ, psi.weight y * v y := by
    rw [hRHS_int_eq]
    exact hFub_scaled
  have h_target_RHS_eq :
      C * ∫ y : ℝ, psi.weight y * v y =
        C * ∫ x : ℝ, ((u x) ^ gamma) ^ pExp * psi.weight x := by
    congr 1
    rw [hv_def]
    have h_eq :
        (fun y : ℝ => psi.weight y * ((u y) ^ gamma) ^ pExp) =
          (fun x : ℝ => ((u x) ^ gamma) ^ pExp * psi.weight x) := by
      funext y; ring
    rw [h_eq]
  rw [h_target_RHS_eq] at hFub_le
  have hassemble :=
    Lemma_2_5_with_explicit_k_via_Fubini_hypothesis (psi := psi)
      (pExp := pExp) (gamma := gamma) (l := l) (mu := mu) (C := C)
      hl hmu hpExp hu_gamma_bdd hu_gamma_nn hLHS_int hRHS_int_full hFub_le
  have hC_full_eq :
      C =
        (Real.sqrt l) ^ pExp *
          ((mu / (2 * Real.sqrt l)) ^ pExp *
            (2 / Real.sqrt l) ^ (pExp - 1) *
            (2 / (Real.sqrt l - k))) := by
    rw [hC_def, hCouter_def, hCinner_def, hc_def]
    ring
  rw [hC_full_eq] at hassemble
  exact ⟨hLHS_int, hassemble⟩

/-! ### Paper-form RHS for the explicit-k estimate -/

/-- Explicit-k Lemma 2.5 with the right-hand side written in the original
Paper1 power form `u^(γp)`.  The proof is just the nonnegative-base identity
`(u^γ)^p = u^(γp)` on top of `Lemma_2_5_with_explicit_k`. -/
theorem Lemma_2_5_with_explicit_k_original_power
    (psi : ExponentialWeight) {pExp gamma l mu k : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hpExp : 1 ≤ pExp)
    (hgamma : 0 < gamma) (hk_nn : 0 ≤ k)
    (hk_lt : k < Real.sqrt l)
    (hk_bound : ∀ z, |deriv psi.weight z| ≤ k * psi.weight z)
    {u : ℝ → ℝ} (hu : IsCUnifBdd u) (hu_nn : ∀ y, 0 ≤ u y)
    (hint_hyp :
      Integrable
        (fun x : ℝ => (u x) ^ (gamma * pExp) * psi.weight x)) :
    Integrable
      (fun x : ℝ =>
        |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
          psi.weight x) ∧
    ∫ x : ℝ,
        |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
          psi.weight x ≤
      ((Real.sqrt l) ^ pExp *
          ((mu / (2 * Real.sqrt l)) ^ pExp *
            (2 / Real.sqrt l) ^ (pExp - 1) *
            (2 / (Real.sqrt l - k)))) *
        ∫ x : ℝ, (u x) ^ (gamma * pExp) * psi.weight x := by
  have hpow_eq :
      (fun x : ℝ => ((u x) ^ gamma) ^ pExp * psi.weight x) =
        (fun x : ℝ => (u x) ^ (gamma * pExp) * psi.weight x) := by
    funext x
    rw [← Real.rpow_mul (hu_nn x) gamma pExp]
  have hint_explicit :
      Integrable
        (fun x : ℝ => ((u x) ^ gamma) ^ pExp * psi.weight x) := by
    rw [hpow_eq]
    exact hint_hyp
  obtain ⟨hLHS_int, hmain⟩ :=
    Lemma_2_5_with_explicit_k psi hl hmu hpExp hgamma hk_nn hk_lt
      hk_bound hu hu_nn hint_explicit
  refine ⟨hLHS_int, ?_⟩
  have hintegral_eq :
      (∫ x : ℝ, ((u x) ^ gamma) ^ pExp * psi.weight x) =
        ∫ x : ℝ, (u x) ^ (gamma * pExp) * psi.weight x := by
    rw [hpow_eq]
  rw [hintegral_eq] at hmain
  exact hmain

/-! ### `k_dab` specialization of Lemma 2.5 -/

/-! ### Resolvent-admissible weights

The unrestricted `ExponentialWeight` structure records only that some finite
log-derivative envelope exists.  The weighted whole-line resolvent estimate
needs that envelope below the resolvent decay rate.  This subtype keeps that
smallness as part of the weight data instead of exposing it as a per-use proof
argument. -/

/-! ### Paper Lemma 2.5 closure -/

/-- Paper1 Lemma 2.5 in the corrected statement shape from `Statements.lean`.
The paper's `κ₁ << 1` is witnessed here by `κ₁ < √l / 2`, which makes the
constant uniform over all admissible weights with that derivative envelope. -/
theorem lemma_2_5 : Lemma_2_5 := by
  intro pExp gamma l mu hpExp hgamma hl hmu
  set s : ℝ := Real.sqrt l with hs_def
  have hs_pos : 0 < s := by
    rw [hs_def]
    exact Real.sqrt_pos.mpr hl
  refine ⟨s / 2, by positivity, ?_⟩
  set C : ℝ :=
    s ^ pExp *
      ((mu / (2 * s)) ^ pExp *
        (2 / s) ^ (pExp - 1) *
        (4 / s)) with hC_def
  refine ⟨C, ?_, ?_⟩
  · have hCouter_pos : 0 < s ^ pExp :=
      Real.rpow_pos_of_pos hs_pos _
    have hC1_pos : 0 < (mu / (2 * s)) ^ pExp :=
      Real.rpow_pos_of_pos (by positivity) _
    have hC2_pos : 0 < (2 / s) ^ (pExp - 1) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hC3_pos : 0 < 4 / s := by positivity
    positivity
  · intro k hk_nn hk_small u psi hu hu_nn hk_bound _hk_second hint
    have hk_lt_sqrt : k < Real.sqrt l := by
      rw [← hs_def]
      nlinarith
    obtain ⟨hLHS_int, hmain⟩ :=
      Lemma_2_5_with_explicit_k_original_power psi hl hmu (le_of_lt hpExp)
        hgamma hk_nn hk_lt_sqrt hk_bound hu hu_nn hint
    refine ⟨hLHS_int, le_trans hmain ?_⟩
    have hden_pos : 0 < s - k := by nlinarith
    have hkernel_le : 2 / (s - k) ≤ 4 / s := by
      rw [div_le_div_iff₀ hden_pos hs_pos]
      nlinarith
    set A : ℝ :=
      s ^ pExp * ((mu / (2 * s)) ^ pExp * (2 / s) ^ (pExp - 1)) with hA_def
    have hA_nn : 0 ≤ A := by
      positivity
    have hconst_le :
        (Real.sqrt l) ^ pExp *
            ((mu / (2 * Real.sqrt l)) ^ pExp *
              (2 / Real.sqrt l) ^ (pExp - 1) *
              (2 / (Real.sqrt l - k))) ≤
          C := by
      rw [← hs_def]
      calc
        s ^ pExp *
            ((mu / (2 * s)) ^ pExp *
              (2 / s) ^ (pExp - 1) * (2 / (s - k)))
            = A * (2 / (s - k)) := by
              rw [hA_def]
              ring
        _ ≤ A * (4 / s) := mul_le_mul_of_nonneg_left hkernel_le hA_nn
        _ = C := by
              rw [hA_def, hC_def]
              ring
    have hRHS_nonneg :
        0 ≤ ∫ x : ℝ, (u x) ^ (gamma * pExp) * psi.weight x := by
      refine integral_nonneg (fun x => ?_)
      exact mul_nonneg
        (Real.rpow_nonneg (hu_nn x) (gamma * pExp))
        (psi.weight_nonneg x)
    exact mul_le_mul_of_nonneg_right hconst_le hRHS_nonneg

/-! ### Section 5 arbitrary-wave signal-derivative estimates -/

/-- A pure moving-frame `L²` closure lemma: a nonnegative weighted energy
bounded eventually by any scalar function tending to zero converges to zero.
This is the analytic endpoint needed after deriving a perturbation energy
estimate. -/
theorem WeightedL2MovingFrameConvergence.of_eventual_bound_tendsto_zero
    {η c : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ} {B : ℝ → ℝ}
    (hB : Tendsto B atTop (𝓝 0))
    (hbound :
      ∀ᶠ t in atTop,
        ∫ x : ℝ, Real.exp (2 * η * x) * |u t x - U (x - c * t)| ^ 2 ≤ B t) :
    WeightedL2MovingFrameConvergence η c u U := by
  unfold WeightedL2MovingFrameConvergence
  have hnonneg :
      ∀ᶠ t in atTop,
        0 ≤ ∫ x : ℝ, Real.exp (2 * η * x) *
          |u t x - U (x - c * t)| ^ 2 := by
    exact Eventually.of_forall fun t => by
      exact integral_nonneg fun x => by
        exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  exact squeeze_zero' hnonneg hbound hB

/-- Exponential weighted-energy decay is enough for moving-frame weighted
`L²` convergence.  The coefficient `A` is intentionally unrestricted: the
eventual upper bound itself carries any required sign information. -/
theorem WeightedL2MovingFrameConvergence.of_eventual_exponential_decay
    {η c lam A : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hlam : 0 < lam)
    (hdecay :
      ∀ᶠ t in atTop,
        ∫ x : ℝ, Real.exp (2 * η * x) * |u t x - U (x - c * t)| ^ 2 ≤
          A * Real.exp (-lam * t)) :
    WeightedL2MovingFrameConvergence η c u U := by
  have hmul0 : Tendsto (fun t : ℝ => t * lam) atTop atTop :=
    Filter.tendsto_id.atTop_mul_const hlam
  have hmul : Tendsto (fun t : ℝ => lam * t) atTop atTop := by
    simpa [mul_comm] using hmul0
  have hneg : Tendsto (fun t : ℝ => -(lam * t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hmul
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(lam * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hupper :
      Tendsto (fun t : ℝ => A * Real.exp (-lam * t)) atTop (𝓝 0) := by
    have hmul_exp :
        Tendsto (fun t : ℝ => A * Real.exp (-(lam * t))) atTop (𝓝 (A * 0)) :=
      tendsto_const_nhds.mul hexp
    simpa using hmul_exp
  exact
    WeightedL2MovingFrameConvergence.of_eventual_bound_tendsto_zero
      hupper hdecay

/-- A right-tail asymptotic at rate `κ₁` gives an eventual pointwise
exponential error bound against the leading tail `exp (-κx)`. -/
theorem HasWaveRightTailAsymptotic.eventually_abs_sub_exp_le
    {c κ₁ : ℝ} {U : ℝ → ℝ}
    (h : HasWaveRightTailAsymptotic c κ₁ U) :
    ∀ᶠ x in atTop,
      |U x - Real.exp (-(kappa c) * x)| ≤ Real.exp (-κ₁ * x) := by
  have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
    Metric.ball_mem_nhds _ zero_lt_one
  filter_upwards [h.eventually hball] with x hx
  set e : ℝ := Real.exp (-(kappa c * x))
  set r : ℝ := U x / e - 1
  have he_pos : 0 < e := by
    dsimp [e]
    exact Real.exp_pos _
  have hxle :
      |Real.exp ((κ₁ - kappa c) * x) * r| ≤ (1 : ℝ) := by
    have hxlt :
        ‖Real.exp ((κ₁ - kappa c) * x) *
            (U x / Real.exp (-(kappa c * x)) - 1)‖ < (1 : ℝ) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    exact le_of_lt (by simpa [Real.norm_eq_abs, e, r] using hxlt)
  have hprod : Real.exp ((κ₁ - kappa c) * x) * |r| ≤ (1 : ℝ) := by
    simpa [abs_mul, abs_of_nonneg (Real.exp_nonneg _)] using hxle
  have hr : |r| ≤ Real.exp (-(κ₁ - kappa c) * x) := by
    calc
      |r| =
          (Real.exp ((κ₁ - kappa c) * x))⁻¹ *
            (Real.exp ((κ₁ - kappa c) * x) * |r|) := by
            field_simp [Real.exp_ne_zero]
      _ ≤ (Real.exp ((κ₁ - kappa c) * x))⁻¹ * 1 := by
        exact mul_le_mul_of_nonneg_left hprod
          (inv_nonneg.mpr (Real.exp_nonneg _))
      _ = Real.exp (-(κ₁ - kappa c) * x) := by
        rw [← Real.exp_neg, mul_one]
        congr 1
        ring
  calc
    |U x - Real.exp (-(kappa c) * x)| = e * |r| := by
      have hsub : U x - e = e * r := by
        dsimp [r]
        field_simp [ne_of_gt he_pos]
      rw [show Real.exp (-(kappa c) * x) = e by
        dsimp [e]
        congr 1
        ring, hsub, abs_mul,
        abs_of_nonneg he_pos.le]
    _ ≤ e * Real.exp (-(κ₁ - kappa c) * x) :=
      mul_le_mul_of_nonneg_left hr he_pos.le
    _ = Real.exp (-κ₁ * x) := by
      dsimp [e]
      rw [← Real.exp_add]
      congr 1
      ring

/-- Two profiles with the same right-tail asymptotic rate differ by twice
the eventual tail-error envelope. -/
theorem HasWaveRightTailAsymptotic.eventually_abs_sub_abs_le_two_exp
    {c κ₁ : ℝ} {U₁ U₂ : ℝ → ℝ}
    (h₁ : HasWaveRightTailAsymptotic c κ₁ U₁)
    (h₂ : HasWaveRightTailAsymptotic c κ₁ U₂) :
    ∀ᶠ x in atTop,
      |U₂ x - U₁ x| ≤ 2 * Real.exp (-κ₁ * x) := by
  filter_upwards [h₁.eventually_abs_sub_exp_le,
    h₂.eventually_abs_sub_exp_le] with x hx₁ hx₂
  let E : ℝ := Real.exp (-(kappa c) * x)
  have htri :
      |U₂ x - U₁ x| ≤ |U₂ x - E| + |U₁ x - E| := by
    have h :=
      abs_sub_le (U₂ x - E) 0 (U₁ x - E)
    have hsub : (U₂ x - E) - (U₁ x - E) = U₂ x - U₁ x := by ring
    simpa [hsub, abs_neg, abs_sub_comm] using h
  calc
    |U₂ x - U₁ x| ≤ |U₂ x - E| + |U₁ x - E| := htri
    _ ≤ Real.exp (-κ₁ * x) + Real.exp (-κ₁ * x) :=
      add_le_add (by simpa [E] using hx₂) (by simpa [E] using hx₁)
    _ = 2 * Real.exp (-κ₁ * x) := by ring

/-- Common right-tail asymptotics at rate `κ₁` imply the weighted initial
closeness needed to use wave `U₂` as nearby Cauchy data for stability around
`U₁`, as long as the stability weight lies below `κ₁`. -/
theorem WeightedL2InitialCloseness.of_common_waveRightTailAsymptotic
    {p : CMParams} {c η κ₁ : ℝ} {U₁ U₂ : ℝ → ℝ}
    (hη : 0 < η) (hηκ₁ : η < κ₁)
    (hU₁_cont : Continuous U₁) (hU₂_cont : Continuous U₂)
    (hbound₁ : HasWaveUpperTailBound p c U₁)
    (hbound₂ : HasWaveUpperTailBound p c U₂)
    (htail₁ : HasWaveRightTailAsymptotic c κ₁ U₁)
    (htail₂ : HasWaveRightTailAsymptotic c κ₁ U₂) :
    WeightedL2InitialCloseness η U₂ U₁ := by
  refine
    WeightedL2InitialCloseness.of_left_exp_bound_eventual_right_exp_bound
      (η := η) (δ := 2 * (κ₁ - η)) hη (by linarith) ?_ ?_ ?_
  · exact
      (Continuous.mul
        (Real.continuous_exp.comp
          ((continuous_const.mul continuous_const).mul continuous_id))
        ((hU₂_cont.sub hU₁_cont).abs.pow 2)).aestronglyMeasurable
  · have hM_pos : 0 < MChi p :=
      lt_of_lt_of_le (hbound₁.pos 0) (hbound₁.le_MChi 0)
    refine ⟨(2 * MChi p) ^ 2, sq_nonneg _, fun x => ?_⟩
    exact
      weightedL2_integrand_norm_le_of_abs_sub_le
        (η := η) (A := 2 * MChi p)
        (u₀ := U₂) (U := U₁) (by linarith)
        (hbound₁.abs_sub_le_two_MChi hbound₂ x)
  · have hevent :
        ∀ᶠ x in atTop, |U₂ x - U₁ x| ≤ 2 * Real.exp (-κ₁ * x) :=
      htail₁.eventually_abs_sub_abs_le_two_exp htail₂
    rcases eventually_atTop.1 hevent with ⟨R, hR⟩
    refine ⟨R, 4, by norm_num, fun x hx => ?_⟩
    have habs : |U₂ x - U₁ x| ≤ 2 * Real.exp (-κ₁ * x) :=
      hR x (le_of_lt hx)
    have hraw :=
      weightedL2_integrand_norm_le_of_abs_sub_le_exp
        (η := η) (β := κ₁) (B := 2)
        (u₀ := U₂) (U := U₁) (by norm_num : (0 : ℝ) ≤ 2) habs
    convert hraw using 2
    ring

/-! ### Unit-resolvent specialization of Lemma_2_5_with_explicit_k -/

/-! ### Existential Lemma 2.5 for ψ-class with k < √l -/

/-! ### Lemma 2.5 with explicit ε margin -/

/-! ### CMParams-flavored existential ε form -/

/-! ### CMParams + (l, μ) = (1, 1) ε form -/

/-! ### Lemma_2_5 from a ψ-extracted-k witness -/


/-! ### Legacy restricted small-k ψ-class wrapper -/

/-! ### Uniform-k ψ-class assumption for full Lemma 2.5

The full `Lemma_2_5` Prop in `Statements.lean` requires `∃ C > 0` uniform
over all `psi : ExponentialWeight`, which the class-wide `deriv_abs_le`
existential does not guarantee.  We expose a `UniformKBound` predicate
that packages a single ψ-uniform k bound; on this restricted class, the
ε-explicit closure becomes the full `∃C > 0, ∀ψ` shape. -/

end Chemotaxis.Paper1

end
