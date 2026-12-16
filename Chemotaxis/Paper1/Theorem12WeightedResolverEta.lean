import Chemotaxis.Paper1.Theorem12MovingFrameEnergyBounds
import Chemotaxis.Paper1.WaveRotheEllipticDerivativeKernel

open Chemotaxis.PDE
open Chemotaxis.Paper1

open Filter MeasureTheory Set

noncomputable section

namespace Chemotaxis.Paper1

/-!
# The frozen resolver on exponentially weighted `L²`

The Green kernel of `(-∂ₓₓ + 1)⁻¹` is `G(z) = (1 / 2) exp (-|z|)`.
After conjugation by `exp (eta * x)`, its exact `L¹` mass is
`1 / (1 - eta²)`.  The normalized conjugated kernel below is a convex
combination of the already-proved one-sided exponential Markov kernels.
This gives a direct Schur estimate and never assumes weighted integrability
of a solution at positive time.
-/















/-- Signed derivative-kernel representation for the frozen Green resolver. -/
theorem Psi_deriv_eq_frozenEllipticDerivKernel
    {s : ℝ → ℝ} (hs : IsCUnifBdd s) (x : ℝ) :
    deriv (Psi s 1 1) x =
      1 / 2 * ∫ y, frozenEllipticDerivKernel x y * s y := by
  have hfun :
      Psi s 1 1 = fun z =>
        1 / 2 * ∫ y, Real.exp (-(1 : ℝ) * |z - y|) * s y := by
    funext z
    unfold Psi
    simp only [Real.sqrt_one, mul_one]
  have hLeib := hasDerivAt_integral_exp_neg_mul_abs_sub_general
    (a := 1) one_pos hs x
  have hda := hLeib.const_mul (1 / 2)
  rw [hfun, hda.deriv]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  unfold frozenEllipticDerivKernel
  by_cases hyx : y ≤ x
  · simp only [hyx, if_true]
    ring_nf
  · simp only [hyx, if_false]
    ring_nf




/-! ## Resolver estimate for smooth exponential exhaustions -/

/-- A positive weight whose two-point ratio grows at most like
`exp (k * |x-y|)` conjugates the Green derivative kernel to an `L¹` kernel
of mass `1 / (1-k)`.  This is the uniform estimate used for the smooth,
non-compact exhaustion in STEP 1c. -/
theorem weighted_resolver_gradient_of_ratio_bound
    {a s : ℝ → ℝ} {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1)
    (ha : Continuous a) (ha_pos : ∀ x, 0 < a x)
    (hratio : ∀ x y, a x ≤ Real.exp (k * |x - y|) * a y)
    (hs : IsCUnifBdd s)
    (hsource : Integrable (fun y => (a y * s y) ^ 2)) :
    Integrable (fun x => (a x * deriv (Psi s 1 1) x) ^ 2) ∧
      (∫ x : ℝ, (a x * deriv (Psi s 1 1) x) ^ 2) ≤
        (1 / (1 - k)) ^ 2 * ∫ y : ℝ, (a y * s y) ^ 2 := by
  have _ := hk0
  let q : ℝ → ℝ := fun y => a y * s y
  let T : ℝ → ℝ := fun x => ∫ y : ℝ,
    laplaceMarkovKernel (1 - k) x y * |q y|
  have hgap : 0 < 1 - k := by linarith
  have hq_meas : Measurable q := (ha.mul hs.1).measurable
  have hT := laplaceMarkovKernel_l2_contraction hgap hq_meas hsource
  have hc : 0 ≤ 1 / (1 - k) := one_div_nonneg.mpr hgap.le
  have hpointKernel : ∀ x y,
      a x * ((1 / 2 : ℝ) * Real.exp (-|x - y|) * |s y|) ≤
        (1 / (1 - k)) *
          (laplaceMarkovKernel (1 - k) x y * |q y|) := by
    intro x y
    have hfac : 0 ≤
        (1 / 2 : ℝ) * Real.exp (-|x - y|) * |s y| := by positivity
    have hmul := mul_le_mul_of_nonneg_right (hratio x y) hfac
    have hay : |a y| = a y := abs_of_pos (ha_pos y)
    have hqabs : |q y| = a y * |s y| := by
      dsimp [q]
      rw [abs_mul, hay]
    calc
      a x * ((1 / 2 : ℝ) * Real.exp (-|x - y|) * |s y|) ≤
          (Real.exp (k * |x - y|) * a y) *
            ((1 / 2 : ℝ) * Real.exp (-|x - y|) * |s y|) := hmul
      _ = (1 / (1 - k)) *
          (laplaceMarkovKernel (1 - k) x y * |q y|) := by
        rw [hqabs]
        unfold laplaceMarkovKernel
        have hexp :
            Real.exp (k * |x - y|) * Real.exp (-|x - y|) =
              Real.exp (-(1 - k) * |x - y|) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [show Real.exp (k * |x - y|) * a y *
            ((1 / 2 : ℝ) * Real.exp (-|x - y|) * |s y|) =
            (1 / 2 : ℝ) *
              (Real.exp (k * |x - y|) * Real.exp (-|x - y|)) *
                (a y * |s y|) by ring,
          hexp]
        have hne : 1 - k ≠ 0 := ne_of_gt hgap
        field_simp [hne]
  have hpoint : ∀ x,
      |a x * deriv (Psi s 1 1) x| ≤ (1 / (1 - k)) * T x := by
    intro x
    have hsource_int := frozenEllipticDerivKernel_mul_integrable hs x
    have habsIntegral :
        |∫ y : ℝ, frozenEllipticDerivKernel x y * s y| ≤
          ∫ y : ℝ, Real.exp (-|x - y|) * |s y| := by
      calc
        |∫ y : ℝ, frozenEllipticDerivKernel x y * s y| =
            ‖∫ y : ℝ, frozenEllipticDerivKernel x y * s y‖ :=
          (Real.norm_eq_abs _).symm
        _ ≤ ∫ y : ℝ, ‖frozenEllipticDerivKernel x y * s y‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ y : ℝ, Real.exp (-|x - y|) * |s y| := by
          apply integral_mono hsource_int.norm
          · have hbase : Integrable
                (fun y : ℝ => Real.exp (-|x - y|) * s y) := by
              simpa [Real.sqrt_one] using
                (Psi_kernel_integrable_of_isCUnifBdd
                  (l := 1) one_pos hs x)
            simpa [Real.norm_eq_abs, abs_mul,
              abs_of_pos (Real.exp_pos _)] using hbase.norm
          · intro y
            change |frozenEllipticDerivKernel x y * s y| ≤
              Real.exp (-|x - y|) * |s y|
            rw [abs_mul]
            exact mul_le_mul
              (frozenEllipticDerivKernel_abs_le x y) le_rfl
              (abs_nonneg _) (Real.exp_nonneg _)
    calc
      |a x * deriv (Psi s 1 1) x| =
          a x * ((1 / 2 : ℝ) *
            |∫ y : ℝ, frozenEllipticDerivKernel x y * s y|) := by
        rw [Psi_deriv_eq_frozenEllipticDerivKernel hs x,
          abs_mul, abs_of_pos (ha_pos x), abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ a x * ((1 / 2 : ℝ) *
          ∫ y : ℝ, Real.exp (-|x - y|) * |s y|) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left habsIntegral (by norm_num))
          (ha_pos x).le
      _ = (a x * (1 / 2 : ℝ)) *
          ∫ y : ℝ, Real.exp (-|x - y|) * |s y| := by ring
      _ = ∫ y : ℝ,
          (a x * (1 / 2 : ℝ)) *
            (Real.exp (-|x - y|) * |s y|) := by
        rw [integral_const_mul]
      _ = ∫ y : ℝ,
          a x * ((1 / 2 : ℝ) * Real.exp (-|x - y|) * |s y|) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by ring
      _ ≤ ∫ y : ℝ, (1 / (1 - k)) *
          (laplaceMarkovKernel (1 - k) x y * |q y|) := by
        apply integral_mono
        · have hbase : Integrable
              (fun y : ℝ => Real.exp (-|x - y|) * s y) := by
            simpa [Real.sqrt_one] using
              (Psi_kernel_integrable_of_isCUnifBdd
                (l := 1) one_pos hs x)
          have hbaseAbs : Integrable
              (fun y : ℝ => Real.exp (-|x - y|) * |s y|) := by
            simpa [Real.norm_eq_abs, abs_mul,
              abs_of_pos (Real.exp_pos _)] using hbase.norm
          simpa [mul_assoc] using
            (hbaseAbs.const_mul (1 / 2)).const_mul (a x)
        · exact (laplaceMarkovKernel_mul_abs_integrable
            hgap hq_meas hsource x).const_mul (1 / (1 - k))
        · exact hpointKernel x
      _ = (1 / (1 - k)) * T x := by
        dsimp [T]
        rw [integral_const_mul]
  have hderivCont : Continuous (deriv (Psi s 1 1)) := by
    have hrep : deriv (Psi s 1 1) = fun x =>
        1 / 2 * ∫ y, frozenEllipticDerivKernelShift (x - y) * s y := by
      funext x
      rw [Psi_deriv_eq_frozenEllipticDerivKernel hs x]
      congr 1
      apply integral_congr_ae
      filter_upwards with y
      rw [frozenEllipticDerivKernel_eq_shift]
    rw [hrep]
    exact continuous_const.mul (deriv_kernel_conv_continuous hs)
  have hdom : Integrable (fun x => (1 / (1 - k)) ^ 2 * T x ^ 2) :=
    hT.1.const_mul _
  have hpointSq : ∀ x,
      (a x * deriv (Psi s 1 1) x) ^ 2 ≤
        (1 / (1 - k)) ^ 2 * T x ^ 2 := by
    intro x
    have hT0 : 0 ≤ T x := by
      dsimp [T]
      exact integral_nonneg fun y => mul_nonneg
        (laplaceMarkovKernel_nonneg hgap.le x y) (abs_nonneg _)
    have hsquare := (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg hc hT0)).mpr (hpoint x)
    simpa [sq_abs, mul_pow] using hsquare
  have hout : Integrable (fun x => (a x * deriv (Psi s 1 1) x) ^ 2) := by
    refine Integrable.mono' hdom
      ((ha.mul hderivCont).pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpointSq x
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ, (a x * deriv (Psi s 1 1) x) ^ 2) ≤
        ∫ x : ℝ, (1 / (1 - k)) ^ 2 * T x ^ 2 :=
      integral_mono hout hdom hpointSq
    _ = (1 / (1 - k)) ^ 2 * ∫ x : ℝ, T x ^ 2 := by
      rw [integral_const_mul]
    _ ≤ (1 / (1 - k)) ^ 2 * ∫ y : ℝ, (a y * s y) ^ 2 :=
      mul_le_mul_of_nonneg_left hT.2 (sq_nonneg _)

/-- STEP 1b for a positive smooth exhaustion weight with uniformly bounded
logarithmic slope. -/
theorem weighted_frozenElliptic_gradient_difference_of_ratio_bound
    (p : CMParams) {M k : ℝ} {a u1 u2 : ℝ → ℝ}
    (hM : 0 ≤ M) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (ha : Continuous a) (ha_pos : ∀ x, 0 < a x)
    (hratio : ∀ x y, a x ≤ Real.exp (k * |x - y|) * a y)
    (hu1 : IsCUnifBdd u1) (hu2 : IsCUnifBdd u2)
    (hu1_mem : ∀ x, u1 x ∈ Set.Icc (0 : ℝ) M)
    (hu2_mem : ∀ x, u2 x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable (fun x => (a x * (u2 x - u1 x)) ^ 2)) :
    Integrable (fun x =>
        (a x * (deriv (frozenElliptic p u2) x -
          deriv (frozenElliptic p u1) x)) ^ 2) ∧
      (∫ x : ℝ, (a x * (deriv (frozenElliptic p u2) x -
          deriv (frozenElliptic p u1) x)) ^ 2) ≤
        ((1 / (1 - k)) * (p.γ * M ^ (p.γ - 1))) ^ 2 *
          ∫ x : ℝ, (a x * (u2 x - u1 x)) ^ 2 := by
  let s : ℝ → ℝ := fun x => u2 x ^ p.γ - u1 x ^ p.γ
  let L : ℝ := p.γ * M ^ (p.γ - 1)
  have hs : IsCUnifBdd s := by
    dsimp [s]
    exact rpow_difference_isCUnifBdd p.hγ hu1 hu2 hu1_mem hu2_mem
  have hL0 : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg (zero_le_one.trans p.hγ)
      (Real.rpow_nonneg hM _)
  have hsourcePoint : ∀ x,
      (a x * s x) ^ 2 ≤ L ^ 2 * (a x * (u2 x - u1 x)) ^ 2 := by
    intro x
    have hp := abs_rpow_sub_rpow_le_of_mem_Icc
      p.hγ hM (hu2_mem x) (hu1_mem x)
    have ha0 : 0 ≤ a x := (ha_pos x).le
    have habs : |a x * s x| ≤ L * |a x * (u2 x - u1 x)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha0]
      dsimp [s, L]
      calc
        a x * |u2 x ^ p.γ - u1 x ^ p.γ| ≤
            a x * (p.γ * M ^ (p.γ - 1) * |u2 x - u1 x|) :=
          mul_le_mul_of_nonneg_left hp ha0
        _ = p.γ * M ^ (p.γ - 1) * (a x * |u2 x - u1 x|) := by
          ring
    have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hL0 (abs_nonneg _))).2 habs
    simpa [sq_abs, mul_pow] using hsq
  have hsourceDom : Integrable
      (fun x => L ^ 2 * (a x * (u2 x - u1 x)) ^ 2) :=
    hclose.const_mul _
  have hsourceInt : Integrable (fun x => (a x * s x) ^ 2) := by
    refine Integrable.mono' hsourceDom
      ((ha.mul hs.1).pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hsourcePoint x
  have hsourceBound :
      (∫ x : ℝ, (a x * s x) ^ 2) ≤
        L ^ 2 * ∫ x : ℝ, (a x * (u2 x - u1 x)) ^ 2 := by
    calc
      (∫ x : ℝ, (a x * s x) ^ 2) ≤
          ∫ x : ℝ, L ^ 2 * (a x * (u2 x - u1 x)) ^ 2 :=
        integral_mono hsourceInt hsourceDom hsourcePoint
      _ = L ^ 2 * ∫ x : ℝ, (a x * (u2 x - u1 x)) ^ 2 := by
        rw [integral_const_mul]
  have hgrad := weighted_resolver_gradient_of_ratio_bound
    hk0 hk1 ha ha_pos hratio hs hsourceInt
  have hdiff : ∀ x,
      deriv (frozenElliptic p u2) x - deriv (frozenElliptic p u1) x =
        deriv (Psi s 1 1) x := by
    intro x
    rw [frozenElliptic_deriv_diff_eq p hu2
      (fun y => (hu2_mem y).1) hu1 (fun y => (hu1_mem y).1) x,
      Psi_deriv_eq_frozenEllipticDerivKernel hs x]
  have hout : Integrable (fun x =>
      (a x * (deriv (frozenElliptic p u2) x -
        deriv (frozenElliptic p u1) x)) ^ 2) := by
    refine hgrad.1.congr (Eventually.of_forall fun x => ?_)
    change (a x * deriv (Psi s 1 1) x) ^ 2 =
      (a x * (deriv (frozenElliptic p u2) x -
        deriv (frozenElliptic p u1) x)) ^ 2
    rw [hdiff x]
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ, (a x * (deriv (frozenElliptic p u2) x -
        deriv (frozenElliptic p u1) x)) ^ 2) =
        ∫ x : ℝ, (a x * deriv (Psi s 1 1) x) ^ 2 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change (a x * (deriv (frozenElliptic p u2) x -
          deriv (frozenElliptic p u1) x)) ^ 2 =
            (a x * deriv (Psi s 1 1) x) ^ 2
        rw [hdiff x]
    _ ≤ (1 / (1 - k)) ^ 2 *
        ∫ x : ℝ, (a x * s x) ^ 2 := hgrad.2
    _ ≤ (1 / (1 - k)) ^ 2 *
        (L ^ 2 * ∫ x : ℝ, (a x * (u2 x - u1 x)) ^ 2) := by
      apply mul_le_mul_of_nonneg_left
      · exact hsourceBound
      · exact sq_nonneg _
    _ = ((1 / (1 - k)) * (p.γ * M ^ (p.γ - 1))) ^ 2 *
        ∫ x : ℝ, (a x * (u2 x - u1 x)) ^ 2 := by
      dsimp [L]
      ring

section Theorem12WeightedResolverEtaAxiomAudit


end Theorem12WeightedResolverEtaAxiomAudit

end Chemotaxis.Paper1
