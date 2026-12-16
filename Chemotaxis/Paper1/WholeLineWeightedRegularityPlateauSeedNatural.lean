import Chemotaxis.Paper1.WholeLineWeightedRegularityPointwiseEnvelopeNatural
import Chemotaxis.Paper1.WholeLineWeightedRegularityLeftTailBarrierNatural
import Chemotaxis.Paper1.WholeLineWeightedRegularityGlobalSliceH0Natural
import Chemotaxis.Paper1.WholeLineWeightedRegularityGlobalStrictPositivityNatural
import Chemotaxis.Paper1.WholeLineWeightedRegularitySlice
import Chemotaxis.Paper1.WholeLineWeightedRegularityWaveStaticNatural
import Chemotaxis.Paper1.WholeLineWeightedRegularitySecondDeriv

open Chemotaxis.Paper1

open Filter MeasureTheory Set Topology Real

noncomputable section

namespace Chemotaxis.Paper1

/-!
# A positive-time lower-plateau seed

This file supplies the initial ordering needed by the dynamic lower-barrier
comparison.  It combines the one-sided initial floor, the uniform initial
trace, the positive-time weighted `H¹` envelope, and the wave's sharp right
tail.  No global positive floor is assumed.
-/


/-- The sharp wave tail and a faster weighted-error envelope give a fixed
fraction of the leading exponential as an eventual lower bound. -/
theorem eventually_half_exp_le_of_wave_tail_and_weighted_envelope
    {c κ₁ eta C : ℝ} {w U : ℝ → ℝ}
    (hκ₁ : kappa c < κ₁) (heta : kappa c < eta)
    (henv : ∀ x, |w x - U x| ≤ C * Real.exp (-eta * x))
    (htail : HasWaveRightTailAsymptotic c κ₁ U) :
    ∀ᶠ x in atTop,
      (1 / 2 : ℝ) * Real.exp (-(kappa c) * x) ≤ w x := by
  have hgap₁ : 0 < κ₁ - kappa c := sub_pos.mpr hκ₁
  have hgapeta : 0 < eta - kappa c := sub_pos.mpr heta
  have hlin₁ : Tendsto (fun x : ℝ => -(κ₁ - kappa c) * x) atTop atBot := by
    have h := tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_mul_const hgap₁)
    exact h.congr' (Filter.Eventually.of_forall fun x => by
      simp only [Function.comp_apply, id_eq]
      ring)
  have hlineta : Tendsto (fun x : ℝ => -(eta - kappa c) * x) atTop atBot := by
    have h := tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_mul_const hgapeta)
    exact h.congr' (Filter.Eventually.of_forall fun x => by
      simp only [Function.comp_apply, id_eq]
      ring)
  have hexp₁ : Tendsto
      (fun x : ℝ => Real.exp (-(κ₁ - kappa c) * x))
      atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hlin₁
  have hexpeta : Tendsto
      (fun x : ℝ => C * Real.exp (-(eta - kappa c) * x))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlineta)
  have hsmall₁ : ∀ᶠ x in atTop,
      Real.exp (-(κ₁ - kappa c) * x) < (1 / 4 : ℝ) :=
    (tendsto_order.1 hexp₁).2 _ (by norm_num)
  have hsmalleta : ∀ᶠ x in atTop,
      C * Real.exp (-(eta - kappa c) * x) < (1 / 4 : ℝ) :=
    (tendsto_order.1 hexpeta).2 _ (by norm_num)
  filter_upwards [htail.eventually_abs_sub_exp_le, hsmall₁, hsmalleta]
      with x htailx hsmall₁x hsmalletax
  have htailquarter :
      Real.exp (-κ₁ * x) ≤
        (1 / 4 : ℝ) * Real.exp (-(kappa c) * x) := by
    calc
      Real.exp (-κ₁ * x) =
          Real.exp (-(kappa c) * x) *
            Real.exp (-(κ₁ - kappa c) * x) := by
              rw [← Real.exp_add]
              congr 1
              ring
      _ ≤ Real.exp (-(kappa c) * x) * (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_lt hsmall₁x) (Real.exp_nonneg _)
      _ = (1 / 4 : ℝ) * Real.exp (-(kappa c) * x) := by ring
  have henvquarter :
      C * Real.exp (-eta * x) ≤
        (1 / 4 : ℝ) * Real.exp (-(kappa c) * x) := by
    calc
      C * Real.exp (-eta * x) =
          C * (Real.exp (-(kappa c) * x) *
            Real.exp (-(eta - kappa c) * x)) := by
              rw [← Real.exp_add]
              congr 2
              ring
      _ = Real.exp (-(kappa c) * x) *
            (C * Real.exp (-(eta - kappa c) * x)) := by ring
      _ ≤ Real.exp (-(kappa c) * x) * (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_lt hsmalletax) (Real.exp_nonneg _)
      _ = (1 / 4 : ℝ) * Real.exp (-(kappa c) * x) := by ring
  have hUlower :
      Real.exp (-(kappa c) * x) - Real.exp (-κ₁ * x) ≤ U x := by
    linarith [neg_le_of_abs_le htailx]
  have hwlower : U x - C * Real.exp (-eta * x) ≤ w x := by
    linarith [neg_le_of_abs_le (henv x)]
  linarith

/-- If the second exponent is below twice the leading exponent, the height
of the patched plateau is at most half of the leading exponential evaluated
at its splice point. -/
theorem lowerBarrierRaw_xplus_le_half_exp_of_lt_two
    {kappa kappaTilde D : ℝ}
    (hkappa : 0 < kappa) (hgap : 0 < kappaTilde - kappa)
    (hcap : kappaTilde < 2 * kappa) (hD : 0 < D) :
    lowerBarrierRaw kappa kappaTilde D
        (lowerBarrierXPlus kappa kappaTilde D) ≤
      (1 / 2 : ℝ) *
        Real.exp (-kappa * lowerBarrierXPlus kappa kappaTilde D) := by
  have hkappaTilde : 0 < kappaTilde := by linarith
  have hcrit := lowerBarrierRaw_deriv_eq_zero_at_xplus
    hkappa hgap hD
  rw [lowerBarrierRaw_deriv] at hcrit
  have hBpos :
      0 < D * Real.exp (-kappaTilde *
        lowerBarrierXPlus kappa kappaTilde D) := by positivity
  have hscale :
      kappaTilde *
          (D * Real.exp (-kappaTilde *
            lowerBarrierXPlus kappa kappaTilde D)) <
        2 * kappa *
          (D * Real.exp (-kappaTilde *
            lowerBarrierXPlus kappa kappaTilde D)) :=
    mul_lt_mul_of_pos_right hcap hBpos
  unfold lowerBarrierRaw
  nlinarith [Real.exp_pos (-kappa *
    lowerBarrierXPlus kappa kappaTilde D)]




section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
