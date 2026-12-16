import Chemotaxis.Paper1.WholeLineWeightedRegularityEventualEnergyNatural
import Chemotaxis.Paper1.WholeLineWeightedRegularityGlobalEnergyDifferentiableNatural
import Chemotaxis.Paper1.WholeLineWeightedRegularityGlobalSliceH0Natural
import Chemotaxis.Paper1.WholeLineWeightedRegularityTailEnergyDecay
import Chemotaxis.Paper1.WholeLineWeightedRegularityWaveStaticNatural

open Chemotaxis.Paper1

open Filter MeasureTheory Set Topology

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Natural weighted convergence for negative sensitivity

The canonical wave data discharge every static coefficient input of the
positive-time energy identity.  The global limsup ceiling then makes the
corrected quadratic strictly negative on a time tail.  Positive-time
differentiability, exact-weight H0 propagation, and tail-start Gronwall close
the weighted convergence statement without any endpoint regularity at time
zero.
-/

/-- For strictly negative sensitivity, the canonical whole-line Cauchy orbit
converges to the reference wave in the admissible exponentially weighted L2
moving frame. -/
theorem wholeLineCauchyGlobal_coMovingWeightedL2Convergence_chi_neg_natural
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : p.χ < 0)
    {c eta : ℝ} {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (hroot : weightRootMinus c
      (weightConcreteStabilityBudget p hregime).A
      (weightConcreteStabilityBudget p hregime).B < eta)
    (hetaCap : eta < stabilityWeightCap p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U) :
    CoMovingWeightedL2Convergence eta c
      (wholeLineCauchyGlobalU p u₀) U := by
  have hs : WaveStaticNaturalData p c U V :=
    waveStaticNaturalData_of_wave p (ne_of_lt hchi) hc hTW hbound hreg
  have heta : 0 < eta :=
    ((weightConcreteStabilityBudget p hregime).rootMinus_pos hc).trans hroot
  have heta_one : eta < 1 := by
    have hcap_one : stabilityWeightCap p ≤ 1 := by
      unfold stabilityWeightCap
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
    exact hetaCap.trans_le hcap_one
  obtain ⟨M, _hM, hquadratic, htail⟩ :=
    wholeLineCauchyGlobal_eventually_weightedEnergy_deriv_le_negative_natural
      (Blog := 1) (D := concreteLu p)
      (E := waveSecondDerivativeBound p c)
      (Kflux := waveFluxBound p)
      (FD := waveFluxDerivativeBound p)
      (B := waveShiftedReactionBound p)
      p hregime hchi u₀ hu₀ hroot hetaCap hs.hBlog heta heta_one
        hc hTW hbound hreg hs.hlog hs.hD hs.hFD hs.hB hs.hUd hs.hUdd
        hs.hUddcont hs.hflux hs.hfluxd hs.hflux_has hs.hfluxd_cont
        hs.hreact hs.hreact_cont hs.hgrad_int hinitial
  let C : ℝ := 2 * weightQuadratic c
    (weightCommonA p M) (weightCommonB p M) eta
  have hC : C < 0 := by
    dsimp only [C]
    linarith
  have hgrowth : ∀ᶠ t in atTop,
      deriv (weightedEnergy eta c
        (wholeLineCauchyGlobalU p u₀) U) t ≤
        C * weightedEnergy eta c
          (wholeLineCauchyGlobalU p u₀) U t := by
    filter_upwards [htail] with t ht
    simpa only [C] using ht.2
  have hdiff : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ
      (weightedEnergy eta c
        (wholeLineCauchyGlobalU p u₀) U) t := by
    intro t ht
    exact
      wholeLineCauchyGlobal_weightedEnergy_differentiableAt_positive_natural
        (Blog := 1) (D := concreteLu p)
        (E := waveSecondDerivativeBound p c)
        (Kflux := waveFluxBound p)
        (FD := waveFluxDerivativeBound p)
        (B := waveShiftedReactionBound p)
        p hchi u₀ hu₀ ht hs.hBlog heta heta_one hetaCap hc hTW hbound
          hreg hs.hlog hs.hD hs.hFD hs.hB hs.hUd hs.hUdd hs.hUddcont
          hs.hflux hs.hfluxd hs.hflux_has hs.hfluxd_cont hs.hreact
          hs.hreact_cont hs.hgrad_int hinitial
  have hcont : ContinuousOn
      (weightedEnergy eta c
        (wholeLineCauchyGlobalU p u₀) U) (Set.Ioi (0 : ℝ)) := by
    intro t ht
    exact (hdiff t ht).continuousAt.continuousWithinAt
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt
      (weightedEnergy eta c
        (wholeLineCauchyGlobalU p u₀) U)
      (deriv (weightedEnergy eta c
        (wholeLineCauchyGlobalU p u₀) U) t) t := by
    intro t ht
    exact (hdiff t ht).hasDerivAt
  have henergy_int : ∀ᶠ t in atTop, Integrable (fun z : ℝ =>
      Real.exp (2 * eta * z) *
        |wholeLineCauchyGlobalU p u₀ t (z + c * t) - U z| ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simpa only [coMovingPath] using
      (wholeLineCauchyGlobal_fullWeightedL2_integrable_wave_chi_nonpos_of_initialCloseness
        (D := concreteLu p)
        (E := waveSecondDerivativeBound p c)
        (Kflux := waveFluxBound p)
        (FD := waveFluxDerivativeBound p)
        (B := waveShiftedReactionBound p)
        p hchi.le u₀ ht heta heta_one hTW hbound hreg hs.hD hs.hFD
          hs.hB hs.hUd hs.hUdd hs.hUddcont hs.hflux hs.hfluxd
          hs.hflux_has hs.hfluxd_cont hs.hreact hs.hreact_cont
          hs.hgrad_int hinitial)
  exact CoMovingWeightedL2Convergence.of_weightedEnergy_eventual_decay
    hC hcont hderiv hgrowth henergy_int

section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
