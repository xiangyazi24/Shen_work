import Chemotaxis.Paper3.IntervalDomainMMinimalEntropyGlobal
import Chemotaxis.Paper3.IntervalDomainMinimalSharpPoincare
import Chemotaxis.Paper3.IntervalDomainMMinimalFormulaEigenvalue

/-!
# General-`m` minimal-model entropy dissipation with the sharp Poincaré constant

The first minimal branch of Part III, Theorem 2.5 on the faithful `u^m`-flux
interval domain (`1 ≤ m < 2`), with the first nonzero Neumann eigenvalue
`λ* = π²` in the mass-Poincaré step.  The chain is the one of
`IntervalDomainMMinimalEntropy.lean` and `IntervalDomainMMinimalEntropyGlobal.lean`;
only the Poincaré inequality changes, and with it the entropy coefficient
`minimal1MEntropyCoefficientAt p (π²) …` and the entropy threshold
`chiMinimal1EntropyThresholdMAt p (π²) …`, which carries `2 √(μ π²)` in place of
`2 √μ`.
-/

open Filter MeasureTheory Set Topology
open scoped Topology Interval

namespace Chemotaxis.Paper3

open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.PDE.SectorialOperator

noncomputable section

/-- On a positive mass-constrained slice lying below `uBar`, the general-`m`
weighted-gradient dissipation at weight `2 − 2m` controls `π² uBar^(−2m)` times
the squared `L²` distance to the conserved mean (sharp mass-Poincaré). -/
theorem intervalDomainM_minimal_weightedGradient_ge_l2_sharp
    {p : CM2Params} {T t uStar uBar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (huBar : 0 < uBar)
    (hmass : intervalDomain.integral (u t) = uStar)
    (hupper : ∀ x : intervalDomainPoint, u t x ≤ uBar) :
    Real.pi ^ 2 * uBar ^ (-(2 * p.m) : ℝ) *
        (∫ y in (0 : ℝ)..1,
          (intervalDomainLift (u t) y - uStar) ^ 2) ≤
      intervalDomainLpWeightedGradientDissipation (2 - 2 * p.m) u t := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let Ux : ℝ → ℝ := deriv U
  let g : ℝ → ℝ := fun y => U y ^ ((2 - 2 * p.m) - 2) * Ux y ^ 2
  have ht : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hU2 : ContDiffOn ℝ 2 U (Icc (0 : ℝ) 1) := by
    simpa [U] using (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hUcont : ContinuousOn U (Icc (0 : ℝ) 1) := hU2.continuousOn
  have hUxcont : ContinuousOn Ux (Icc (0 : ℝ) 1) := by
    dsimp [Ux]
    exact (deriv_lift_contDiffOn_one_Icc hU2
      (derivWithin_left_zero hsol ht0 htT u (Or.inl rfl))
      (derivWithin_right_zero hsol ht0 htT u (Or.inl rfl))).continuousOn
  have hUpos : ∀ y ∈ Icc (0 : ℝ) 1, 0 < U y := by
    intro y hy
    simpa [U] using solution_lift_pos_Icc hsol ht y hy
  have hUupper : ∀ y ∈ Icc (0 : ℝ) 1, U y ≤ uBar := by
    intro y hy
    simpa [U, intervalDomainLift, hy] using
      hupper (⟨y, hy⟩ : intervalDomainPoint)
  have hUxSqInt : IntervalIntegrable (fun y => Ux y ^ 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    have hsimpa := hUxcont.pow 2; simp only [zero_le_one, uIcc_of_le] at hsimpa ⊢; exact hsimpa
  have hexp : ((2 - 2 * p.m) - 2 : ℝ) = -(2 * p.m) := by ring
  have hgcont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    dsimp [g]
    exact (hUcont.rpow_const
      (fun y hy => Or.inl (ne_of_gt (hUpos y hy)))).mul (hUxcont.pow 2)
  have hgint : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le zero_le_one] using hgcont
  have hcoeff : 0 ≤ uBar ^ (-(2 * p.m) : ℝ) :=
    Real.rpow_nonneg huBar.le _
  have hpoincare := intervalDomain_classicalSlice_poincare_sharp
    hsol ht0 htT hmass
  have hweight : ∀ y ∈ Icc (0 : ℝ) 1,
      uBar ^ (-(2 * p.m) : ℝ) * Ux y ^ 2 ≤ g y := by
    intro y hy
    have hpow : uBar ^ (-(2 * p.m) : ℝ) ≤ U y ^ (-(2 * p.m) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (hUpos y hy) (hUupper y hy)
        (by nlinarith [p.hm.le])
    have hg_eq : g y = U y ^ (-(2 * p.m) : ℝ) * Ux y ^ 2 := by
      dsimp [g]; rw [hexp]
    rw [hg_eq]
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  have hG := intervalDomainM_lpGradient_eq_integral
    (q := 2 - 2 * p.m) hsol ht0 htT
  calc
    Real.pi ^ 2 * uBar ^ (-(2 * p.m) : ℝ) *
          (∫ y in (0 : ℝ)..1, (U y - uStar) ^ 2) =
        uBar ^ (-(2 * p.m) : ℝ) *
          (Real.pi ^ 2 * ∫ y in (0 : ℝ)..1, (U y - uStar) ^ 2) := by ring
    _ ≤ uBar ^ (-(2 * p.m) : ℝ) *
          (∫ y in (0 : ℝ)..1, Ux y ^ 2) :=
      mul_le_mul_of_nonneg_left (by simpa [U, Ux] using hpoincare) hcoeff
    _ = ∫ y in (0 : ℝ)..1, uBar ^ (-(2 * p.m) : ℝ) * Ux y ^ 2 := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ ∫ y in (0 : ℝ)..1, g y := by
      exact intervalIntegral.integral_mono_on (by norm_num)
        (hUxSqInt.const_mul _) hgint hweight
    _ = intervalDomainLpWeightedGradientDissipation (2 - 2 * p.m) u t := by
      rw [hG]

/-- Below the general-`m` entropy threshold with Poincaré constant
`lambdaStar > 0`, the entropy coefficient with the same constant is strictly
positive. -/
theorem minimal1MEntropyCoefficientAt_pos_of_lt
    (p : CM2Params) {lambdaStar uStar uBar vLower : ℝ}
    (hm : 1 ≤ p.m) (hlambda : 0 < lambdaStar)
    (huStar : 0 < uStar) (huBar : 0 < uBar) (hvLower : 0 ≤ vLower)
    (hχpos : 0 < p.χ₀)
    (hχ : p.χ₀ < chiMinimal1EntropyThresholdMAt p lambdaStar uStar uBar vLower) :
    0 < minimal1MEntropyCoefficientAt p lambdaStar uStar uBar vLower := by
  set S : ℝ := minimalPowerSlope p uStar uBar with hSdef
  set B : ℝ := (1 + vLower) ^ p.β with hBdef
  set R : ℝ := Real.sqrt (p.μ * lambdaStar) with hRdef
  have hS : 0 < S := by
    simpa [hSdef] using minimalPowerSlope_pos p huStar huBar
  have hbase : 0 < 1 + vLower := by linarith
  have hB : 0 < B := by
    simpa [hBdef] using Real.rpow_pos_of_pos hbase p.β
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos p.hμ hlambda)
  have hRsq : R ^ 2 = p.μ * lambdaStar :=
    Real.sq_sqrt (mul_pos p.hμ hlambda).le
  have hνS : 0 < p.ν * S := mul_pos p.hν hS
  have huNegm : 0 < uBar ^ (-p.m : ℝ) := Real.rpow_pos_of_pos huBar _
  have hthr : p.χ₀ < 2 * R * B * uBar ^ (-p.m : ℝ) / (p.ν * S) := hχ
  have hmul : p.χ₀ * (p.ν * S) < 2 * R * B * uBar ^ (-p.m : ℝ) :=
    (lt_div_iff₀ hνS).mp hthr
  have hleft : 0 < p.χ₀ * (p.ν * S) := mul_pos hχpos hνS
  have huPowSq : (uBar ^ (-p.m : ℝ)) ^ 2 = uBar ^ (-(2 * p.m) : ℝ) := by
    rw [sq, ← Real.rpow_add huBar]
    congr 1
    ring
  have hsq : p.χ₀ ^ 2 * p.ν ^ 2 * S ^ 2 <
      4 * p.μ * B ^ 2 * (lambdaStar * uBar ^ (-(2 * p.m) : ℝ)) := by
    have hsquare :
        (p.χ₀ * (p.ν * S)) ^ 2 < (2 * R * B * uBar ^ (-p.m : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (2 * R * B * uBar ^ (-p.m : ℝ) - p.χ₀ * (p.ν * S))]
    have hLHSsq : (p.χ₀ * (p.ν * S)) ^ 2 = p.χ₀ ^ 2 * p.ν ^ 2 * S ^ 2 := by
      ring
    have hRHSsq :
        (2 * R * B * uBar ^ (-p.m : ℝ)) ^ 2 =
          4 * p.μ * B ^ 2 * (lambdaStar * uBar ^ (-(2 * p.m) : ℝ)) := by
      have hexpand :
          (2 * R * B * uBar ^ (-p.m : ℝ)) ^ 2 =
            4 * R ^ 2 * B ^ 2 * (uBar ^ (-p.m : ℝ)) ^ 2 := by
        ring
      rw [hexpand, hRsq, huPowSq]
      ring
    rw [hLHSsq, hRHSsq] at hsquare
    exact hsquare
  have hD : 0 < 4 * p.μ * B ^ 2 :=
    mul_pos (mul_pos (by norm_num) p.hμ) (sq_pos_of_pos hB)
  have hquot :
      p.χ₀ ^ 2 * p.ν ^ 2 * S ^ 2 / (4 * p.μ * B ^ 2) <
        lambdaStar * uBar ^ (-(2 * p.m) : ℝ) := by
    rw [div_lt_iff₀ hD,
      mul_comm (lambdaStar * uBar ^ (-(2 * p.m) : ℝ)) (4 * p.μ * B ^ 2)]
    exact hsq
  have hc2 : 0 < (2 * p.m - 1) * uStar ^ (2 * p.m - 1) / 2 := by
    have h2m : (0 : ℝ) < 2 * p.m - 1 := by linarith
    exact div_pos (mul_pos h2m (Real.rpow_pos_of_pos huStar _)) (by norm_num)
  unfold minimal1MEntropyCoefficientAt
  rw [← hSdef, ← hBdef]
  exact mul_pos hc2 (sub_pos.mpr hquot)

/-- Concrete general-`m` first-branch entropy slope with the sharp Poincaré
constant on every classical slice in the eventual box carrying the conserved
mass. -/
theorem intervalDomainM_entropySlope_le_minimal1MCoefficientAt_sharp
    {p : CM2Params} {T t uStar vStar uBar vLower : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : 1 ≤ p.m) (hb0 : p.b = 0)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (huBar : 0 < uBar) (huStarBar : uStar ≤ uBar)
    (hmass : intervalDomain.integral (u t) = uStar)
    (hupper : ∀ x : intervalDomainPoint, u t x ≤ uBar)
    (hvLower : 0 ≤ vLower)
    (hVfloor : ∀ x : intervalDomainPoint, vLower ≤ v t x) :
    intervalDomain.integral (fun x =>
        chemotaxisEntropyIntegrand p.m uStar (u t x) *
          intervalDomain.timeDeriv u t x) ≤
      -minimal1MEntropyCoefficientAt p (Real.pi ^ 2) uStar uBar vLower *
        (∫ y in (0 : ℝ)..1,
          (intervalDomainLift (u t) y - uStar) ^ 2) := by
  set c : ℝ := (2 * p.m - 1) * uStar ^ (2 * p.m - 1) with hcdef
  have hc : 0 ≤ c := by
    have h2m : (0 : ℝ) < 2 * p.m - 1 := by linarith
    exact mul_nonneg h2m.le (Real.rpow_pos_of_pos heq.u_pos _).le
  let L2 : ℝ := ∫ y in (0 : ℝ)..1,
    (intervalDomainLift (u t) y - uStar) ^ 2
  let G : ℝ := intervalDomainLpWeightedGradientDissipation (2 - 2 * p.m) u t
  let W : ℝ := ∫ y in (0 : ℝ)..1,
    (deriv (intervalDomainLift (v t)) y) ^ 2 *
      (1 + intervalDomainLift (v t) y) ^ (-2 * p.β)
  let P : ℝ := ∫ y in (0 : ℝ)..1,
    (intervalDomainLift (u t) y ^ p.γ - uStar ^ p.γ) ^ 2
  let S : ℝ := minimalPowerSlope p uStar uBar
  have hid := intervalDomainM_entropySlope_le_of_classical
    hm hsol ht0 htT heq
  have hyoung := intervalDomainM_entropyDiffusionChemotaxis_half_young
    (c := c) hc hsol ht0 htT
  have hgradient := intervalDomainM_minimal_weightedGradient_ge_l2_sharp
    hsol ht0 htT huBar hmass hupper
  have hell := intervalDomain_persistentWeightedElliptic_gradient_estimate
    hsol ht0 htT heq hvLower hVfloor
  have hpower := intervalDomainM_minimal_powerDifference_integral_le
    hsol ht0 htT heq.u_pos huStarBar hupper
  change Real.pi ^ 2 * uBar ^ (-(2 * p.m) : ℝ) * L2 ≤ G at hgradient
  change W ≤
    p.ν ^ 2 / (4 * p.μ * (1 + vLower) ^ (2 * p.β)) * P at hell
  change P ≤ S ^ 2 * L2 at hpower
  -- half-young in the chosen names
  have hyoung' :
      -c * G + p.χ₀ * c *
          Chemotaxis.Paper2.IntervalDomainM.lpSignedCrossIntegralM
            p (2 - 2 * p.m) u v t ≤
        -(c / 2) * G + p.χ₀ ^ 2 * c / 2 * W := hyoung
  have hcHalf : 0 ≤ c / 2 := by linarith
  have hneg : -(c / 2) * G ≤ -(c / 2) * (Real.pi ^ 2 * uBar ^ (-(2 * p.m) : ℝ) * L2) :=
    mul_le_mul_of_nonpos_left hgradient (by linarith [hcHalf])
  have hchemScale : 0 ≤ p.χ₀ ^ 2 * c / 2 :=
    div_nonneg (mul_nonneg (sq_nonneg _) hc) (by norm_num)
  have hellScaled := mul_le_mul_of_nonneg_left hell hchemScale
  have hellCoeff : 0 ≤
      p.χ₀ ^ 2 * c / 2 *
        (p.ν ^ 2 / (4 * p.μ * (1 + vLower) ^ (2 * p.β))) := by
    have hden : 0 < 4 * p.μ * (1 + vLower) ^ (2 * p.β) :=
      mul_pos (mul_pos (by norm_num) p.hμ)
        (Real.rpow_pos_of_pos (by linarith : 0 < 1 + vLower) _)
    exact mul_nonneg hchemScale (div_nonneg (sq_nonneg _) hden.le)
  have hpowerScaled := mul_le_mul_of_nonneg_left hpower hellCoeff
  have hbase : 0 ≤ 1 + vLower := by linarith
  have hB2 :
      (1 + vLower) ^ (2 * p.β) = ((1 + vLower) ^ p.β) ^ 2 := by
    rw [← Real.rpow_mul_natCast hbase p.β 2]
    congr 1
    ring
  have hWbound :
      p.χ₀ ^ 2 * c / 2 * W ≤
        p.χ₀ ^ 2 * c / 2 *
          (p.ν ^ 2 / (4 * p.μ * (1 + vLower) ^ (2 * p.β)) *
            (S ^ 2 * L2)) := by
    calc
      p.χ₀ ^ 2 * c / 2 * W ≤
          p.χ₀ ^ 2 * c / 2 *
            (p.ν ^ 2 / (4 * p.μ * (1 + vLower) ^ (2 * p.β)) * P) :=
        hellScaled
      _ = (p.χ₀ ^ 2 * c / 2 *
            (p.ν ^ 2 / (4 * p.μ * (1 + vLower) ^ (2 * p.β)))) * P := by ring
      _ ≤ (p.χ₀ ^ 2 * c / 2 *
            (p.ν ^ 2 / (4 * p.μ * (1 + vLower) ^ (2 * p.β)))) *
              (S ^ 2 * L2) := hpowerScaled
      _ = p.χ₀ ^ 2 * c / 2 *
            (p.ν ^ 2 / (4 * p.μ * (1 + vLower) ^ (2 * p.β)) *
              (S ^ 2 * L2)) := by ring
  calc
    intervalDomain.integral (fun x =>
        chemotaxisEntropyIntegrand p.m uStar (u t x) *
          intervalDomain.timeDeriv u t x) ≤
        -c * G + p.χ₀ * c *
            Chemotaxis.Paper2.IntervalDomainM.lpSignedCrossIntegralM
              p (2 - 2 * p.m) u v t -
          p.b * chemotaxisThetaDissipation intervalDomain uStar p.α (u t) := by
      rw [hcdef]
      exact hid
    _ = -c * G + p.χ₀ * c *
          Chemotaxis.Paper2.IntervalDomainM.lpSignedCrossIntegralM
            p (2 - 2 * p.m) u v t := by
      rw [hb0]; ring
    _ ≤ -(c / 2) * G + p.χ₀ ^ 2 * c / 2 * W := hyoung'
    _ ≤ -(c / 2) * (Real.pi ^ 2 * uBar ^ (-(2 * p.m) : ℝ) * L2) +
          p.χ₀ ^ 2 * c / 2 *
            (p.ν ^ 2 / (4 * p.μ * (1 + vLower) ^ (2 * p.β)) *
              (S ^ 2 * L2)) := add_le_add hneg hWbound
    _ = -minimal1MEntropyCoefficientAt p (Real.pi ^ 2) uStar uBar vLower * L2 := by
      rw [hB2]
      unfold minimal1MEntropyCoefficientAt
      rw [hcdef]
      dsimp [S]
      ring

/-- With the sharp general-`m` entropy threshold, every bounded physical-mass
faithful orbit in the eventual box has arbitrarily late slices with small
`θ(α)`-dissipation. -/
theorem intervalDomainM_minimal1_exists_late_thetaDissipation_lt_sharp
    (p : CM2Params) (hm : 1 ≤ p.m) (hb0 : p.b = 0)
    {uStar vStar uBar vLower : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (huBar : 0 < uBar) (hvLower : 0 ≤ vLower)
    (hχpos : 0 < p.χ₀)
    (hχ : p.χ₀ < chiMinimal1EntropyThresholdMAt p (Real.pi ^ 2) uStar uBar vLower)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomainM u uStar)
    (hupper : ∀ᶠ t : ℝ in atTop,
      intervalDomainM.supNorm (u t) ≤ uBar)
    (hfloor : ∀ᶠ t : ℝ in atTop,
      ∀ x : intervalDomainPoint, vLower ≤ v t x)
    {T q : ℝ} (hq : 0 < q) :
    ∃ t, T ≤ t ∧
      chemotaxisThetaDissipation intervalDomain uStar p.α (u t) < q := by
  let c := minimal1MEntropyCoefficientAt p (Real.pi ^ 2) uStar uBar vLower
  have hc : 0 < c := by
    simpa [c] using minimal1MEntropyCoefficientAt_pos_of_lt
      p hm (by positivity : (0 : ℝ) < Real.pi ^ 2) heq.u_pos huBar hvLower hχpos hχ
  set as : ℝ := alphaSlope p uStar uBar with hasdef
  have has0 : 0 ≤ as := by
    simpa [hasdef] using alphaSlope_nonneg p heq.u_pos huBar
  have has1 : 0 < as + 1 := by linarith
  set qL2 : ℝ := q / (as + 1) with hqL2def
  have hqL2 : 0 < qL2 := div_pos hq has1
  rcases eventually_atTop.1 hupper with ⟨Tu, hTu⟩
  rcases eventually_atTop.1 hfloor with ⟨Tv, hTv⟩
  let Tbase : ℝ := max (max Tu Tv) (max T 1)
  have hTbase : 0 < Tbase :=
    lt_of_lt_of_le zero_lt_one
      ((le_max_right T 1).trans (le_max_right (max Tu Tv) (max T 1)))
  have hTle : T ≤ Tbase :=
    (le_max_left T 1).trans (le_max_right (max Tu Tv) (max T 1))
  have hTuLe : Tu ≤ Tbase :=
    (le_max_left Tu Tv).trans (le_max_left (max Tu Tv) (max T 1))
  have hTvLe : Tv ≤ Tbase :=
    (le_max_right Tu Tv).trans (le_max_left (max Tu Tv) (max T 1))
  obtain ⟨t, htbase, htSmall⟩ :=
    exists_late_dissipation_lt_of_nonnegative_energy_on_Ici
      (E := fun s => chemotaxisEntropyFunctional intervalDomain p.m uStar u s)
      (D := fun s => ∫ y in (0 : ℝ)..1,
        (intervalDomainLift (u s) y - uStar) ^ 2)
      (slope := fun s => intervalDomain.integral (fun x =>
        chemotaxisEntropyIntegrand p.m uStar (u s x) *
          intervalDomain.timeDeriv u s x))
      hc hTbase hqL2
      (fun s hs =>
        intervalDomain_chemotaxisEntropyFunctional_nonneg_of_inside_pos
          (by linarith : (1 / 2 : ℝ) ≤ p.m) heq.u_pos
          (fun x hx => huv.pos (t := s) (x := x) hs hx))
      (intervalDomainM_strongMEntropy_hasDerivAt p heq huv)
      (fun s hs => by
        have hs0 : 0 < s := lt_of_lt_of_le hTbase hs
        have hH : 0 < s + 1 := by linarith
        have hsH : s < s + 1 := by linarith
        let hsol := huv.classical (s + 1) hH
        have hsup : intervalDomainM.supNorm (u s) ≤ uBar :=
          hTu s (hTuLe.trans hs)
        have hVfloor : ∀ x : intervalDomainPoint, vLower ≤ v s x :=
          hTv s (hTvLe.trans hs)
        have hmassS : intervalDomainM.integral (u s) = uStar := by
          have h := hmass s hs0
          simpa [intervalDomainM] using h
        have huStarBar : uStar ≤ uBar := by
          have hmassSup := intervalDomainM_classicalSolution_mass_le_supNorm
            hsol (⟨hs0, hsH⟩ : s ∈ Ioo (0 : ℝ) (s + 1))
          rw [hmassS] at hmassSup
          exact hmassSup.trans hsup
        have hpointUpper : ∀ x : intervalDomainPoint, u s x ≤ uBar := by
          intro x
          have hx := intervalDomainM_lift_le_supNorm_of_classical
            hsol (⟨hs0, hsH⟩ : s ∈ Ioo (0 : ℝ) (s + 1)) x.property
          have hx' : u s x ≤ intervalDomainM.supNorm (u s) := by
            have hsimpa := hx;
            simp only [intervalDomainLift, Subtype.coe_prop, ↓reduceDIte, ge_iff_le] at hsimpa ⊢;
            exact hsimpa
          exact hx'.trans hsup
        exact intervalDomainM_entropySlope_le_minimal1MCoefficientAt_sharp
          hm hb0 hsol hs0 hsH heq huBar huStarBar hmassS
            hpointUpper hvLower hVfloor)
  -- Convert the small L² slice into a small θ(α) slice through the bridge.
  refine ⟨t, hTle.trans htbase, ?_⟩
  have hs0 : 0 < t := lt_of_lt_of_le hTbase htbase
  have hH : 0 < t + 1 := by linarith
  have hsH : t < t + 1 := by linarith
  let hsol := huv.classical (t + 1) hH
  have hsup : intervalDomainM.supNorm (u t) ≤ uBar :=
    hTu t (hTuLe.trans htbase)
  have hmassT : intervalDomainM.integral (u t) = uStar := by
    have h := hmass t hs0
    simpa [intervalDomainM] using h
  have huStarBar : uStar ≤ uBar := by
    have hmassSup := intervalDomainM_classicalSolution_mass_le_supNorm
      hsol (⟨hs0, hsH⟩ : t ∈ Ioo (0 : ℝ) (t + 1))
    rw [hmassT] at hmassSup
    exact hmassSup.trans hsup
  have hpointUpper : ∀ x : intervalDomainPoint, u t x ≤ uBar := by
    intro x
    have hx := intervalDomainM_lift_le_supNorm_of_classical
      hsol (⟨hs0, hsH⟩ : t ∈ Ioo (0 : ℝ) (t + 1)) x.property
    have hx' : u t x ≤ intervalDomainM.supNorm (u t) := by
      have hsimpa := hx;
      simp only [intervalDomainLift, Subtype.coe_prop, ↓reduceDIte, ge_iff_le] at hsimpa ⊢;
      exact hsimpa
    exact hx'.trans hsup
  have hbridge := intervalDomainM_minimal1_theta_le_L2
    hsol hs0 hsH heq.u_pos huStarBar hpointUpper
  set L2 : ℝ := ∫ y in (0 : ℝ)..1,
    (intervalDomainLift (u t) y - uStar) ^ 2 with hL2def
  have hL2nonneg : 0 ≤ L2 := by
    rw [hL2def]
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro y _
    exact sq_nonneg _
  have hbridge' : chemotaxisThetaDissipation intervalDomain uStar p.α (u t) ≤
      as * L2 := by
    simpa [hasdef, hL2def] using hbridge
  have hstep : as * L2 ≤ (as + 1) * L2 :=
    mul_le_mul_of_nonneg_right (by linarith) hL2nonneg
  have hlt : (as + 1) * L2 < q := by
    have hL2lt : L2 < qL2 := htSmall
    calc (as + 1) * L2 < (as + 1) * qL2 :=
          mul_lt_mul_of_pos_left hL2lt has1
      _ = q := by rw [hqL2def]; field_simp
  exact lt_of_le_of_lt (hbridge'.trans hstep) hlt

/-- With the sharp general-`m` entropy threshold, the first-branch entropy
slices enter every weak supremum neighborhood at arbitrarily late positive
times. -/
theorem intervalDomainM_minimal1_exists_late_supClose_sharp
    (p : CM2Params) (hm : 1 ≤ p.m) (hb0 : p.b = 0)
    {uStar vStar uBar vLower : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (huBar : 0 < uBar) (hvLower : 0 ≤ vLower)
    (hχpos : 0 < p.χ₀)
    (hχ : p.χ₀ < chiMinimal1EntropyThresholdMAt p (Real.pi ^ 2) uStar uBar vLower)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomainM u uStar)
    (hupper : ∀ᶠ t : ℝ in atTop,
      intervalDomainM.supNorm (u t) ≤ uBar)
    (hfloor : ∀ᶠ t : ℝ in atTop,
      ∀ x : intervalDomainPoint, vLower ≤ v t x)
    {T eps : ℝ} (heps : 0 < eps) :
    ∃ t, T ≤ t ∧ SupCloseToConstant intervalDomainM (u t) uStar eps := by
  refine intervalDomainM_exists_late_supClose_of_thetaDissipation
    p heq.u_pos huv ?_ T heps
  intro T' q _hT' hq
  exact intervalDomainM_minimal1_exists_late_thetaDissipation_lt_sharp
    p hm hb0 heq huBar hvLower hχpos hχ huv hmass hupper hfloor (T := T') hq

end

end Chemotaxis.Paper3
