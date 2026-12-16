import Chemotaxis.Paper1.WavePaperTermConvergence
import Chemotaxis.Paper1.WaveTrapProps
import Chemotaxis.Paper1.WaveRotheStationary
import Mathlib.Topology.Order.MonotoneConvergence

open Chemotaxis.Paper1

namespace Chemotaxis.Paper1

noncomputable section

open Filter Topology MeasureTheory Real Set

































/-- Explicit Green source-tail data for a stationary profile.  This is the
non-flat analytic datum needed by the convolution-tail argument. -/
def FrozenStationaryGreenSourceTail (c lam : ℝ) (U : ℝ → ℝ) : Prop :=
  ∃ R : ℝ → ℝ, ∃ B L : ℝ,
    Continuous R ∧ (∀ y, |R y| ≤ B) ∧ Tendsto R atBot (𝓝 L) ∧
      U = fun x => greenConv c lam R x




/-- A bounded antitone real profile has finite limits at both spatial tails. -/
theorem antitone_tendsto_atBot_atTop_of_bdd
    {U : ℝ → ℝ}
    (hanti : Antitone U)
    (hbddAbove : BddAbove (Set.range U))
    (hbddBelow : BddBelow (Set.range U)) :
    (∃ L, Tendsto U atBot (𝓝 L)) ∧
      (∃ L, Tendsto U atTop (𝓝 L)) := by
  exact ⟨⟨⨆ x, U x, tendsto_atBot_ciSup hanti hbddAbove⟩,
    ⟨⨅ x, U x, tendsto_atTop_ciInf hanti hbddBelow⟩⟩


/-- Barbalat-type one-sided tail lemma used for monotone trap profiles: an
antitone `C²` profile with a finite left limit and bounded second derivative has
first derivative tending to zero at `-∞`. -/
theorem antitone_deriv_tendsto_atBot_zero_of_tail_of_second_bound
    {U : ℝ → ℝ} {L C : ℝ}
    (hanti : Antitone U)
    (hlim : Tendsto U atBot (𝓝 L))
    (hU_diff : Differentiable ℝ U)
    (hU'_diff : Differentiable ℝ (deriv U))
    (hC_nonneg : 0 ≤ C)
    (hU''_bound : ∀ x, |deriv (deriv U) x| ≤ C) :
    Tendsto (fun x => deriv U x) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (2 * (C + 1)) with hδ_def
  have hC1_pos : 0 < C + 1 := by linarith
  have hden_pos : 0 < 2 * (C + 1) := by positivity
  have hδ_pos : 0 < δ := by
    rw [hδ_def]
    exact div_pos hε hden_pos
  have hCδ_le : C * δ ≤ ε / 2 := by
    rw [hδ_def]
    have hden_ne : 2 * (C + 1) ≠ 0 := ne_of_gt hden_pos
    field_simp [hden_ne]
    nlinarith [hC_nonneg, hε.le]
  set drop : ℝ := (ε / 2) * δ with hdrop_def
  have hdrop_pos : 0 < drop := by
    rw [hdrop_def]
    positivity
  set η : ℝ := drop / 4 with hη_def
  have hη_pos : 0 < η := by
    rw [hη_def]
    positivity
  have htail_event :
      ∀ᶠ x in atBot, dist (U x) L < η :=
    Metric.tendsto_nhds.mp hlim η hη_pos
  rcases Filter.eventually_atBot.mp htail_event with ⟨A, hA⟩
  rw [Filter.eventually_atBot]
  refine ⟨A - δ, ?_⟩
  intro x hx
  rw [Real.dist_eq, sub_zero]
  have hnonpos : deriv U x ≤ 0 := hanti.deriv_nonpos
  have hgt : -ε < deriv U x := by
    by_contra hnot
    have hxder : deriv U x ≤ -ε := le_of_not_gt hnot
    have hderiv_lip : ∀ y,
        |deriv U y - deriv U x| ≤ C * |y - x| := by
      intro y
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (s := Set.univ) (f := deriv U) (C := C)
        (fun z _hz => hU'_diff z)
        (fun z _hz => by
          simpa [Real.norm_eq_abs] using hU''_bound z)
        convex_univ (by simp : y ∈ (Set.univ : Set ℝ))
        (by simp : x ∈ (Set.univ : Set ℝ))
      have hmv' : |deriv U x - deriv U y| ≤ C * |x - y| := by
        simpa [Real.norm_eq_abs, dist_eq_norm] using hmv
      simpa [abs_sub_comm] using hmv'
    have hderiv_le : ∀ y, x ≤ y → y ≤ x + δ → deriv U y ≤ -(ε / 2) := by
      intro y hxy hyδ
      have hyabs : |y - x| ≤ δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
        linarith
      have hlip := hderiv_lip y
      have hdiff_le : deriv U y - deriv U x ≤ ε / 2 := by
        have hCabs : C * |y - x| ≤ C * δ :=
          mul_le_mul_of_nonneg_left hyabs hC_nonneg
        have hle_abs : deriv U y - deriv U x ≤ |deriv U y - deriv U x| :=
          le_abs_self _
        linarith
      linarith
    have hdrop_le : U (x + δ) - U x ≤ -drop := by
      have hseg := (convex_Icc x (x + δ)).image_sub_le_mul_sub_of_deriv_le
        hU_diff.continuous.continuousOn hU_diff.differentiableOn
        (C := -(ε / 2))
        (fun y hy => by
          have hyIoo : y ∈ Ioo x (x + δ) := by
            simpa [interior_Icc] using hy
          exact hderiv_le y hyIoo.1.le hyIoo.2.le)
        x (by simp [hδ_pos.le])
        (x + δ) (by simp [hδ_pos.le])
        (by linarith : x ≤ x + δ)
      have hsub : x + δ - x = δ := by ring_nf
      rw [hsub] at hseg
      rw [hdrop_def]
      linarith
    have habs_ge : drop ≤ |U (x + δ) - U x| := by
      have hnonpos_drop : U (x + δ) - U x ≤ 0 := by linarith [hdrop_le, hdrop_pos]
      rw [abs_of_nonpos hnonpos_drop]
      linarith
    have hxA : x ≤ A := by linarith [hx, hδ_pos.le]
    have hxδA : x + δ ≤ A := by linarith [hx]
    have hx_tail : dist (U x) L < η := hA x hxA
    have hxδ_tail : dist (U (x + δ)) L < η := hA (x + δ) hxδA
    have hx_abs : |U x - L| < η := by
      simpa [Real.dist_eq] using hx_tail
    have hxδ_abs : |U (x + δ) - L| < η := by
      simpa [Real.dist_eq] using hxδ_tail
    have habs_lt : |U (x + δ) - U x| < drop := by
      calc
        |U (x + δ) - U x|
            = |(U (x + δ) - L) + (L - U x)| := by ring_nf
        _ ≤ |U (x + δ) - L| + |L - U x| := abs_add_le _ _
        _ = |U (x + δ) - L| + |U x - L| := by rw [abs_sub_comm L (U x)]
        _ < η + η := add_lt_add hxδ_abs hx_abs
        _ < drop := by
          rw [hη_def]
          linarith [hdrop_pos]
    exact (not_lt_of_ge habs_ge habs_lt).elim
  rw [abs_lt]
  exact ⟨hgt, lt_of_le_of_lt hnonpos hε⟩

theorem frozenElliptic_tendsto_atBot_of_profile_tendsto
    (p : CMParams) {U : ℝ → ℝ} {L : ℝ}
    (hU : IsCUnifBdd U) (hU_nonneg : ∀ x, 0 ≤ U x)
    (hU_lim : Tendsto U atBot (𝓝 L)) :
    Tendsto (frozenElliptic p U) atBot (𝓝 (L ^ p.γ)) := by
  let f : ℝ → ℝ := fun y => (U y) ^ p.γ
  have hγ_nonneg : 0 ≤ p.γ := by linarith [p.hγ]
  have hf_lim : Tendsto (fun x => (U x) ^ p.γ) atBot (𝓝 (L ^ p.γ)) :=
    hU_lim.rpow_const (Or.inr hγ_nonneg)
  have hf_lim' : Tendsto f atBot (𝓝 (L ^ p.γ)) := by
    simpa [f] using hf_lim
  have hf_cunif : IsCUnifBdd f := by
    simpa [f] using rpow_cunif_bdd_of_nonneg p hU hU_nonneg
  rcases hU.2 with ⟨M, hM⟩
  have hγ_pos : 0 < p.γ := by linarith [p.hγ]
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (U 0)) (hM 0)
  let B : ℝ := M ^ p.γ
  have hf_bound : ∀ y, f y ≤ B := by
    intro y
    dsimp [f, B]
    exact Real.rpow_le_rpow (hU_nonneg y)
      (le_trans (le_abs_self (U y)) (hM y)) hγ_pos.le
  let F : ℝ → ℝ → ℝ := fun x z =>
    (1 / 2 : ℝ) * (Real.exp (-|z|) * f (x + z))
  let G : ℝ → ℝ := fun z =>
    (1 / 2 : ℝ) * (Real.exp (-|z|) * (L ^ p.γ))
  let bound : ℝ → ℝ := fun z =>
    (1 / 2 : ℝ) * (Real.exp (-|z|) * B)
  have hbound_int : Integrable bound := by
    have hk0 :
        Integrable (fun z : ℝ => Real.exp (-1 * |0 - z|)) :=
      _root_.Chemotaxis.Paper1.kernel_exp_neg_mul_abs_integrable (by norm_num : (0 : ℝ) < 1) 0
    have hk : Integrable (fun z : ℝ => Real.exp (-|z|)) := by
      convert hk0 using 1
      ext z
      rw [zero_sub, abs_neg]
      ring_nf
    simpa [bound, mul_assoc, mul_left_comm, mul_comm] using
      hk.const_mul ((1 / 2 : ℝ) * B)
  have hF_meas :
      ∀ᶠ x in atBot, AEStronglyMeasurable (F x) volume := by
    refine Eventually.of_forall ?_
    intro x
    have hcont_kernel : Continuous fun z : ℝ => Real.exp (-|z|) :=
      Real.continuous_exp.comp continuous_abs.neg
    have hcont_shift : Continuous fun z : ℝ => f (x + z) :=
      hf_cunif.1.comp (continuous_const.add continuous_id)
    exact (continuous_const.mul (hcont_kernel.mul hcont_shift)).aestronglyMeasurable
  have h_bound :
      ∀ᶠ x in atBot, ∀ᵐ z ∂volume, ‖F x z‖ ≤ bound z := by
    refine Eventually.of_forall ?_
    intro x
    refine Eventually.of_forall ?_
    intro z
    have hf_nonneg : 0 ≤ f (x + z) := by
      dsimp [f]
      exact Real.rpow_nonneg (hU_nonneg (x + z)) p.γ
    have hprod_nonneg : 0 ≤ Real.exp (-|z|) * f (x + z) :=
      mul_nonneg (Real.exp_nonneg _) hf_nonneg
    have hprod_le :
        Real.exp (-|z|) * f (x + z) ≤ Real.exp (-|z|) * B :=
      mul_le_mul_of_nonneg_left (hf_bound (x + z)) (Real.exp_nonneg _)
    dsimp [F, bound]
    rw [abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hprod_nonneg)]
    exact mul_le_mul_of_nonneg_left hprod_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h_lim :
      ∀ᵐ z ∂volume, Tendsto (fun x => F x z) atBot (𝓝 (G z)) := by
    refine Eventually.of_forall ?_
    intro z
    have hshift : Tendsto (fun x : ℝ => x + z) atBot atBot :=
      tendsto_atBot_add_const_right atBot z tendsto_id
    have hf_shift : Tendsto (fun x : ℝ => f (x + z)) atBot (𝓝 (L ^ p.γ)) :=
      hf_lim'.comp hshift
    have hconst :
        Tendsto (fun _x : ℝ => (1 / 2 : ℝ) * Real.exp (-|z|)) atBot
          (𝓝 ((1 / 2 : ℝ) * Real.exp (-|z|))) :=
      tendsto_const_nhds
    simpa [F, G, mul_assoc] using hconst.mul hf_shift
  have hInt_tendsto :
      Tendsto (fun x => ∫ z, F x z) atBot (𝓝 (∫ z, G z)) := by
    exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (l := atBot) (F := F) (f := G)
      bound hF_meas h_bound hbound_int h_lim
  have hrepr : ∀ x, frozenElliptic p U x = ∫ z, F x z := by
    intro x
    have hchange :
        (∫ y : ℝ, Real.exp (-1 * |x - y|) * f y) =
          ∫ z : ℝ, Real.exp (-|z|) * f (x + z) := by
      let g : ℝ → ℝ := fun y => Real.exp (-1 * |x - y|) * f y
      have htrans := integral_add_right_eq_self (μ := (volume : Measure ℝ)) g x
      calc
        (∫ y : ℝ, Real.exp (-1 * |x - y|) * f y) = ∫ y : ℝ, g y := rfl
        _ = ∫ z : ℝ, g (z + x) := htrans.symm
        _ = ∫ z : ℝ, Real.exp (-|z|) * f (x + z) := by
          apply integral_congr_ae
          refine Eventually.of_forall ?_
          intro z
          dsimp [g]
          rw [show x - (z + x) = -z by ring_nf, abs_neg]
          ring_nf
    unfold frozenElliptic Psi
    simp only [Real.sqrt_one, mul_one]
    rw [hchange]
    dsimp [F]
    change (1 / 2 : ℝ) * (∫ z : ℝ, Real.exp (-|z|) * f (x + z)) =
      ∫ z : ℝ, (1 / 2 : ℝ) * (Real.exp (-|z|) * f (x + z))
    rw [MeasureTheory.integral_const_mul]
  have hG_integral : (∫ z, G z) = L ^ p.γ := by
    have hL_nonneg : 0 ≤ L := by
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hU_lim
        (Eventually.of_forall hU_nonneg)
    have hpsi := Psi_const (c := L ^ p.γ) (Real.rpow_nonneg hL_nonneg p.γ) 0
    unfold Psi at hpsi
    simp only [Real.sqrt_one, mul_one] at hpsi
    have hkernel :
        (∫ y : ℝ, Real.exp (-1 * |0 - y|) * (L ^ p.γ)) =
          ∫ z : ℝ, Real.exp (-|z|) * (L ^ p.γ) := by
      apply integral_congr_ae
      refine Eventually.of_forall ?_
      intro z
      simp only [neg_one_mul, zero_sub, abs_neg]
    dsimp [G]
    rw [MeasureTheory.integral_const_mul]
    rw [← hkernel]
    simpa using hpsi
  rw [← hG_integral]
  exact hInt_tendsto.congr' (Eventually.of_forall fun x => (hrepr x).symm)


theorem frozenChemFlux_deriv_tendsto_atBot_zero_of_profile_tails
    {p : CMParams} {κ M : ℝ} {U : ℝ → ℝ} {L : ℝ}
    (hM : 0 < M)
    (hU : InMonotoneWaveTrapSet κ M U)
    (hU_diff : Differentiable ℝ U)
    (hUlim : Tendsto U atBot (𝓝 L))
    (hVlim : Tendsto (frozenElliptic p U) atBot (𝓝 (L ^ p.γ)))
    (hD1 : Tendsto (fun x => deriv U x) atBot (𝓝 0)) :
    Tendsto
      (fun x => deriv
        (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x)
      atBot (𝓝 0) := by
  have hbare : InMonotoneWaveTrapSet κ M U := hU
  have hUcb : IsCUnifBdd U := hbare.trap.cunif_bdd
  have hUnonneg : ∀ x, 0 ≤ U x := hbare.nonneg
  have hVdiff : ∀ x, DifferentiableAt ℝ (deriv (frozenElliptic p U)) x :=
    fun x => frozenElliptic_deriv_differentiableAt p hUcb hUnonneg x
  have hVderiv_bound : ∀ x, |deriv (frozenElliptic p U) x| ≤ M ^ p.γ := by
    intro x
    calc
      |deriv (frozenElliptic p U) x| ≤ frozenElliptic p U x :=
        frozenElliptic_deriv_abs_le p hUcb hUnonneg x
      _ ≤ M ^ p.γ :=
        frozenElliptic_le_rpow_of_inWaveTrapSet p hM hbare.trap x
  have hMγ_nonneg : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM.le p.γ
  have hD1V :
      Tendsto
        (fun x => deriv U x * deriv (frozenElliptic p U) x)
        atBot (𝓝 0) :=
    tendsto_zero_mul_of_bounded_right_atBot hMγ_nonneg hVderiv_bound hD1
  have hm1_nonneg : 0 ≤ p.m - 1 := by linarith [p.hm]
  have hpow_m1 :
      Tendsto (fun x => (U x) ^ (p.m - 1)) atBot
        (𝓝 (L ^ (p.m - 1))) :=
    hUlim.rpow_const (Or.inr hm1_nonneg)
  have hterm1 :
      Tendsto
        (fun x =>
          deriv U x * p.m * (U x) ^ (p.m - 1) *
            deriv (frozenElliptic p U) x)
        atBot (𝓝 0) := by
    have hbase :
        Tendsto
          (fun x =>
            (deriv U x * deriv (frozenElliptic p U) x) *
              (U x) ^ (p.m - 1))
          atBot (𝓝 0) := by
      simpa using hD1V.mul hpow_m1
    have hscaled := hbase.const_mul p.m
    convert hscaled using 1
    · ext x; ring_nf
    · ring_nf
  have hpow_m :
      Tendsto (fun x => (U x) ^ p.m) atBot (𝓝 (L ^ p.m)) :=
    hUlim.rpow_const (Or.inr (le_trans zero_le_one p.hm))
  have hpow_γ :
      Tendsto (fun x => (U x) ^ p.γ) atBot (𝓝 (L ^ p.γ)) :=
    hUlim.rpow_const (Or.inr (le_trans zero_le_one p.hγ))
  have hdiffV :
      Tendsto
        (fun x => frozenElliptic p U x - (U x) ^ p.γ)
        atBot (𝓝 0) := by
    simpa using hVlim.sub hpow_γ
  have hterm2 :
      Tendsto
        (fun x => (U x) ^ p.m *
          (frozenElliptic p U x - (U x) ^ p.γ))
        atBot (𝓝 0) := by
    simpa using hpow_m.mul hdiffV
  have hflux_eq :
      (fun x => deriv
        (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x)
      =
      fun x =>
        deriv U x * p.m * (U x) ^ (p.m - 1) *
            deriv (frozenElliptic p U) x +
          (U x) ^ p.m * (frozenElliptic p U x - (U x) ^ p.γ) := by
    funext x
    have hU_pow_deriv : HasDerivAt (fun y => (U y) ^ p.m)
        (deriv U x * p.m * (U x) ^ (p.m - 1)) x :=
      (hU_diff x).hasDerivAt.rpow_const (Or.inr p.hm)
    have hV'' := frozenElliptic_deriv_deriv_eq p hUcb hUnonneg x
    have hV_deriv : HasDerivAt (deriv (frozenElliptic p U))
        (frozenElliptic p U x - (U x) ^ p.γ) x := by
      exact (hVdiff x).hasDerivAt.congr_deriv hV''
    have hprod := hU_pow_deriv.mul hV_deriv
    have hfun_eq :
        (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) =
        (fun y => (U y) ^ p.m) * deriv (frozenElliptic p U) := by
      ext y
      simp [Pi.mul_apply]
    rw [hfun_eq, hprod.deriv]
  simpa [hflux_eq] using hterm1.add hterm2

theorem crossSource_tendsto_atBot_of_profile_tail_and_deriv_tail
    {p : CMParams} {lam κ M : ℝ} {U : ℝ → ℝ} {L : ℝ}
    (hM : 0 < M)
    (hU : InMonotoneWaveTrapSet κ M U)
    (hU_diff : Differentiable ℝ U)
    (hUlim : Tendsto U atBot (𝓝 L))
    (hD1 : Tendsto (fun x => deriv U x) atBot (𝓝 0)) :
    ∃ LR, Tendsto (crossSource p lam U U U) atBot (𝓝 LR) := by
  have hbare : InMonotoneWaveTrapSet κ M U := hU
  have hVlim :
      Tendsto (frozenElliptic p U) atBot (𝓝 (L ^ p.γ)) :=
    frozenElliptic_tendsto_atBot_of_profile_tendsto p
      hbare.trap.cunif_bdd hbare.nonneg hUlim
  have hflux :
      Tendsto
        (fun x => deriv
          (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x)
        atBot (𝓝 0) :=
    frozenChemFlux_deriv_tendsto_atBot_zero_of_profile_tails
      (p := p) (κ := κ) (M := M) (U := U) (L := L)
      hM hU hU_diff hUlim hVlim hD1
  have hα_nonneg : 0 ≤ p.α := le_trans zero_le_one p.hα
  have hpow :
      Tendsto (fun x => (U x) ^ p.α) atBot (𝓝 (L ^ p.α)) :=
    hUlim.rpow_const (Or.inr hα_nonneg)
  have hreact :
      Tendsto (fun x => reactionFun p.α (U x)) atBot
        (𝓝 (reactionFun p.α L)) := by
    unfold reactionFun
    exact hUlim.mul (tendsto_const_nhds.sub hpow)
  refine ⟨reactionFun p.α L + lam * L, ?_⟩
  have hmain :
      Tendsto
        (fun x =>
          reactionFun p.α (U x) + lam * U x
            - p.χ *
              deriv
                (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x)
        atBot (𝓝 (reactionFun p.α L + lam * L)) := by
    have hflux_scaled :
        Tendsto
          (fun x =>
            p.χ *
              deriv
                (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x)
          atBot (𝓝 0) := by
      simpa using hflux.const_mul p.χ
    simpa using (hreact.add (hUlim.const_mul lam)).sub hflux_scaled
  exact hmain

























theorem frozenStationaryFlatAtLeft_of_green_source_tail
    {p : CMParams} {c lam κ M : ℝ} {φ U : ℝ → ℝ}
    (hlam : 0 < lam) (hM : 0 < M)
    (hU : InLowerPinnedMonotoneTrap κ M φ U)
    (hU_diff : Differentiable ℝ U)
    (hsource : FrozenStationaryGreenSourceTail c lam U) :
    FrozenStationaryFlatAtLeft p U := by
  rcases hsource with ⟨R, B, LR, hRcont, hRbound, hRlim, hgreen⟩
  rcases greenConv_profile_deriv_tails_atBot_of_source_tendsto
      (c := c) (lam := lam) hlam hRcont hRbound hRlim hgreen with
    ⟨hD1, hD2⟩
  have hbare : InMonotoneWaveTrapSet κ M U := hU.bare
  have hUlim_green :
      Tendsto (greenConv c lam R) atBot (𝓝 (LR * lam⁻¹)) :=
    greenConv_tendsto_atBot_of_source_tendsto
      (c := c) (lam := lam) hlam hRcont hRbound hRlim
  have hUlim : Tendsto U atBot (𝓝 (LR * lam⁻¹)) := by
    simpa [hgreen] using hUlim_green
  have hVlim :
      Tendsto (frozenElliptic p U) atBot (𝓝 ((LR * lam⁻¹) ^ p.γ)) :=
    frozenElliptic_tendsto_atBot_of_profile_tendsto p
      hbare.trap.cunif_bdd hbare.nonneg hUlim
  exact
    ⟨hD2, hD1,
      frozenChemFlux_deriv_tendsto_atBot_zero_of_profile_tails
        (p := p) (κ := κ) (M := M) (U := U)
        (L := LR * lam⁻¹)
        hM hU.bare hU_diff hUlim hVlim hD1⟩














end

end Chemotaxis.Paper1
