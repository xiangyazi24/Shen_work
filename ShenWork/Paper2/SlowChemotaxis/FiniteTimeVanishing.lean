/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.SlowChemotaxis.MassLower
import ShenWork.Paper2.SlowChemotaxis.SignalFloor
import ShenWork.Paper2.SlowChemotaxis.SmallNearZero
import ShenWork.Paper2.SlowChemotaxis.VanishingBarrier
import ShenWork.Paper2.IntervalDomainMClassicalInitialOverlap
import ShenWork.Paper2.IntervalDomainMMaximalContinuationAlternative

/-!
# Finite-time vanishing for positive chemotaxis and `0 < m < 1`

For `χ₀ > 0` and `0 < m < 1` there is a uniformly positive initial datum on
`[0,1]` whose maximal classical solution has a finite maximal time, stays below
`3`, and has infimum tending to `0` along times that approach the maximal time.
-/

open ShenWork.IntervalDomain ShenWork.Paper2 ShenWork.Paper3 Filter Topology Set
open ShenWork.Paper2.IntervalDomainM
open ShenWork.Paper2.IntervalDomainMContinuation

noncomputable section

namespace ShenWork.SlowChemotaxis

/-- The initial datum `ε + (2x - 1)₊`. -/
def stepDatum (ε : ℝ) (x : intervalDomainPoint) : ℝ := ε + max 0 (2 * x.1 - 1)

/-- The datum is continuous. -/
theorem stepDatum_continuous (ε : ℝ) : Continuous (stepDatum ε) := by
  unfold stepDatum
  exact continuous_const.add (continuous_const.max
    ((continuous_const.mul continuous_subtype_val).sub continuous_const))

/-- The datum is at least `ε`. -/
theorem stepDatum_ge (ε : ℝ) (x : intervalDomainPoint) : ε ≤ stepDatum ε x :=
  le_add_of_nonneg_right (le_max_left _ _)

/-- The datum is at most `ε + 1`. -/
theorem stepDatum_le (ε : ℝ) (x : intervalDomainPoint) : stepDatum ε x ≤ ε + 1 := by
  have h : max 0 (2 * x.1 - 1) ≤ 1 := max_le zero_le_one (by linarith [x.2.2])
  unfold stepDatum
  linarith

/-- The datum is bounded. -/
theorem stepDatum_bddAbove {ε : ℝ} (hε : 0 < ε) :
    BddAbove (range fun x : intervalDomainPoint => |stepDatum ε x|) := by
  refine ⟨ε + 1, ?_⟩
  rintro _ ⟨x, rfl⟩
  beta_reduce
  rw [abs_of_nonneg (hε.le.trans (stepDatum_ge ε x))]
  exact stepDatum_le ε x

/-- The datum is continuous and has a positive lower bound on `[0,1]`. -/
theorem stepDatum_paperPositive {ε : ℝ} (hε : 0 < ε) :
    PaperPositiveInitialDatum intervalDomainM (stepDatum ε) :=
  ⟨⟨stepDatum_bddAbove hε, stepDatum_continuous ε⟩, ε, hε, stepDatum_ge ε⟩

/-- The datum is admissible and positive on `(0,1)`. -/
theorem stepDatum_positive {ε : ℝ} (hε : 0 < ε) :
    PositiveInitialDatum intervalDomainM (stepDatum ε) :=
  ⟨(stepDatum_paperPositive hε).1, fun x _ => hε.trans_le (stepDatum_ge ε x)⟩

/-- The mass of the part of the datum that does not depend on `ε`. -/
def stepMass : ℝ := ∫ x in (0 : ℝ)..1, max 0 (2 * x - 1)

/-- The part of the mass that does not depend on `ε` is positive. -/
theorem stepMass_pos : 0 < stepMass :=
  intervalIntegral.integral_pos one_pos (by fun_prop) (fun _ _ => le_max_left _ _)
    ⟨1, right_mem_Icc.mpr zero_le_one, by norm_num⟩

/-- The mass of the datum is at least `stepMass`. -/
theorem stepMass_le {ε : ℝ} (hε : 0 < ε) :
    stepMass ≤ intervalDomain.integral (stepDatum ε) := by
  have h : intervalDomain.integral (stepDatum ε) =
      ∫ x in (0 : ℝ)..1, (ε + max 0 (2 * x - 1)) := by
    change (∫ x in (0 : ℝ)..1, intervalDomainLift (stepDatum ε) x) = _
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [intervalDomainLift, dif_pos hx, stepDatum]
  rw [h]
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ => ?_
  linarith

/-- Small positive numbers satisfy finitely many linear smallness conditions. -/
theorem exists_small_time {K₁ K₂ K₃ e₁ e₂ e₃ e₄ : ℝ}
    (h₁ : 0 < e₁) (h₂ : 0 < e₂) (h₃ : 0 < e₃) (h₄ : 0 < e₄) :
    ∃ τ > 0, K₁ * τ < e₁ ∧ K₂ * τ < e₂ ∧ K₃ * τ < e₃ ∧ τ < e₄ := by
  have hlin : ∀ K e : ℝ, 0 < e → ∀ᶠ τ : ℝ in 𝓝[>] 0, K * τ < e := by
    intro K e he
    have hc : Tendsto (fun τ : ℝ => K * τ) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun τ : ℝ => K * τ) (𝓝 0) (𝓝 (K * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact hc.eventually (gt_mem_nhds he)
  have hone := hlin 1 e₄ h₄
  obtain ⟨τ, hτ1, hτ2, hτ3, hτ4, hτ0⟩ := ((hlin K₁ e₁ h₁).and ((hlin K₂ e₂ h₂).and
    ((hlin K₃ e₃ h₃).and (hone.and self_mem_nhdsWithin)))).exists
  exact ⟨τ, hτ0, hτ1, hτ2, hτ3, by rwa [one_mul] at hτ4⟩

/-- At a point of `[0,1]`, the extension by zero equals the function. -/
theorem lift_coe (f : intervalDomainPoint → ℝ) (z : intervalDomainPoint) :
    intervalDomainLift f z.1 = f z := by
  have hz : z.1 ∈ Icc (0 : ℝ) 1 := z.2
  unfold intervalDomainLift
  rw [dif_pos hz]
  rfl

/-- At small times the solution is below `2`, and below `3ε/2` on `[0,1/2]`. -/
theorem exists_start {p : CM2Params} {T ε : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ} (hε : 0 < ε) (hε1 : 2 * ε < 1)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM (stepDatum ε) u) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ →
      (∀ x ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) x < 2) ∧
      ∀ x ∈ Icc (0 : ℝ) (1 / 2), intervalDomainLift (u t) x < 3 / 2 * ε := by
  obtain ⟨δ, hδ, hclose⟩ := intervalDomainM_initialTrace_pointwise_abs_lt_of_classical
    hsol htrace (stepDatum_bddAbove hε) (half_pos hε)
  refine ⟨δ, hδ, fun t ht0 htδ => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · have h := (abs_lt.mp (hclose t ht0 htδ ⟨x, hx⟩)).2
    have h' := stepDatum_le ε ⟨x, hx⟩
    rw [intervalDomainLift, dif_pos hx]
    linarith
  · have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
    have h := (abs_lt.mp (hclose t ht0 htδ ⟨x, hxI⟩)).2
    have h' : stepDatum ε ⟨x, hxI⟩ = ε := by
      unfold stepDatum
      rw [max_eq_left (by linarith [hx.2]), add_zero]
    rw [intervalDomainLift, dif_pos hxI]
    linarith

/-- At small times the barrier is above `3ε/2` if `2ε = A τ^k`. -/
theorem exists_barrier_start {A k τ ε : ℝ} (hA : 0 ≤ A) (hk : 0 ≤ k) (hε : 0 < ε)
    (h2ε : 2 * ε = A * τ ^ k) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ → t < τ →
      ∀ x : ℝ, 3 / 2 * ε < A * (x ^ 2 + τ - t) ^ k := by
  have hcont : Continuous fun t : ℝ => A * (τ - t) ^ k :=
    continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
      fun _ => Or.inr hk)
  have hlim : Tendsto (fun t : ℝ => A * (τ - t) ^ k) (𝓝 0) (𝓝 (A * τ ^ k)) := by
    simpa using hcont.tendsto 0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hlim.eventually (lt_mem_nhds (by linarith : 3 / 2 * ε < A * τ ^ k)))
  refine ⟨δ, hδ, fun t ht0 htδ htτ x => ?_⟩
  have h1 : 3 / 2 * ε < A * (τ - t) ^ k := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact htδ)
  refine h1.trans_le (mul_le_mul_of_nonneg_left ?_ hA)
  exact Real.rpow_le_rpow (by linarith) (by linarith [sq_nonneg x]) hk

/-- The signal is bounded below when the mass is at least `g` and `u ≤ 3`. -/
theorem signal_floor_le {p : CM2Params} {T t g : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) (ht : t ∈ Ioo 0 T)
    (h3 : ∀ x ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) x ≤ 3) (hg : 0 ≤ g)
    (hmass : g ≤ intervalDomain.integral (u t)) :
    ∀ y ∈ Icc (0 : ℝ) 1,
      intervalMinimalSignalLower p g 3 ≤ intervalDomainLift (v t) y := by
  intro y hy
  refine (intervalMinimalSignalLower_mono p hg hmass (by norm_num)).trans ?_
  refine signal_lower_of_mass_upper p hsol ht (by norm_num) rfl (fun z => ?_) y hy
  rw [← lift_coe (u t) z]
  exact h3 z.1 z.2

/-- Near `0` the chemotaxis term is at least a positive multiple of `u^m`. -/
theorem flux_lower_near_zero {p : CM2Params} {T t x d v₀ κ η : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) (ht : t ∈ Ioo 0 T)
    (h3 : ∀ y ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) y ≤ 3)
    (hfloor : ∀ y ∈ Icc (0 : ℝ) 1, v₀ ≤ intervalDomainLift (v t) y)
    (hκ : 0 < κ) (hκv : p.μ * v₀ = 4 * κ) (hη : p.ν * η ^ p.γ = 2 * κ)
    (hd1 : d ≤ 1) (hdκ : p.β * (signalSlope p * d) ^ 2 ≤ κ)
    (hsmall : ∀ y ∈ Icc 0 d, intervalDomainLift (u t) y ≤ η)
    (hx : x ∈ Icc 0 d) (hslope : 0 ≤ deriv (intervalDomainLift (u t)) x) :
    intervalDomainLift (u t) x ^ p.m *
        ((1 + signalSlope p / p.μ) ^ (-p.β) * κ) ≤
      IntervalDomainMMinPersistence.classicalChemDivMPhysicalRep p u v t x := by
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hd1⟩
  have hsource : ∀ y ∈ Icc 0 d, 2 * κ ≤ p.μ * intervalDomainLift (v t) y -
      p.ν * intervalDomainLift (u t) y ^ p.γ := by
    intro y hy
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hd1⟩
    have h1 := mul_le_mul_of_nonneg_left (hfloor y hyI) p.hμ.le
    have h2 : p.ν * intervalDomainLift (u t) y ^ p.γ ≤ p.ν * η ^ p.γ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (lift_u_pos_Icc hsol ht.1 ht.2 y hyI).le (hsmall y hy) p.hγ.le) p.hν.le
    linarith
  have hVx := deriv_signal_nonneg_near_zero hsol ht.1 ht.2 hd1
    (fun y hy => by linarith [hsource y hy]) x hx
  have hVxle : deriv (intervalDomainLift (v t)) x ≤ signalSlope p * d :=
    ((le_abs_self _).trans (abs_deriv_signal_le hsol ht.1 ht.2 h3 x hxI)).trans
      (mul_le_mul_of_nonneg_left hx.2 (signalSlope_nonneg p))
  rw [physicalRep_eq_fluxDivergence]
  refine le_fluxDivergence p.hm p.hβ hκ.le
    (lift_u_pos_Icc hsol ht.1 ht.2 x hxI) (lift_v_nonneg_Icc hsol ht.1 ht.2 x hxI)
    (signal_le hsol ht.1 ht.2 h3 x hxI) hslope hVx (hsource x hx) ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hVx hVxle 2) p.hβ).trans hdκ

/-- A solution that exists past time `τ` cannot stay below a barrier that
vanishes at `(τ, 0)`. -/
theorem false_of_lt_barrier_at_zero {p : CM2Params} {T τ A k : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hτ0 : 0 < τ) (hτT : τ < T) (hk : 0 < k)
    (hbar : ∀ t ∈ Ioo 0 τ,
      intervalDomainLift (u t) 0 < A * ((0 : ℝ) ^ 2 + τ - t) ^ k) : False := by
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hulim : Tendsto (fun t => intervalDomainLift (u t) 0) (𝓝[<] τ)
      (𝓝 (intervalDomainLift (u τ) 0)) :=
    (lift_time_differentiableAt hsol ⟨hτ0, hτT⟩ h0I).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hYlim : Tendsto (fun t : ℝ => A * ((0 : ℝ) ^ 2 + τ - t) ^ k)
      (𝓝[<] τ) (𝓝 0) := by
    have h : Continuous fun t : ℝ => A * ((0 : ℝ) ^ 2 + τ - t) ^ k :=
      continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
        fun _ => Or.inr hk.le)
    have h' := (h.tendsto τ).mono_left (nhdsWithin_le_nhds (s := Iio τ))
    have hzero : A * ((0 : ℝ) ^ 2 + τ - τ) ^ k = 0 := by
      rw [zero_pow two_ne_zero, zero_add, sub_self, Real.zero_rpow hk.ne', mul_zero]
    rwa [hzero] at h'
  have hle : intervalDomainLift (u τ) 0 ≤ 0 := by
    refine le_of_tendsto_of_tendsto hulim hYlim ?_
    filter_upwards [Ioo_mem_nhdsLT hτ0] with t ht
    exact (hbar t ht).le
  exact absurd (lift_u_pos_Icc hsol hτ0 hτT 0 h0I) (not_lt.mpr hle)

/-- The amplitude of the barrier can be chosen small compared with `c`. -/
theorem exists_amplitude {m χ c q k : ℝ} (hχ : 0 < χ) (hc : 0 < c) (hq : 0 < q)
    (hk : k * (1 - m) = 1) : ∃ A > 0, A * q < χ * (A ^ m * c) := by
  have hbase : 0 < χ * c / (2 * q) := div_pos (mul_pos hχ hc) (by linarith)
  obtain ⟨A, hA, hA1m⟩ : ∃ A > 0, A ^ (1 - m) = χ * c / (2 * q) :=
    ⟨(χ * c / (2 * q)) ^ k, Real.rpow_pos_of_pos hbase _, by
      rw [← Real.rpow_mul hbase.le, hk, Real.rpow_one]⟩
  refine ⟨A, hA, ?_⟩
  have hsplit : A ^ m * A ^ (1 - m) = A := by
    rw [← Real.rpow_add hA, add_sub_cancel, Real.rpow_one]
  have hAm : 0 < A ^ m := Real.rpow_pos_of_pos hA _
  calc A * q = A ^ m * (A ^ (1 - m) * q) := by rw [← mul_assoc, hsplit]
    _ = A ^ m * (χ * c / 2) := by
        rw [hA1m]
        field_simp
    _ < A ^ m * (χ * c) :=
        mul_lt_mul_of_pos_left (half_lt_self (mul_pos hχ hc)) hAm
    _ = χ * (A ^ m * c) := by ring

/-- With constants that satisfy the smallness conditions, the maximal time is
at most `τ`. -/
theorem lifespan_le {p : CM2Params} {T τ d κ η A k ε : ℝ} {j : ℕ}
    {u v : ℝ → intervalDomainPoint → ℝ} (hχ : 0 < p.χ₀) (hm : p.m < 1)
    (hj : 3 ≤ j) (hjm : 1 ≤ j * p.m)
    (hκ : 0 < κ) (hκv : p.μ * intervalMinimalSignalLower p (stepMass / 2) 3 = 4 * κ)
    (hη : p.ν * η ^ p.γ = 2 * κ)
    (hd0 : 0 < d) (hd4 : d < 1 / 4) (hdκ : p.β * (signalSlope p * d) ^ 2 ≤ κ)
    (hA : 0 < A) (hk : 1 ≤ k) (hkm : k * p.m = k - 1)
    (hAc : A * (k * (4 * k - 1) + p.a) <
      p.χ₀ * (A ^ p.m * ((1 + signalSlope p / p.μ) ^ (-p.β) * κ)))
    (hτ0 : 0 < τ) (hτ1 : (lowerOrderBound p 0 + 1) * τ ≤ 1)
    (hτ2 : p.b * 3 ^ (1 + p.α) * τ ≤ stepMass / 4) (hτ4 : τ < 1 / 2)
    (hε : 0 < ε) (hε1 : 2 * ε < 1) (h2ε : 2 * ε = A * τ ^ k)
    (hsumη : 2 * ε + nearZeroRate p j * τ < η)
    (hsumd : 2 * ε + nearZeroRate p j * τ < A * (d ^ 2) ^ k)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM (stepDatum ε) u) : T ≤ τ := by
  by_contra hcon
  have hτT : τ < T := not_le.mp hcon
  have hd1 : d ≤ 1 := by linarith
  obtain ⟨δ₀, hδ₀, hstart⟩ := exists_start hε hε1 hsol htrace
  have h3 : ∀ t ∈ Ioo 0 τ, ∀ x ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) x ≤ 3 :=
    fun t ht x hx => (lt_three hχ.le hsol hτT.le
      ⟨δ₀, hδ₀, fun s h0 hδ _ => (hstart s h0 hδ).1⟩ hτ1 t ht x hx).le
  have hmass := half_mass_le (stepDatum_positive hε) hsol htrace hτT.le h3
    stepMass_pos (stepMass_le hε) hτ2
  have hsmall : ∀ t ∈ Ioo 0 τ, ∀ x ∈ Icc 0 d,
      intervalDomainLift (u t) x < 2 * ε + nearZeroRate p j * τ := by
    intro t ht x hx
    have h := lt_near_zero hχ.le hm hj hjm hε hsol hτT.le h3
      ⟨δ₀, hδ₀, fun s h0 hδ _ y hy => by linarith [(hstart s h0 hδ).2 y hy]⟩
      t ht x ⟨hx.1, hx.2.trans hd4.le⟩
    have := mul_lt_mul_of_pos_left ht.2 (nearZeroRate_pos hχ.le j)
    linarith
  obtain ⟨δ₁, hδ₁, hbarrier⟩ :=
    exists_barrier_start hA.le (zero_le_one.trans hk) hε h2ε
  have hdτ : d ^ 2 + τ ≤ 1 := by
    have : d ^ 2 ≤ d * 1 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hd1 hd0.le
    linarith
  have hbar := lt_vanishing_barrier hχ.le hsol hτT.le hd0 hd1 hdτ hA hk hkm hAc
    (fun t ht x hx hslope =>
      have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hτT⟩
      flux_lower_near_zero hsol htT (h3 t ht)
        (signal_floor_le hsol htT (h3 t ht) (half_pos stepMass_pos).le (hmass t ht))
        hκ hκv hη hd1 hdκ (fun y hy => ((hsmall t ht y hy).trans hsumη).le) hx hslope)
    (fun t ht => (hsmall t ht d (right_mem_Icc.mpr hd0.le)).trans hsumd)
    ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun t h0 hδ hτ x hx =>
      ((hstart t h0 (hδ.trans_le (min_le_left _ _))).2 x
        ⟨hx.1, by linarith [hx.2]⟩).trans
        (hbarrier t h0 (hδ.trans_le (min_le_right _ _)) hτ x)⟩
  exact false_of_lt_barrier_at_zero hsol hτ0 hτT (one_pos.trans_le hk)
    (fun t ht => hbar t ht 0 (left_mem_Icc.mpr hd0.le))

/-- There are a uniformly positive datum and a time `τ` such that every
classical solution with this datum exists at most up to time `τ` and stays
below `3`. -/
theorem exists_datum_with_bounded_lifespan (p : CM2Params) (hχ : 0 < p.χ₀)
    (hm : p.m < 1) :
    ∃ u₀ : intervalDomainPoint → ℝ, PaperPositiveInitialDatum intervalDomainM u₀ ∧
      ∃ τ : ℝ, ∀ (T : ℝ) (u v : ℝ → intervalDomainPoint → ℝ),
        IsPaper2ClassicalSolution intervalDomainM p T u v →
        InitialTrace intervalDomainM u₀ u →
        T ≤ τ ∧ ∀ t ∈ Ioo 0 T, ∀ x, u t x < 3 := by
  -- constants that do not depend on the time or the datum
  obtain ⟨j, hj⟩ := exists_nat_ge (max 3 (1 / p.m))
  have hj3 : 3 ≤ j := by exact_mod_cast (le_max_left _ _).trans hj
  have hjm : 1 ≤ j * p.m := (div_le_iff₀ p.hm).mp ((le_max_right _ _).trans hj)
  obtain ⟨κ, hκ, hκv⟩ : ∃ κ > 0,
      p.μ * intervalMinimalSignalLower p (stepMass / 2) 3 = 4 * κ :=
    ⟨p.μ * intervalMinimalSignalLower p (stepMass / 2) 3 / 4,
      div_pos (mul_pos p.hμ (intervalMinimalSignalLower_pos p
        (half_pos stepMass_pos) (by norm_num))) (by norm_num), by ring⟩
  obtain ⟨η, hη0, hη⟩ : ∃ η > 0, p.ν * η ^ p.γ = 2 * κ := by
    have hpos : 0 < 2 * κ / p.ν := div_pos (by linarith) p.hν
    refine ⟨(2 * κ / p.ν) ^ (1 / p.γ), Real.rpow_pos_of_pos hpos _, ?_⟩
    rw [← Real.rpow_mul hpos.le, one_div_mul_cancel p.hγ.ne', Real.rpow_one,
      mul_div_cancel₀ _ p.hν.ne']
  obtain ⟨k, hk0, hkinv⟩ : ∃ k > 0, k * (1 - p.m) = 1 :=
    ⟨1 / (1 - p.m), one_div_pos.mpr (by linarith), one_div_mul_cancel (by linarith)⟩
  have hkm : k * p.m = k - 1 := by linarith
  have hk : 1 ≤ k := by linarith [mul_pos hk0 p.hm]
  -- the radius of the neighbourhood of `0`
  obtain ⟨d, hd0, hdB, -, -, hd4⟩ := exists_small_time
    (K₁ := p.β * signalSlope p ^ 2) (K₂ := 0) (K₃ := 0) hκ one_pos one_pos
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hdκ : p.β * (signalSlope p * d) ^ 2 ≤ κ := by
    have hβ : 0 ≤ p.β * signalSlope p ^ 2 := mul_nonneg p.hβ (sq_nonneg _)
    have hdd : d ^ 2 ≤ d := by
      rw [sq]
      exact mul_le_of_le_one_right hd0.le (by linarith)
    calc p.β * (signalSlope p * d) ^ 2 = p.β * signalSlope p ^ 2 * d ^ 2 := by ring
      _ ≤ p.β * signalSlope p ^ 2 * d := mul_le_mul_of_nonneg_left hdd hβ
      _ ≤ κ := hdB.le
  -- the amplitude of the barrier
  have hV₁ : 0 < 1 + signalSlope p / p.μ := by
    have := div_nonneg (signalSlope_nonneg p) p.hμ.le
    linarith
  obtain ⟨A, hA, hAc⟩ := exists_amplitude (m := p.m)
    (q := k * (4 * k - 1) + p.a) hχ
    (mul_pos (Real.rpow_pos_of_pos hV₁ (-p.β)) hκ)
    (by linarith [mul_pos hk0 (by linarith : 0 < 4 * k - 1), p.ha]) hkinv
  -- the time, and then the datum
  have hL := nearZeroRate_pos (p := p) hχ.le j
  have hlat : 0 < A * (d ^ 2) ^ k :=
    mul_pos hA (Real.rpow_pos_of_pos (pow_pos hd0 2) _)
  obtain ⟨τ, hτ0, hτ1, hτ2, hτ3, hτ4⟩ := exists_small_time
    (K₁ := lowerOrderBound p 0 + 1) (K₂ := p.b * 3 ^ (1 + p.α))
    (K₃ := A + nearZeroRate p j) one_pos (by linarith [stepMass_pos] : 0 < stepMass / 4)
    (lt_min (lt_min hη0 hlat) one_pos) (by norm_num : (0 : ℝ) < 1 / 2)
  have hτk : τ ^ k ≤ τ := by
    calc τ ^ k ≤ τ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hτ0 (by linarith) hk
      _ = τ := Real.rpow_one τ
  obtain ⟨ε, hε, h2ε⟩ : ∃ ε > 0, 2 * ε = A * τ ^ k :=
    ⟨A * τ ^ k / 2, half_pos (mul_pos hA (Real.rpow_pos_of_pos hτ0 _)), by ring⟩
  have hsum : 2 * ε + nearZeroRate p j * τ < min (min η (A * (d ^ 2) ^ k)) 1 := by
    have := mul_le_mul_of_nonneg_left hτk hA.le
    linarith
  obtain ⟨hsum', hsum1⟩ := lt_min_iff.mp hsum
  obtain ⟨hsumη, hsumd⟩ := lt_min_iff.mp hsum'
  have hε1 : 2 * ε < 1 := by linarith [mul_pos hL hτ0]
  refine ⟨stepDatum ε, stepDatum_paperPositive hε, τ, fun T u v hsol htrace => ?_⟩
  have hT : T ≤ τ := lifespan_le hχ hm hj3 hjm hκ hκv hη hd0 hd4 hdκ hA hk hkm hAc
    hτ0 hτ1.le hτ2.le hτ4 hε hε1 h2ε hsumη hsumd hsol htrace
  refine ⟨hT, fun t ht x => ?_⟩
  obtain ⟨δ, hδ, hstart⟩ := exists_start hε hε1 hsol htrace
  have hK : 0 ≤ lowerOrderBound p 0 + 1 := by
    linarith [lowerOrderBound_nonneg (p := p) hχ.le le_rfl]
  rw [← lift_coe (u t) x]
  exact lt_three hχ.le hsol le_rfl ⟨δ, hδ, fun s h0 hs _ => (hstart s h0 hs).1⟩
    ((mul_le_mul_of_nonneg_left hT hK).trans hτ1.le) t ht x.1 x.2

/-- **Finite-time vanishing.**  Let `χ₀ > 0` and `0 < m < 1`.  There is a
uniformly positive continuous datum on `[0,1]` that has a maximal classical
solution, and every maximal classical solution with this datum has a finite
maximal time `Tmax`, satisfies `u < 3` on `(0, Tmax)`, and takes arbitrarily
small values at times arbitrarily close to `Tmax`. -/
theorem exists_datum_finite_time_vanishing (p : CM2Params) (hχ : 0 < p.χ₀)
    (hm : p.m < 1) :
    ∃ u₀ : intervalDomainPoint → ℝ, PaperPositiveInitialDatum intervalDomainM u₀ ∧
      Nonempty (Paper2MaximalContinuation intervalDomainM p u₀) ∧
      ∀ branch : Paper2MaximalContinuation intervalDomainM p u₀,
        ∃ (Tmax : ℝ) (u v : ℝ → intervalDomainPoint → ℝ) (hT : 0 < Tmax)
          (hsol : IsPaper2ClassicalSolution intervalDomainM p Tmax u v)
          (htrace : InitialTrace intervalDomainM u₀ u)
          (halt : FiniteHorizonAlternative intervalDomainM Tmax u)
          (hmge : 1 ≤ p.m → MGeOneFiniteHorizonAlternative intervalDomainM Tmax u),
          branch = .finite Tmax u v hT hsol htrace halt hmge ∧
          (∀ t ∈ Ioo 0 Tmax, ∀ x, u t x < 3) ∧
          ∀ δ > 0, ∀ S ∈ Ioo 0 Tmax, ∃ t ∈ Ioo S Tmax, ∃ x, u t x < δ := by
  obtain ⟨u₀, hu₀, τ, hlife⟩ := exists_datum_with_bounded_lifespan p hχ hm
  refine ⟨u₀, hu₀, paper2MaximalContinuation_intervalDomainM_nonempty p u₀ hu₀, ?_⟩
  intro branch
  cases branch with
  | finite Tmax u v hT hsol htrace halt hmge =>
    have hbound := (hlife Tmax u v hsol htrace).2
    refine ⟨Tmax, u, v, hT, hsol, htrace, halt, hmge, rfl, hbound, ?_⟩
    have hfloor : ∀ δ > 0, ∃ t x,
        0 < t ∧ t < Tmax ∧ x ∈ intervalDomainM.inside ∧ u t x < δ := by
      rcases halt with hup | hfl
      · obtain ⟨t, x, ht0, htT, _, hx⟩ := hup 3
        exact absurd hx (not_lt.mpr (hbound t ⟨ht0, htT⟩ x).le)
      · exact hfl
    intro δ hδ S hS
    obtain ⟨t, x, hSt, htT, _, hx⟩ :=
      floorEndpointTail_of_floorAlternativeM hsol htrace hu₀ hfloor δ hδ S hS.1 hS.2
    exact ⟨t, ⟨hSt, htT⟩, x, hx⟩
  | global u v hsol htrace =>
    have hpos : 0 < max τ 0 + 1 := by
      have := le_max_right τ 0
      linarith
    have h := (hlife (max τ 0 + 1) u v (hsol _ hpos) htrace).1
    have := le_max_left τ 0
    linarith

/-- If `0 < u < 3` and `u` takes arbitrarily small values at times arbitrarily
close to `T`, then `liminf_{t → T} inf_x u(t,x) = 0`. -/
theorem liminf_infValue_eq_zero {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hupper : ∀ t ∈ Ioo 0 T, ∀ x, u t x < 3)
    (hsmall : ∀ δ > 0, ∀ S ∈ Ioo 0 T, ∃ t ∈ Ioo S T, ∃ x, u t x < δ) :
    liminf (fun t => intervalDomainM.infValue (u t)) (𝓝[<] T) = 0 := by
  have hT := hsol.T_pos
  have hbdd : ∀ t ∈ Ioo 0 T, BddBelow (range (u t)) := fun t ht =>
    ⟨0, by rintro _ ⟨x, rfl⟩; exact (hsol.u_pos' ht.1 ht.2).le⟩
  have hnonneg : ∀ᶠ t in 𝓝[<] T, 0 ≤ intervalDomainM.infValue (u t) := by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact Real.sInf_nonneg (by rintro _ ⟨x, rfl⟩; exact (hsol.u_pos' ht.1 ht.2).le)
  have hle3 : ∀ᶠ t in 𝓝[<] T, intervalDomainM.infValue (u t) ≤ 3 := by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    have x₀ : intervalDomainPoint := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    exact (csInf_le (hbdd t ht) ⟨x₀, rfl⟩).trans (hupper t ht x₀).le
  have hB : IsBoundedUnder (· ≥ ·) (𝓝[<] T)
      (fun t => intervalDomainM.infValue (u t)) := ⟨0, by simpa using hnonneg⟩
  have hC : IsCoboundedUnder (· ≥ ·) (𝓝[<] T)
      (fun t => intervalDomainM.infValue (u t)) :=
    IsBoundedUnder.isCoboundedUnder_ge ⟨3, by simpa using hle3⟩
  refine le_antisymm ?_ (le_liminf_of_le hC hnonneg)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  rw [zero_add]
  refine liminf_le_of_frequently_le ?_ hB
  rw [Filter.Frequently, (nhdsLT_basis T).eventually_iff]
  rintro ⟨S, hS, hcon⟩
  have hS' : max S (T / 2) ∈ Ioo 0 T :=
    ⟨(half_pos hT).trans_le (le_max_right _ _), max_lt hS (half_lt_self hT)⟩
  obtain ⟨t, ht, x, hx⟩ := hsmall δ hδ _ hS'
  refine hcon ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩ ?_
  exact (csInf_le (hbdd t ⟨hS'.1.trans ht.1, ht.2⟩) ⟨x, rfl⟩).trans hx.le

/-- The form used in Part I: the solution is bounded, its maximal time is
finite, and `liminf_{t → Tmax} inf_x u(t,x) = 0`. -/
theorem exists_datum_liminf_infValue_eq_zero (p : CM2Params) (hχ : 0 < p.χ₀)
    (hm : p.m < 1) :
    ∃ u₀ : intervalDomainPoint → ℝ, PaperPositiveInitialDatum intervalDomainM u₀ ∧
      Nonempty (Paper2MaximalContinuation intervalDomainM p u₀) ∧
      ∀ branch : Paper2MaximalContinuation intervalDomainM p u₀,
        ∃ (Tmax : ℝ) (u v : ℝ → intervalDomainPoint → ℝ) (hT : 0 < Tmax)
          (hsol : IsPaper2ClassicalSolution intervalDomainM p Tmax u v)
          (htrace : InitialTrace intervalDomainM u₀ u)
          (halt : FiniteHorizonAlternative intervalDomainM Tmax u)
          (hmge : 1 ≤ p.m → MGeOneFiniteHorizonAlternative intervalDomainM Tmax u),
          branch = .finite Tmax u v hT hsol htrace halt hmge ∧
          (∀ t ∈ Ioo 0 Tmax, ∀ x, u t x < 3) ∧
          liminf (fun t => intervalDomainM.infValue (u t)) (𝓝[<] Tmax) = 0 := by
  obtain ⟨u₀, hu₀, hne, h⟩ := exists_datum_finite_time_vanishing p hχ hm
  refine ⟨u₀, hu₀, hne, fun branch => ?_⟩
  obtain ⟨Tmax, u, v, hT, hsol, htrace, halt, hmge, hb, hupper, hsmall⟩ := h branch
  exact ⟨Tmax, u, v, hT, hsol, htrace, halt, hmge, hb, hupper,
    liminf_infValue_eq_zero hsol hupper hsmall⟩

end ShenWork.SlowChemotaxis

#print axioms ShenWork.SlowChemotaxis.exists_datum_with_bounded_lifespan
#print axioms ShenWork.SlowChemotaxis.exists_datum_finite_time_vanishing
#print axioms ShenWork.SlowChemotaxis.exists_datum_liminf_infValue_eq_zero
