import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.Picard

/-!
# Positive mild solutions, their classical bootstrap, and uniqueness

This file contains N08--N11. It supplies the public mild-class interface
used by maximal continuation. Classicality is proved in two stages:
first spatial first-derivative Hölder bounds, then continuous quarter-Hölder
forcing and the integrable second-derivative heat estimate.
-/

open Set Filter Topology MeasureTheory Laplacian
open scoped ContDiff

namespace ShenWork.HigherDim.Existence

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

/-- N08: Banach's theorem gives a fixed point in the concrete complete ball. -/
theorem picard_fixed_point (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {τ δ M CH : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    (hCH : HeatGradientBound H CH) (C : CoefficientBounds H P δ M)
    (hsmall : selfMapSize CH C τ ≤ δ / 2)
    (hcontract : contractionSize CH C τ ≤ 1 / 2)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c) :
    ∃ w : PositiveBall c f δ,
      Function.IsFixedPt
        (picardMap hn hΩ H P hτ hτ1 hδ hδM hCH C hsmall hf hc) w := by
  letI : CompleteSpace (PositiveBall c f δ) := positive_ball_complete hΩ c f δ
  letI : Nonempty (PositiveBall c f δ) := positive_ball_nonempty H hc hτ hδ
  have h := picard_contracting hn hΩ H P hτ hτ1 hδ hδM hCH C hsmall hcontract hf hc
  exact ⟨ContractingWith.fixedPoint _ h, h.fixedPoint_isFixedPt⟩

/-- N08: a common positive lifespan exists for every profile in the same value band. -/
theorem exists_positive_mild (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      ∀ f : KFun Ω, InValueBand δ M f →
        ∃ U : ℝ → KFun Ω, IsMildSolution H P τ f U ∧
          ∀ t ∈ Ico 0 τ, InValueBand (δ / 2) (2 * M) (U t) := by
  obtain ⟨CH, hCH⟩ := exists_heat_gradient_constant hn hΩ H
  obtain ⟨C⟩ := exists_coefficient_bounds hn hΩ H P hδ hδM
  let τ : ℝ := chosenLocalTime CH C
  have htime : 0 < τ ∧ τ ≤ 1 ∧ selfMapSize CH C τ ≤ δ / 2 ∧
      contractionSize CH C τ ≤ 1 / 2 := chosenLocalTime_spec hCH.1 hδ hδM C
  obtain ⟨hτ, hτ1, hsmall, hcontract⟩ := htime
  refine ⟨τ, hτ, hτ1, ?_⟩
  intro f hf
  obtain ⟨c, hc⟩ := exists_heat_center hn hΩ H hτ hτ1 f
  obtain ⟨w, hw⟩ :=
    picard_fixed_point hn hΩ H P hτ hτ1 hδ hδM hCH C hsmall hcontract hf hc
  have hfix : picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w = w.val :=
    congrArg Subtype.val hw.eq
  obtain ⟨hcont, hreg⟩ := weighted_regular hΩ w.val
  obtain ⟨hband, hgrad⟩ :=
    positive_ball_bounds hΩ H hCH hδ hδM hτ hτ1 hf hc w
  have hs : Ico (0 : ℝ) τ ⊆ Icc 0 τ :=
    fun _ ht => ⟨ht.1, ht.2.le⟩
  have hs' : Ioo (0 : ℝ) τ ⊆ Ioc 0 τ :=
    fun _ ht => ⟨ht.1, ht.2.le⟩
  refine ⟨weightedEval w.val, ?_, fun t ht => hband t (hs ht)⟩
  refine
    { initial := w.property.1
      continuous := hcont.mono hs
      positive := ?_
      c1 := fun t ht => hreg.1 t (hs' ht)
      c1_continuous := ?_
      weighted := ?_
      mild := ?_ }
  · intro t ht x
    exact (half_pos hδ).trans_le (hband t (hs ht) x).1
  · intro t ht
    exact (hreg.2 t (hs' ht)).mono_left (nhdsWithin_mono t hs')
  · intro S hS hSτ
    exact ⟨CH * M + δ / 2,
      add_nonneg (mul_nonneg hCH.1 (hδ.le.trans hδM)) (half_pos hδ).le,
      fun t ht => hgrad t ⟨ht.1, ht.2.trans hSτ.le⟩⟩
  · intro t ht
    have he := picardLift_values hn hΩ H P hτ hτ1 hδ hδM hf hc w t (hs ht)
    rw [hfix] at he
    exact he

/-- The forcing is continuous on a positive prefix, including its right endpoint. -/
private theorem ms_forcing_prefix_continuous (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T b : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hbT : b < T) :
    ContinuousOn (fun t => nonlinearForcing H P (U t)) (Ioc 0 b) := by
  apply continuousOn_of_locally_continuousOn
  intro t ht
  have ht0 : 0 < t := ht.1
  have htb : t ≤ b := ht.2
  have hhalf : 0 < t / 2 := by linarith
  have hhalf' : t / 2 < t := by linarith
  refine ⟨Ioi (t / 2), isOpen_Ioi, hhalf', ?_⟩
  apply (mild_forcing_continuous hn hΩ H P hU hhalf (by linarith) hbT).mono
  intro s hs
  exact ⟨hs.2.le, hs.1.2⟩

/-- The signal can be written as the resolvent of the scaled positive-part source,
avoiding any separate scaling argument for concrete derivative norms. -/
private theorem ms_signal_as_resolvent (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) :
    signalValue H P f =
      resolventValue H P.μ (P.ν • positivePartPower P.γ P.γ_pos f) := by
  unfold signalValue
  rw [← resolventOperator_apply H P.μ_pos (positivePartPower P.γ P.γ_pos f),
    ← resolventOperator_apply H P.μ_pos (P.ν • positivePartPower P.γ P.γ_pos f)]
  exact (map_smul (resolventOperator H P.μ_pos) P.ν _).symm

/-- The pointwise value band bounds the norm of the positive-part source. -/
private theorem ms_source_norm (P : Parameters) {δ M : ℝ} (hδ : 0 < δ)
    (hδM : δ ≤ M) {f : KFun Ω} (hf : InValueBand δ M f) :
    ‖P.ν • positivePartPower P.γ P.γ_pos f‖ ≤ P.ν * M ^ P.γ := by
  have hM : 0 ≤ M := hδ.le.trans hδM
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos P.ν_pos]
  apply mul_le_mul_of_nonneg_left _ P.ν_pos.le
  apply (BoundedContinuousFunction.norm_le (Real.rpow_nonneg hM _)).2
  intro x
  change ‖(max (ambient Ω f (x : E n)) 0) ^ P.γ‖ ≤ M ^ P.γ
  rw [ambient_apply f x.property, max_eq_left (hδ.le.trans (hf x).1),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hδ.le.trans (hf x).1) _)]
  exact Real.rpow_le_rpow (hδ.le.trans (hf x).1) (hf x).2 P.γ_pos.le

/-- N09a: bounded forcing first gives uniform half-Hölder first derivative traces. -/
theorem mild_first_holder (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T a b : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U)
    (ha : 0 < a) (hab : a < b) (hbT : b < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b,
      C1HolderRegular Ω (1 / 2) (ambient Ω (U t)) ∧
      C1HolderRegular Ω (1 / 2) (ambient Ω (signalValue H P (U t))) ∧
      c1HolderNorm Ω (1 / 2) (ambient Ω (U t)) +
        c1HolderNorm Ω (1 / 2) (ambient Ω (signalValue H P (U t))) ≤ B := by
  let a₀ : ℝ := a / 2
  have ha₀ : 0 < a₀ := by dsimp [a₀]; linarith
  have ha₀a : a₀ < a := by dsimp [a₀]; linarith
  have hb : 0 < b := ha.trans hab
  let F : ℝ → KFun Ω := fun t => nonlinearForcing H P (U t)
  have hFc : ContinuousOn F (Ioc 0 b) :=
    ms_forcing_prefix_continuous hn hΩ H P hU hbT
  obtain ⟨A, D, hA, hD, hbound⟩ := mild_prefix_forcing_bound hn hΩ H P hU hb hbT
  have hFc' : ContinuousOn F (Icc a₀ b) :=
    hFc.mono (fun _ ht => ⟨ha₀.trans_le ht.1, ht.2⟩)
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc'
  obtain ⟨C, hC, hupgrade⟩ :=
    evolution_first_upgrade hn hΩ H ha₀a hab
      (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hu := hupgrade (U a₀) F |L| (abs_nonneg L) hFc'
    (fun s hs => (hL s hs).trans (le_abs_self L))
  have hrestart : ∀ t ∈ Icc a b, U t = evolutionFrom H a₀ (U a₀) F t := by
    intro t ht
    have htT : t ∈ Ico 0 T := ⟨ha.le.trans ht.1, ht.2.trans_lt hbT⟩
    have ha₀T : a₀ ∈ Ico 0 T :=
      ⟨ha₀.le, ha₀a.trans (hab.trans hbT)⟩
    have htEq : U t = evolutionFrom H 0 f F t := by
      simpa only [evolutionFrom, sub_zero, duhamelFrom, F] using hU.mild t htT
    have haEq : U a₀ = evolutionFrom H 0 f F a₀ := by
      simpa only [evolutionFrom, sub_zero, duhamelFrom, F] using hU.mild a₀ ha₀T
    rw [htEq, evolution_restart H hb hA hD hFc hbound ha₀.le
      (ha₀a.trans_le ht.1) ht.2 f, ← haEq] <;> rfl
  obtain ⟨δ, M, hδ, hδM, hband⟩ :=
    mild_prefix_band hΩ H P hU hb.le hbT
  obtain ⟨R, hR, hres⟩ :=
    resolvent_first_holder hn hΩ H P.μ_pos (θ := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
  refine ⟨C * (‖U a₀‖ + |L|) + R * (P.ν * M ^ P.γ), ?_, ?_⟩
  · exact add_nonneg (mul_nonneg hC.le (add_nonneg (norm_nonneg _) (abs_nonneg _)))
      (mul_nonneg hR (mul_nonneg P.ν_pos.le (Real.rpow_nonneg (hδ.le.trans hδM) _)))
  · intro t ht
    have hr := hu.1.1 t ht
    have he := hu.2 t ht
    have hreg : C1HolderRegular Ω (1 / 2) (ambient Ω (U t)) := by
      rw [hrestart t ht]
      exact ⟨hr, he.1⟩
    have hUbd : c1HolderNorm Ω (1 / 2) (ambient Ω (U t)) ≤
        C * (‖U a₀‖ + |L|) := by
      rw [hrestart t ht]
      exact he.2
    have hv := hres (P.ν • positivePartPower P.γ P.γ_pos (U t))
    have hVbd : c1HolderNorm Ω (1 / 2) (ambient Ω (signalValue H P (U t))) ≤
        R * (P.ν * M ^ P.γ) := by
      rw [ms_signal_as_resolvent H P (U t)]
      exact hv.2.2.trans (mul_le_mul_of_nonneg_left
        (ms_source_norm P hδ hδM (hband t ⟨ha.le.trans ht.1, ht.2⟩)) hR)
    refine ⟨hreg, ?_, add_le_add hUbd hVbd⟩
    rw [ms_signal_as_resolvent H P (U t)]
    exact hv.1

/-- N09b: exponent lowering gives continuity of the forcing in quarter-Hölder norm. -/
theorem mild_forcing_holder (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T a b : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U)
    (ha : 0 < a) (hab : a < b) (hbT : b < T) :
    HolderTimeContinuous Ω (1 / 4) (Icc a b)
      (fun t => nonlinearForcing H P (U t)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b,
        HolderRegular Ω (1 / 2) (ambient Ω (nonlinearForcing H P (U t))) ∧
        holderNorm Ω (1 / 2) (ambient Ω (nonlinearForcing H P (U t))) ≤ B := by
  sorry

/-- The precise positive-time classical properties obtained from the mild identity. -/
structure MildClassicalRegularity (H : NeumannHeat Ω φ) (P : Parameters)
    (T : ℝ) (U : ℝ → KFun Ω) : Prop where
  /-- Spatial second derivatives are continuous in the concrete second-order norm. -/
  spatial : C2TimeContinuous Ω (Ioo 0 T) U
  /-- The value-space derivative exists at every positive interior time. -/
  differentiable : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ U t
  /-- The value-space time derivative is continuous at positive times. -/
  derivative_continuous : ContinuousOn (deriv U) (Ioo 0 T)
  /-- The density has its required homogeneous Neumann trace. -/
  neumann : ∀ t ∈ Ioo 0 T, NeumannBC Ω φ (ambient Ω (U t))
  /-- The signal is continuous in the concrete second-order norm. -/
  signal_spatial :
    C2TimeContinuous Ω (Ioo 0 T) (fun t => signalValue H P (U t))
  /-- The signal solves the elliptic equation with the prescribed source. -/
  signal : ∀ t ∈ Ioo 0 T,
    IsSignal Ω φ P (ambient Ω (U t)) (ambient Ω (signalValue H P (U t)))
  /-- The expanded parabolic equation holds with the continuous derivative traces. -/
  equation : ∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω,
    ambient Ω (deriv U t) x =
      lapWithin Ω (ambient Ω (U t)) x + rawNonlinearForcing H P (U t) x

/-- The zero ambient representative commutes with differences. -/
private lemma ms_ambient_sub (f g : KFun Ω) :
    ambient Ω (f - g) = ambient Ω f - ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · simp [ambient, hx]
  · simp [ambient, hx]

/-- On nonnegative data the scaled source agrees with the ordinary power,
also outside the closure because the positive exponent annihilates zero. -/
private lemma ms_source_ambient (P : Parameters) (f : KFun Ω)
    (hf : ∀ x : ↥(closure Ω), 0 ≤ f x) :
    ambient Ω (P.ν • positivePartPower P.γ P.γ_pos f) =
      fun x => P.ν * ambient Ω f x ^ P.γ := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · rw [ambient_apply (P.ν • positivePartPower P.γ P.γ_pos f) hx]
    change P.ν * (max (ambient Ω f x) 0) ^ P.γ =
      P.ν * ambient Ω f x ^ P.γ
    have h0 : 0 ≤ ambient Ω f x := by
      rw [ambient_apply f hx]
      exact hf ⟨x, hx⟩
    rw [max_eq_left h0]
  · simp [ambient, hx, Real.zero_rpow P.γ_pos.ne']

/-- The finite first-order norm is nonnegative. -/
private lemma ms_c1_nonneg {g : Scalar n} (hg : C1Regular Ω g) :
    0 ≤ c1Norm Ω g := by
  have h : 0 ≤ supNorm Ω g := le_csSup hg.2.1 (by simp [normValues])
  exact h.trans (c1_controls_values hg)

/-- Quarter-Hölder regularity follows linearly from the finite first-order norm. -/
private theorem ms_c1_to_quarter (hΩ : IsSmoothBoundedDomain Ω φ) :
    ∃ I : ℝ, 0 ≤ I ∧ ∀ g : Scalar n, C1Regular Ω g →
      HolderRegular Ω (1 / 4) g ∧ holderNorm Ω (1 / 4) g ≤ I * c1Norm Ω g := by
  obtain ⟨I, hI, h⟩ := c1_to_holder_interpolation hΩ
    (θ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hI0 : 0 ≤ I := zero_le_one.trans hI
  refine ⟨I, hI0, ?_⟩
  intro g hg
  obtain ⟨hr, hb⟩ := h g hg
  have h0 : 0 ≤ supNorm Ω g := le_csSup hg.2.1 (by simp [normValues])
  have hD := ms_c1_nonneg hg
  have hp := Real.rpow_le_rpow h0 (c1_controls_values hg)
    (by norm_num : 0 ≤ (1 : ℝ) - 1 / 4)
  have he : c1Norm Ω g ^ (1 - (1 / 4 : ℝ)) * c1Norm Ω g ^ (1 / 4 : ℝ) =
      c1Norm Ω g := by
    rw [← Real.rpow_add_of_nonneg hD
      (by norm_num : 0 ≤ (1 : ℝ) - 1 / 4) (by norm_num : 0 ≤ (1 / 4 : ℝ))]
    have he' : (1 : ℝ) - 1 / 4 + 1 / 4 = 1 := by norm_num
    rw [he', Real.rpow_one]
  refine ⟨hr, hb.trans ?_⟩
  calc
    _ ≤ I * (c1Norm Ω g ^ (1 - (1 / 4 : ℝ)) * c1Norm Ω g ^ (1 / 4 : ℝ)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hD _)) hI0
    _ = _ := by rw [he]

/-- The classical elliptic lift is continuous in the second-jet norm on a
compact positive-time slab, and satisfies the prescribed signal equation. -/
private theorem ms_signal_slab (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T a b : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U)
    (ha : 0 < a) (hab : a < b) (hbT : b < T) :
    C2TimeContinuous Ω (Icc a b) (fun t => signalValue H P (U t)) ∧
      ∀ t ∈ Icc a b, IsSignal Ω φ P (ambient Ω (U t))
        (ambient Ω (signalValue H P (U t))) := by
  have hsub : Icc a b ⊆ Ioo 0 T :=
    fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans_lt hbT⟩
  obtain ⟨δ, M, hδ, hδM, hband⟩ :=
    mild_prefix_band hΩ H P hU (ha.le.trans hab.le) hbT
  have hband' (t : ℝ) (ht : t ∈ Icc a b) :
      ∀ x ∈ closure Ω, ambient Ω (U t) x ∈ Icc (δ / 2) (2 * M) := by
    intro x hx
    rw [ambient_apply (U t) hx]
    have h := hband t ⟨ha.le.trans ht.1, ht.2⟩ ⟨x, hx⟩
    exact ⟨by linarith only [h.1, hδ], by linarith only [h.2, hδ, hδM]⟩
  obtain ⟨B, hB, hfirst⟩ := mild_first_holder hn hΩ H P hU ha hab hbT
  have hUbd (t : ℝ) (ht : t ∈ Icc a b) : c1Norm Ω (ambient Ω (U t)) ≤ B := by
    have h := hfirst t ht
    have hu := c1Holder_controls_c1 h.1
    have hv := c1Holder_controls_c1 h.2.1
    have hv0 := (ms_c1_nonneg hv.1).trans hv.2
    exact hu.2.trans ((le_add_of_nonneg_right hv0).trans h.2.2)
  let G : ℝ → KFun Ω := fun t => P.ν • positivePartPower P.γ P.γ_pos (U t)
  let V : ℝ → KFun Ω := fun t => signalValue H P (U t)
  let p : ℝ → ℝ := fun r => P.ν * r ^ P.γ
  have hG (t : ℝ) (ht : t ∈ Icc a b) :
      ambient Ω (G t) = fun x => p (ambient Ω (U t) x) :=
    ms_source_ambient P (U t) (fun x =>
      (hU.positive t ⟨(hsub ht).1.le, (hsub ht).2⟩ x).le)
  have hp (r : ℝ) (hr : r ∈ Icc (δ / 2) (2 * M)) : ContDiffAt ℝ 2 p r := by
    have hr0 : 0 < r := (half_pos hδ).trans_le hr.1
    have hpow : ContDiffAt ℝ 2 (fun y : ℝ => y ^ P.γ) r :=
      Real.contDiffAt_rpow_const_of_ne hr0.ne'
    exact contDiffAt_const.mul hpow
  have hlr : δ / 2 < 2 * M := by linarith only [hδ, hδM]
  obtain ⟨L, hL, hcomp⟩ :=
    composition_c1_difference hΩ hlr hB hp
  have hcmp (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      C1Regular Ω (ambient Ω (G s)) ∧ C1Regular Ω (ambient Ω (G t)) ∧
      c1Norm Ω (ambient Ω (G s - G t)) ≤ L * c1Norm Ω (ambient Ω (U s - U t)) := by
    have h := hcomp (ambient Ω (U s)) (ambient Ω (U t))
      (hU.c1 s (hsub hs)) (hU.c1 t (hsub ht)) (hUbd s hs) (hUbd t ht)
      (hband' s hs) (hband' t ht)
    refine ⟨?_, ?_, ?_⟩
    · rw [hG s hs]
      exact h.1
    · rw [hG t ht]
      exact h.2.1
    · rw [ms_ambient_sub (G s) (G t), hG s hs, hG t ht, ms_ambient_sub (U s) (U t)]
      exact h.2.2
  obtain ⟨I, hI, hinterp⟩ := ms_c1_to_quarter hΩ
  obtain ⟨R, hR, hres⟩ := resolvent_classical hn hΩ H P.μ_pos
    (η := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hVeq (s : ℝ) : V s = resolventValue H P.μ (G s) :=
    ms_signal_as_resolvent H P (U s)
  have hGholder (s : ℝ) (hs : s ∈ Icc a b) :
      HolderRegular Ω (1 / 4) (ambient Ω (G s)) :=
    (hinterp _ (hcmp s s hs hs).1).1
  have hVreg (s : ℝ) (hs : s ∈ Icc a b) :
      C2Regular Ω (ambient Ω (V s)) := by
    rw [hVeq s]
    exact (hres (G s) (hGholder s hs)).1
  have hdiff (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      C2Regular Ω (ambient Ω (V s - V t)) ∧
      c2Norm Ω (ambient Ω (V s - V t)) ≤
        (R * I * L) * c1Norm Ω (ambient Ω (U s - U t)) := by
    have hh := hcmp s t hs ht
    have hGdiff : C1Regular Ω (ambient Ω (G s - G t)) := by
      apply c1Regular_of_contDiffOn hΩ
      rw [ms_ambient_sub]
      exact hh.1.1.sub hh.2.1.1
    have hi := hinterp _ hGdiff
    have h := hres (G s - G t) hi.1
    have he : V s - V t = resolventValue H P.μ (G s - G t) := by
      rw [hVeq s, hVeq t, ← resolventOperator_apply H P.μ_pos (G s),
        ← resolventOperator_apply H P.μ_pos (G t),
        ← resolventOperator_apply H P.μ_pos (G s - G t)]
      exact (map_sub (resolventOperator H P.μ_pos) (G s) (G t)).symm
    rw [he]
    refine ⟨h.1, ?_⟩
    calc
      _ ≤ R * holderNorm Ω (1 / 4) (ambient Ω (G s - G t)) := h.2.2.1
      _ ≤ R * (I * c1Norm Ω (ambient Ω (G s - G t))) :=
        mul_le_mul_of_nonneg_left hi.2 hR
      _ ≤ R * (I * (L * c1Norm Ω (ambient Ω (U s - U t)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh.2.2 hI) hR
      _ = _ := by ring
  change C2TimeContinuous Ω (Icc a b) V ∧
    ∀ t ∈ Icc a b, IsSignal Ω φ P (ambient Ω (U t)) (ambient Ω (V t))
  refine ⟨⟨hVreg, ?_⟩, ?_⟩
  · intro t ht
    have hlim := (hU.c1_continuous t (hsub ht)).mono_left (nhdsWithin_mono t hsub)
    have hlim' : Tendsto
        (fun s => (R * I * L) * c1Norm Ω (ambient Ω (U s - U t)))
        (𝓝[Icc a b] t) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hlim
    apply squeeze_zero' ?_ ?_ hlim'
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have h := c2_controls_c1 hΩ (hdiff s t hs ht).1
      exact (ms_c1_nonneg h.1).trans h.2
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hdiff s t hs ht).2
  · intro t ht
    have h := hres (G t) (hGholder t ht)
    rw [hVeq t]
    refine ⟨h.1.1, h.2.1, ?_⟩
    intro x hx
    have he := h.2.2.2 x (subset_closure hx)
    rw [hG t ht, lapWithin_eq_laplacian hΩ h.1 hx] at he
    change P.μ * ambient Ω (resolventValue H P.μ (G t)) x -
      Δ (ambient Ω (resolventValue H P.μ (G t))) x =
        P.ν * ambient Ω (U t) x ^ P.γ at he
    linarith only [he]

/-- On a neighborhood of any positive interior time the restarted Duhamel
evolution supplies all the density traces and the actual time derivative. -/
private theorem ms_density_local (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    C2Regular Ω (ambient Ω (U t)) ∧
      Tendsto (fun s => c2Norm Ω (ambient Ω (U s - U t))) (𝓝 t) (𝓝 0) ∧
      DifferentiableAt ℝ U t ∧ ContinuousAt (deriv U) t ∧
      NeumannBC Ω φ (ambient Ω (U t)) ∧
      ∀ x ∈ closure Ω, ambient Ω (deriv U t) x =
        lapWithin Ω (ambient Ω (U t)) x + rawNonlinearForcing H P (U t) x := by
  let a : ℝ := t / 3
  let a' : ℝ := 2 * t / 3
  let b : ℝ := (t + T) / 2
  have ha : 0 < a := by dsimp only [a]; linarith only [ht.1]
  have haa' : a < a' := by dsimp only [a, a']; linarith only [ht.1]
  have ha't : a' < t := by dsimp only [a']; linarith only [ht.1]
  have htb : t < b := by dsimp only [b]; linarith only [ht.2]
  have hbT : b < T := by dsimp only [b]; linarith only [ht.2]
  have hab : a < b := haa'.trans (ha't.trans htb)
  have hb : 0 < b := ha.trans hab
  let F : ℝ → KFun Ω := fun s => nonlinearForcing H P (U s)
  have hFc := ms_forcing_prefix_continuous hn hΩ H P hU hbT
  obtain ⟨A, B, hA, hB, hbound⟩ := mild_prefix_forcing_bound hn hΩ H P hU hb hbT
  have hFc' : ContinuousOn F (Icc a b) :=
    mild_forcing_continuous hn hΩ H P hU ha hab.le hbT
  have hFθ : HolderTimeContinuous Ω (1 / 4) (Icc a b) F :=
    (mild_forcing_holder hn hΩ H P hU ha hab hbT).1
  let V := evolutionFrom H a (U a) F
  let D := evolutionDerivative H a (U a) F
  have hup := evolution_classical_upgrade hn hΩ H haa' (ha't.trans htb)
    (θ := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (U a) F hFc' hFθ
  have heq := evolution_classical_equation hn hΩ H hab
    (θ := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (U a) F hFc' hFθ
  have hV (s : ℝ) (hs : s ∈ Ioo a b) : U s = V s := by
    have hsT : s ∈ Ico 0 T := ⟨ha.le.trans hs.1.le, hs.2.trans hbT⟩
    have haT : a ∈ Ico 0 T := ⟨ha.le, hab.trans hbT⟩
    have hsEq : U s = evolutionFrom H 0 f F s := by
      simpa only [evolutionFrom, sub_zero, duhamelFrom, F] using hU.mild s hsT
    have haEq : U a = evolutionFrom H 0 f F a := by
      simpa only [evolutionFrom, sub_zero, duhamelFrom, F] using hU.mild a haT
    change U s = H.op (s - a) (U a) + duhamelFrom H a F s
    rw [hsEq, evolution_restart H hb hA hB hFc hbound ha.le hs.1 hs.2.le, ← haEq]
  have hD (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt U (D s) s := by
    apply (heq s hs).1.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact hV r hr
  have htV : t ∈ Ioo a b := ⟨haa'.trans ha't, htb⟩
  have ht' : t ∈ Icc a' b := ⟨ha't.le, htb.le⟩
  have htV' := hV t htV
  have hreg : C2Regular Ω (ambient Ω (U t)) := by
    rw [htV']
    exact hup.2.1.1 t ht'
  have hlim : Tendsto (fun s => c2Norm Ω (ambient Ω (V s - V t)))
      (𝓝[Icc a' b] t) (𝓝 0) := hup.2.1.2 t ht'
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ha't htb)] at hlim
  have hlim' : Tendsto (fun s => c2Norm Ω (ambient Ω (U s - U t))) (𝓝 t) (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhds htV.1 htV.2] with s hs
    rw [hV s hs, htV']
  have hDc : ContinuousAt D t :=
    (hup.2.2.1 t ⟨htV.1, htb.le⟩).continuousAt (Ioc_mem_nhds htV.1 htb)
  have hUc : ContinuousAt (deriv U) t := by
    apply hDc.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds htV.1 htV.2] with s hs
    exact (hD s hs).deriv
  have hbc : NeumannBC Ω φ (ambient Ω (U t)) := by
    rw [htV']
    exact hup.2.2.2 t ht'
  refine ⟨hreg, hlim', (hD t htV).differentiableAt, hUc, hbc, ?_⟩
  intro x hx
  have hs : PositiveC1Slice (U t) :=
    ⟨hU.c1 t ht, hU.positive t ⟨ht.1.le, ht.2⟩⟩
  have h := (heq t htV).2 x hx
  change ambient Ω (D t) x = heatLaplacian Ω (ambient Ω (V t)) x +
    ambient Ω (F t) x at h
  rw [← htV', ambient_apply (F t) hx] at h
  change ambient Ω (D t) x = lapWithin Ω (ambient Ω (U t)) x +
    nonlinearForcing H P (U t) ⟨x, hx⟩ at h
  rw [nonlinearForcing_apply hn hΩ H P hs ⟨x, hx⟩] at h
  rw [(hD t htV).deriv]
  exact h

/-- N09c: the second Duhamel pass gives classicality, including the boundary traces. -/
theorem mild_classical (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) :
    MildClassicalRegularity H P T U := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) := ms_density_local hn hΩ H P hU ht
  have hv (t : ℝ) (ht : t ∈ Ioo 0 T) :
      C2Regular Ω (ambient Ω (signalValue H P (U t))) ∧
      Tendsto (fun s => c2Norm Ω (ambient Ω
        (signalValue H P (U s) - signalValue H P (U t)))) (𝓝 t) (𝓝 0) ∧
      IsSignal Ω φ P (ambient Ω (U t)) (ambient Ω (signalValue H P (U t))) := by
    let a : ℝ := t / 2
    let b : ℝ := (t + T) / 2
    have ha : 0 < a := by dsimp only [a]; linarith only [ht.1]
    have hat : a < t := by dsimp only [a]; linarith only [ht.1]
    have htb : t < b := by dsimp only [b]; linarith only [ht.2]
    have hbT : b < T := by dsimp only [b]; linarith only [ht.2]
    obtain ⟨hreg, hsig⟩ := ms_signal_slab hn hΩ H P hU ha (hat.trans htb) hbT
    have ht' : t ∈ Icc a b := ⟨hat.le, htb.le⟩
    refine ⟨hreg.1 t ht', ?_, hsig t ht'⟩
    have hlim := hreg.2 t ht'
    rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hat htb)] at hlim
    exact hlim
  exact
    { spatial := ⟨fun t ht => (hd t ht).1,
        fun t ht => (hd t ht).2.1.mono_left nhdsWithin_le_nhds⟩
      differentiable := fun t ht => (hd t ht).2.2.1
      derivative_continuous := fun t ht => (hd t ht).2.2.2.1.continuousWithinAt
      neumann := fun t ht => (hd t ht).2.2.2.2.1
      signal_spatial := ⟨fun t ht => (hv t ht).1,
        fun t ht => (hv t ht).2.1.mono_left nhdsWithin_le_nhds⟩
      signal := fun t ht => (hv t ht).2.2
      equation := fun t ht => (hd t ht).2.2.2.2.2 }

/-- Joint continuity of evaluation on the closure follows from continuity of
the bounded-continuous-function-valued path. -/
private theorem ms_ambient_joint_continuous {I : Set ℝ} {V : ℝ → KFun Ω}
    (hV : ContinuousOn V I) :
    ContinuousOn (fun q : ℝ × E n => ambient Ω (V q.1) q.2)
      (I ×ˢ closure Ω) := by
  rw [continuousOn_iff_continuous_restrict]
  let X := ↥(I ×ˢ closure Ω)
  have ht : Continuous (fun q : X => (⟨q.val.1, q.property.1⟩ : ↥I)) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hx : Continuous (fun q : X => (⟨q.val.2, q.property.2⟩ : ↥(closure Ω))) :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have htime : Continuous (fun q : X => V q.val.1) := hV.restrict.comp ht
  change Continuous (fun q : X => ambient Ω (V q.val.1) q.val.2)
  have he : (fun q : X => ambient Ω (V q.val.1) q.val.2) =
      (fun q : X => V q.val.1 ⟨q.val.2, q.property.2⟩) :=
    funext fun q => ambient_apply (V q.val.1) q.property.2
  rw [he]
  exact htime.eval hx

/-- Bounded linear evaluation carries the value-space derivative to the
scalar time derivative at any fixed point of the closure. -/
private theorem ms_ambient_hasDerivAt {U : ℝ → KFun Ω} {t : ℝ}
    (hU : DifferentiableAt ℝ U t) {x : E n} (hx : x ∈ closure Ω) :
    HasDerivAt (fun s => ambient Ω (U s) x) (ambient Ω (deriv U t) x) t := by
  let L : KFun Ω →L[ℝ] ℝ :=
    BoundedContinuousFunction.evalCLM ℝ (⟨x, hx⟩ : ↥(closure Ω))
  have h : HasDerivAt (fun s => L (U s)) (L (deriv U t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t hU.hasDerivAt
  have he (s : ℝ) : ambient Ω (U s) x = L (U s) := ambient_apply (U s) hx
  rw [funext he, ambient_apply (deriv U t) hx]
  exact h

/-- N10: forget the mild structure and recover the supplied ambient classical predicate. -/
theorem mild_to_isSolution (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hT : 0 < T) (hU : IsMildSolution H P T f U) :
    IsSolution Ω φ P T (ambient Ω f)
      (fun t => ambient Ω (U t))
      (fun t => ambient Ω (signalValue H P (U t))) := by
  have h := mild_classical hn hΩ H P hU
  refine
    { continuousOn := ms_ambient_joint_continuous hU.continuous
      initial := ?_
      pos := ?_
      contDiffOn := fun t ht => (h.spatial.1 t ht).1
      differentiableAt := ?_
      continuousOn_deriv := ?_
      neumann := h.neumann
      signal := h.signal
      equation := ?_ }
  · intro x hx
    rw [hU.initial]
  · intro t ht x hx
    rw [ambient_apply (U t) hx]
    exact hU.positive t ht ⟨x, hx⟩
  · intro t ht x hx
    exact (ms_ambient_hasDerivAt (h.differentiable t ht) hx).differentiableAt
  · apply (ms_ambient_joint_continuous h.derivative_continuous).congr
    intro q hq
    exact (ms_ambient_hasDerivAt (h.differentiable q.1 hq.1) hq.2).deriv
  · intro t ht x hx
    change deriv (fun s => ambient Ω (U s) x) t = _
    rw [(ms_ambient_hasDerivAt (h.differentiable t ht) (subset_closure hx)).deriv,
      h.equation t ht x (subset_closure hx),
      lapWithin_eq_laplacian hΩ (h.spatial.1 t ht) hx]
    have hpos : PositiveC1Slice (U t) :=
      ⟨hU.c1 t ht, hU.positive t ⟨ht.1.le, ht.2⟩⟩
    have hf := nonlinear_flux_expansion hn hΩ H P hpos (h.signal t ht) hx
    linarith only [hf]

/-- N11: constructed positive mild solutions agree on every common time. -/
theorem mild_unique (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T S : ℝ} {f : KFun Ω} {U W : ℝ → KFun Ω}
    (hT : 0 < T) (hS : 0 < S)
    (hU : IsMildSolution H P T f U) (hW : IsMildSolution H P S f W) :
    ∀ t ∈ Ico 0 (min T S), U t = W t := by
  sorry

end

end ShenWork.HigherDim.Existence
