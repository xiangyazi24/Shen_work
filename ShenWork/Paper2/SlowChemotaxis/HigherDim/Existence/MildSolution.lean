import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.Picard

/-!
# Positive mild solutions, their classical bootstrap, and uniqueness

This file contains N08--N11. It supplies the public mild-class interface
used by maximal continuation. Classicality is proved in two stages:
first spatial first-derivative Hölder bounds, then continuous quarter-Hölder
forcing and the integrable second-derivative heat estimate.
-/

open Set Filter Topology MeasureTheory Laplacian
open scoped ContDiff BigOperators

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

/-- A finite supremum bounds each norm on the closure. -/
private lemma ms_half_point {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (hg : ValuesBounded Ω g) {x : E n} (hx : x ∈ closure Ω) :
    ‖g x‖ ≤ supNorm Ω g :=
  le_csSup hg (Set.mem_insert_of_mem 0 ⟨x, hx, rfl⟩)

/-- Each finite value supremum is nonnegative. -/
private lemma ms_half_sup_nonneg {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (hg : ValuesBounded Ω g) : 0 ≤ supNorm Ω g :=
  le_csSup hg (Set.mem_insert 0 _)

/-- The finite Hölder seminorm is nonnegative. -/
private lemma ms_half_semi_nonneg {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (hg : HolderFinite Ω (1 / 2) g) : 0 ≤ holderSeminorm Ω (1 / 2) g :=
  le_csSup hg (Set.mem_insert 0 _)

/-- A bound for the half-Hölder seminorm gives the corresponding increment estimate. -/
private lemma ms_half_increment {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (hg : HolderFinite Ω (1 / 2) g) {R : ℝ}
    (hR : holderSeminorm Ω (1 / 2) g ≤ R)
    {x y : E n} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    ‖g x - g y‖ ≤ R * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  by_cases he : x = y
  · subst y
    simp [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  · have hp : 0 < ‖x - y‖ ^ (1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) _
    have hmem : ‖g x - g y‖ / ‖x - y‖ ^ (1 / 2 : ℝ) ∈
        holderValues Ω (1 / 2) g :=
      Set.mem_insert_of_mem 0 ⟨x, hx, y, hy, he, rfl⟩
    exact (div_le_iff₀ hp).mp ((le_csSup hg hmem).trans hR)

/-- Pointwise value and increment bounds control the concrete Hölder norm. -/
private lemma ms_half_from_bounds {g : Scalar n} {A L : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hc : ContinuousOn g (closure Ω))
    (hv : ∀ x ∈ closure Ω, ‖g x‖ ≤ A)
    (hd : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ‖g x - g y‖ ≤ L * ‖x - y‖ ^ (1 / 2 : ℝ)) :
    HolderRegular Ω (1 / 2) g ∧ holderNorm Ω (1 / 2) g ≤ A + L := by
  have hs : ∀ r ∈ normValues Ω g, r ≤ A := by
    intro r hr
    change r ∈ insert 0 {v | ∃ x ∈ closure Ω, v = ‖g x‖} at hr
    rcases Set.mem_insert_iff.mp hr with h | h
    · rw [h]
      exact hA
    · obtain ⟨x, hx, rfl⟩ := h
      exact hv x hx
  have hh : ∀ r ∈ holderValues Ω (1 / 2) g, r ≤ L := by
    intro r hr
    change r ∈ insert 0 {v | ∃ x ∈ closure Ω, ∃ y ∈ closure Ω,
      x ≠ y ∧ v = ‖g x - g y‖ / ‖x - y‖ ^ (1 / 2 : ℝ)} at hr
    rcases Set.mem_insert_iff.mp hr with h | h
    · rw [h]
      exact hL
    · obtain ⟨x, hx, y, hy, hxy, rfl⟩ := h
      have hp : 0 < ‖x - y‖ ^ (1 / 2 : ℝ) :=
        Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
      exact (div_le_iff₀ hp).mpr (hd x hx y hy)
  refine ⟨⟨hc, ⟨A, hs⟩, ⟨L, hh⟩⟩, ?_⟩
  exact add_le_add (csSup_le ⟨0, Set.mem_insert 0 _⟩ hs)
    (csSup_le ⟨0, Set.mem_insert 0 _⟩ hh)

/-- The within-gradient coordinates represent the within derivative by the Riesz map. -/
private lemma ms_half_grad_repr (g : Scalar n) (x : E n) :
    gradWithin Ω g x = (InnerProductSpace.toDual ℝ (E n)).symm (dWithin Ω g x) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let w := (InnerProductSpace.toDual ℝ (E n)).symm (dWithin Ω g x)
  calc
    gradWithin Ω g x = ∑ i : Fin n, inner ℝ (b i) w • b i := by
      unfold gradWithin
      apply Finset.sum_congr rfl
      intro i _
      have hbi : b i = basisVector i := by
        simp only [b, basisVector, EuclideanSpace.basisFun_apply]
      have hi : inner ℝ (b i) w = dWithin Ω g x (b i) := by
        rw [real_inner_comm]
        exact InnerProductSpace.toDual_symm_apply
      rw [hi, hbi]
    _ = w := b.sum_repr' w

/-- The first-order Hölder norm is nonnegative on its stated regularity class. -/
private lemma ms_half_c1holder_nonneg {g : Scalar n}
    (hg : C1HolderRegular Ω (1 / 2) g) :
    0 ≤ c1HolderNorm Ω (1 / 2) g :=
  add_nonneg
    (add_nonneg (ms_half_sup_nonneg hg.1.2.1) (ms_half_sup_nonneg hg.1.2.2))
    (ms_half_semi_nonneg hg.2)

/-- One first-order half-Hölder budget bounds both values and gradients,
and both of their half-Hölder increments. -/
private theorem ms_half_slice_data (hΩ : IsSmoothBoundedDomain Ω φ) {B : ℝ}
    (hB : 0 ≤ B) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ g : Scalar n,
      C1HolderRegular Ω (1 / 2) g → c1HolderNorm Ω (1 / 2) g ≤ B →
      (∀ x ∈ closure Ω, ‖g x‖ ≤ R ∧ ‖gradWithin Ω g x‖ ≤ R) ∧
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        ‖g x - g y‖ ≤ R * ‖x - y‖ ^ (1 / 2 : ℝ) ∧
        ‖gradWithin Ω g x - gradWithin Ω g y‖ ≤ R * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨I, hI, hinterp⟩ := c1_to_holder_interpolation hΩ
    (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  let R := I * B
  have hR : 0 ≤ R := mul_nonneg (zero_le_one.trans hI) hB
  have hBR : B ≤ R := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hI hB
  refine ⟨R, hR, ?_⟩
  intro g hg hgb
  have hv0 := ms_half_sup_nonneg hg.1.2.1
  have hd0 := ms_half_sup_nonneg hg.1.2.2
  have hh0 := ms_half_semi_nonneg hg.2
  have hc1 : c1Norm Ω g ≤ B := (c1Holder_controls_c1 hg).2.trans hgb
  have hv : supNorm Ω g ≤ B := (c1_controls_values hg.1).trans hc1
  have hd : supNorm Ω (dWithin Ω g) ≤ B := by
    exact (le_add_of_nonneg_left hv0).trans hc1
  have hsemi : holderSeminorm Ω (1 / 2) (dWithin Ω g) ≤ B := by
    exact (le_add_of_nonneg_left (add_nonneg hv0 hd0)).trans hgb
  have hc10 : 0 ≤ c1Norm Ω g := add_nonneg hv0 hd0
  obtain ⟨hreg, hbound⟩ := hinterp g hg.1
  have hpow (r : ℝ) (hr : 0 ≤ r) :
      r ^ (1 - (1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ) = r := by
    rw [← Real.rpow_add_of_nonneg hr
      (by norm_num : 0 ≤ (1 : ℝ) - 1 / 2) (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    norm_num
  have hV : holderNorm Ω (1 / 2) g ≤ R := by
    calc
      _ ≤ I * (supNorm Ω g) ^ (1 - (1 / 2 : ℝ)) *
          (c1Norm Ω g) ^ (1 / 2 : ℝ) := hbound
      _ ≤ I * B ^ (1 - (1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hv0 hv (by norm_num)) (zero_le_one.trans hI)
        · exact Real.rpow_le_rpow hc10 hc1 (by norm_num)
        · exact Real.rpow_nonneg hc10 _
        · positivity
      _ = R := by rw [mul_assoc, hpow B hB]
  have hvs : holderSeminorm Ω (1 / 2) g ≤ R :=
    (le_add_of_nonneg_left hv0).trans hV
  refine ⟨?_, ?_⟩
  · intro x hx
    refine ⟨(ms_half_point hg.1.2.1 hx).trans (hv.trans hBR), ?_⟩
    rw [ms_half_grad_repr, LinearIsometryEquiv.norm_map]
    exact (ms_half_point hg.1.2.2 hx).trans (hd.trans hBR)
  · intro x hx y hy
    refine ⟨ms_half_increment hreg.2.2 hvs hx hy, ?_⟩
    rw [ms_half_grad_repr (Ω := Ω) g x, ms_half_grad_repr (Ω := Ω) g y,
      ← map_sub, LinearIsometryEquiv.norm_map]
    exact ms_half_increment hg.2 (hsemi.trans hBR) hx hy

/-- The finite-dimensional space of the two values and their two gradients. -/
private abbrev MSJet (n : ℕ) := ℝ × (ℝ × (E n × E n))

/-- The expanded forcing as a scalar function of the value-gradient tuple.
The squared signal-gradient norm is written as its self inner product. -/
private def msJetForcing (P : Parameters) (q : MSJet n) : ℝ :=
  inner ℝ
    ((-P.χ * P.m * q.1 ^ (P.m - 1) * (1 + q.2.1) ^ (-P.β)) • q.2.2.2)
    q.2.2.1 +
    (-P.χ * q.1 ^ P.m *
      ((1 + q.2.1) ^ (-P.β) * (P.μ * q.2.1 - P.ν * q.1 ^ P.γ) -
        P.β * (1 + q.2.1) ^ (-P.β - 1) * inner ℝ q.2.2.2 q.2.2.2) +
      q.1 * (P.a - P.b * q.1 ^ P.α))

/-- The forcing is smooth in its four inputs where its two real power bases
are positive. The self inner product is smooth even at zero gradient. -/
private theorem ms_jet_forcing_smooth (P : Parameters) :
    ContDiffOn ℝ 1 (msJetForcing (n := n) P)
      {q : MSJet n | 0 < q.1 ∧ 0 < 1 + q.2.1} := by
  intro q hq
  change 0 < q.1 ∧ 0 < 1 + q.2.1 at hq
  apply ContDiffAt.contDiffWithinAt
  have hu : ContDiffAt ℝ 1 (fun p : MSJet n => p.1) q := by fun_prop
  have hv : ContDiffAt ℝ 1 (fun p : MSJet n => p.2.1) q := by fun_prop
  have hgu : ContDiffAt ℝ 1 (fun p : MSJet n => p.2.2.1) q := by fun_prop
  have hgv : ContDiffAt ℝ 1 (fun p : MSJet n => p.2.2.2) q := by fun_prop
  have hb : ContDiffAt ℝ 1 (fun p : MSJet n => 1 + p.2.1) q :=
    contDiffAt_const.add hv
  have hp (r : ℝ) : ContDiffAt ℝ 1 (fun p : MSJet n => p.1 ^ r) q :=
    hu.rpow_const_of_ne hq.1.ne'
  have hs (r : ℝ) : ContDiffAt ℝ 1 (fun p : MSJet n => (1 + p.2.1) ^ r) q :=
    hb.rpow_const_of_ne hq.2.ne'
  have hD : ContDiffAt ℝ 1
      (fun p : MSJet n => (-P.χ * P.m * p.1 ^ (P.m - 1) *
        (1 + p.2.1) ^ (-P.β)) • p.2.2.2) q :=
    ((contDiffAt_const.mul (hp (P.m - 1))).mul (hs (-P.β))).smul hgv
  have hC : ContDiffAt ℝ 1
      (fun p : MSJet n => -P.χ * p.1 ^ P.m *
        ((1 + p.2.1) ^ (-P.β) * (P.μ * p.2.1 - P.ν * p.1 ^ P.γ) -
          P.β * (1 + p.2.1) ^ (-P.β - 1) * inner ℝ p.2.2.2 p.2.2.2) +
        p.1 * (P.a - P.b * p.1 ^ P.α)) q :=
    ((contDiffAt_const.mul (hp P.m)).mul
      (((hs (-P.β)).mul ((contDiffAt_const.mul hv).sub
        (contDiffAt_const.mul (hp P.γ)))).sub
        ((contDiffAt_const.mul (hs (-P.β - 1))).mul (hgv.inner ℝ hgv)))).add
      (hu.mul (contDiffAt_const.sub (contDiffAt_const.mul (hp P.α))))
  exact (hD.inner ℝ hgu).add hC

/-- On a compact convex positive band of value-gradient tuples the expanded
forcing is uniformly bounded and Lipschitz. -/
private theorem ms_jet_forcing_bound (P : Parameters) {δ M R : ℝ}
    (hδ : 0 < δ) :
    let K : Set (MSJet n) := Icc δ M ×ˢ (Icc 0 R ×ˢ
      (Metric.closedBall (0 : E n) R ×ˢ Metric.closedBall (0 : E n) R))
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x ∈ K, ‖msJetForcing P x‖ ≤ C) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖msJetForcing P x - msJetForcing P y‖ ≤ C * ‖x - y‖ := by
  dsimp only
  let K : Set (MSJet n) := Icc δ M ×ˢ (Icc 0 R ×ˢ
    (Metric.closedBall (0 : E n) R ×ˢ Metric.closedBall (0 : E n) R))
  let O : Set (MSJet n) := {q | 0 < q.1 ∧ 0 < 1 + q.2.1}
  let G := msJetForcing (n := n) P
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hconv : Convex ℝ K := (convex_Icc _ _).prod ((convex_Icc _ _).prod
    ((convex_closedBall _ _).prod (convex_closedBall _ _)))
  have hO : IsOpen O := by
    have h1 : Continuous (fun q : MSJet n => q.1) := continuous_fst
    have h2 : Continuous (fun q : MSJet n => 1 + q.2.1) := by fun_prop
    exact (isOpen_lt continuous_const h1).inter (isOpen_lt continuous_const h2)
  have hKO : K ⊆ O := by
    intro p hp
    change p.1 ∈ Icc δ M ∧ p.2.1 ∈ Icc 0 R ∧
      p.2.2.1 ∈ Metric.closedBall (0 : E n) R ∧
      p.2.2.2 ∈ Metric.closedBall (0 : E n) R at hp
    change 0 < p.1 ∧ 0 < 1 + p.2.1
    exact ⟨hδ.trans_le hp.1.1, by linarith only [hp.2.1.1]⟩
  have hG : ContDiffOn ℝ 1 G O := ms_jet_forcing_smooth P
  have hD : ContinuousOn (fderiv ℝ G) O :=
    hG.continuousOn_fderiv_of_isOpen hO le_rfl
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hG.continuousOn.mono hKO)
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn (hD.mono hKO)
  let C := max 0 (max A L)
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨C, hC, ?_, ?_⟩
  · intro x hx
    exact (hA x hx).trans ((le_max_left A L).trans (le_max_right 0 _))
  · intro x hx y hy
    apply hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _ hy hx
    · intro z hz
      exact (hG.contDiffAt (hO.mem_nhds (hKO hz))).differentiableAt_one
    · intro z hz
      exact (hL z hz).trans ((le_max_right A L).trans (le_max_right 0 _))

/-- Evaluation of a bounded continuous function is relatively continuous
for its zero ambient representative. -/
private lemma ms_half_ambient_cont (g : KFun Ω) :
    ContinuousOn (ambient Ω g) (closure Ω) := by
  apply continuousOn_iff_continuous_restrict.mpr
  change Continuous (fun x : ↥(closure Ω) => ambient Ω g x)
  have he : (fun x : ↥(closure Ω) => ambient Ω g x) = fun x => g x :=
    funext fun x => ambient_apply g x.property
  rw [he]
  exact g.continuous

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
  obtain ⟨δ, M, hδ, hδM, hband⟩ := mild_prefix_band hΩ H P hU
    (ha.le.trans hab.le) hbT
  obtain ⟨B, hB, hfirst⟩ := mild_first_holder hn hΩ H P hU ha hab hbT
  obtain ⟨R, hR, hdata⟩ := ms_half_slice_data hΩ hB
  obtain ⟨C, hC, hsize, hLip⟩ := ms_jet_forcing_bound (n := n) P
    (M := M) (R := R) hδ
  let F : ℝ → KFun Ω := fun t => nonlinearForcing H P (U t)
  have hsub : Icc a b ⊆ Ioo 0 T :=
    fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hbT⟩
  have hhalf : ∀ t ∈ Icc a b,
      HolderRegular Ω (1 / 2) (ambient Ω (F t)) ∧
        holderNorm Ω (1 / 2) (ambient Ω (F t)) ≤ C + C * R := by
    intro t ht
    let u := ambient Ω (U t)
    let v := ambient Ω (signalValue H P (U t))
    let Z : E n → MSJet n := fun x =>
      (u x, (v x, (gradWithin Ω u x, gradWithin Ω v x)))
    have htT : t ∈ Ico 0 T := ⟨(hsub ht).1.le, (hsub ht).2⟩
    have hbandt := hband t ⟨htT.1, ht.2⟩
    have hs : PositiveC1Slice (U t) := ⟨hU.c1 t (hsub ht), hU.positive t htT⟩
    obtain ⟨hu, hv, hsum⟩ := hfirst t ht
    have hub : c1HolderNorm Ω (1 / 2) u ≤ B :=
      (le_add_of_nonneg_right (ms_half_c1holder_nonneg hv)).trans hsum
    have hvb : c1HolderNorm Ω (1 / 2) v ≤ B :=
      (le_add_of_nonneg_left (ms_half_c1holder_nonneg hu)).trans hsum
    obtain ⟨huval, huinc⟩ := hdata u hu hub
    obtain ⟨hvval, hvinc⟩ := hdata v hv hvb
    have hvpos (x : E n) (hx : x ∈ closure Ω) : 0 ≤ v x := by
      change 0 ≤ ambient Ω (signalValue H P (U t)) x
      rw [ambient_apply _ hx, ms_signal_as_resolvent]
      apply (resolvent_order_bound H P.μ_pos _).2.1
      intro y
      change 0 ≤ P.ν * (max (ambient Ω (U t) y) 0) ^ P.γ
      exact mul_nonneg P.ν_pos.le (Real.rpow_nonneg (le_max_right _ _) _)
    have hZ (x : E n) (hx : x ∈ closure Ω) :
        Z x ∈ Icc δ M ×ˢ (Icc 0 R ×ˢ
          (Metric.closedBall (0 : E n) R ×ˢ Metric.closedBall (0 : E n) R)) := by
      change u x ∈ Icc δ M ∧ v x ∈ Icc 0 R ∧
        gradWithin Ω u x ∈ Metric.closedBall (0 : E n) R ∧
        gradWithin Ω v x ∈ Metric.closedBall (0 : E n) R
      refine ⟨?_, ⟨hvpos x hx, ?_⟩, ?_, ?_⟩
      · change ambient Ω (U t) x ∈ Icc δ M
        rw [ambient_apply _ hx]
        exact hbandt ⟨x, hx⟩
      · exact (le_abs_self (v x)).trans
          (by simpa only [Real.norm_eq_abs] using (hvval x hx).1)
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact (huval x hx).2
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact (hvval x hx).2
    have hZinc (x : E n) (hx : x ∈ closure Ω) (y : E n) (hy : y ∈ closure Ω) :
        ‖Z x - Z y‖ ≤ R * ‖x - y‖ ^ (1 / 2 : ℝ) := by
      change max ‖u x - u y‖ (max ‖v x - v y‖
        (max ‖gradWithin Ω u x - gradWithin Ω u y‖
          ‖gradWithin Ω v x - gradWithin Ω v y‖)) ≤ _
      exact max_le_iff.mpr ⟨(huinc x hx y hy).1,
        max_le_iff.mpr ⟨(hvinc x hx y hy).1,
          max_le_iff.mpr ⟨(huinc x hx y hy).2, (hvinc x hx y hy).2⟩⟩⟩
    have he (x : E n) (hx : x ∈ closure Ω) :
        ambient Ω (F t) x = msJetForcing P (Z x) := by
      rw [ambient_apply _ hx]
      change nonlinearForcing H P (U t) ⟨x, hx⟩ = _
      rw [nonlinearForcing_apply hn hΩ H P hs]
      simp only [rawNonlinearForcing, driftValue, reactionValue, msJetForcing,
        Z, u, v, real_inner_self_eq_norm_sq]
    apply ms_half_from_bounds hC (mul_nonneg hC hR) (ms_half_ambient_cont (F t))
    · intro x hx
      rw [he x hx]
      exact hsize (Z x) (hZ x hx)
    · intro x hx y hy
      rw [he x hx, he y hy]
      calc
        _ ≤ C * ‖Z x - Z y‖ := hLip (Z x) (hZ x hx) (Z y) (hZ y hy)
        _ ≤ C * (R * ‖x - y‖ ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hZinc x hx y hy) hC
        _ = _ := by ring
  obtain ⟨I, hI, hinterp⟩ := holder_interpolation (Ω := Ω) (V := ℝ)
    (η := (1 / 4 : ℝ)) (θ := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hFc : ContinuousOn F (Icc a b) :=
    mild_forcing_continuous hn hΩ H P hU ha hab.le hbT
  refine ⟨⟨?_, ?_⟩, C + C * R, add_nonneg hC (mul_nonneg hC hR), hhalf⟩
  · intro t ht
    exact (hinterp _ (hhalf t ht).1).1.2.2
  · intro t ht
    exact lower_holder_continuity hΩ
      (η := (1 / 4 : ℝ)) (θ := (1 / 2 : ℝ)) (B := C + C * R)
      (by norm_num) (by norm_num) (by norm_num) ht (hFc t ht)
      (fun s hs => (hhalf s hs).1) (fun s hs => (hhalf s hs).2)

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

/-- Translating a mild trajectory to a nonnegative starting time preserves the
mild class. The shifted square-root weight is bounded by the original one. -/
private theorem ms_shift_mild (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T a : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (ha : 0 ≤ a) (haT : a < T) :
    IsMildSolution H P (T - a) (U a) (fun s => U (s + a)) := by
  have hmap0 : MapsTo (fun s : ℝ => s + a) (Ico 0 (T - a)) (Ico 0 T) := by
    intro s hs
    exact ⟨by linarith only [hs.1, ha], by linarith only [hs.2]⟩
  have hmap : MapsTo (fun s : ℝ => s + a) (Ioo 0 (T - a)) (Ioo 0 T) := by
    intro s hs
    exact ⟨by linarith only [hs.1, ha], by linarith only [hs.2]⟩
  have hcont : Continuous (fun s : ℝ => s + a) := continuous_id.add continuous_const
  refine
    { initial := by simp
      continuous := hU.continuous.comp' hcont.continuousOn hmap0
      positive := fun s hs => hU.positive (s + a) (hmap0 hs)
      c1 := fun s hs => hU.c1 (s + a) (hmap hs)
      c1_continuous := ?_
      weighted := ?_
      mild := ?_ }
  · intro s hs
    have hm : Tendsto (fun r : ℝ => r + a) (𝓝[Ioo 0 (T - a)] s)
        (𝓝[Ioo 0 T] (s + a)) :=
      hcont.continuousWithinAt.tendsto_nhdsWithin hmap
    exact (hU.c1_continuous (s + a) (hmap hs)).comp hm
  · intro b hb hbT
    have hab : 0 < b + a := by linarith only [hb, ha]
    have habT : b + a < T := by linarith only [hbT]
    obtain ⟨A, hA, hgrad⟩ := hU.weighted (b + a) hab habT
    refine ⟨A, hA, ?_⟩
    intro s hs
    have hsa : s + a ∈ Ioc 0 (b + a) :=
      ⟨by linarith only [hs.1, ha], by linarith only [hs.2]⟩
    have hsT : s + a ∈ Ioo 0 T := ⟨hsa.1, hsa.2.trans_lt habT⟩
    have hd := ms_half_sup_nonneg (hU.c1 (s + a) hsT).2.2
    have hle : s ≤ s + a := by linarith only [ha]
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) hd).trans
      (hgrad (s + a) hsa)
  · intro s hs
    change U (s + a) = H.op s (U a) +
      ∫ r in Ioo 0 s, H.op (s - r) (nonlinearForcing H P (U (r + a)))
    rcases eq_or_lt_of_le hs.1 with hz | hp
    · subst s
      simp [H.spec.zero]
    · have hsT := hmap0 hs
      have hpos : 0 < s + a := by linarith only [hp, ha]
      let F : ℝ → KFun Ω := fun r => nonlinearForcing H P (U r)
      have hFc : ContinuousOn F (Ioc 0 (s + a)) :=
        ms_forcing_prefix_continuous hn hΩ H P hU hsT.2
      obtain ⟨A, B, hA, hB, hF⟩ :=
        mild_prefix_forcing_bound hn hΩ H P hU hpos hsT.2
      have hsEq : U (s + a) = evolutionFrom H 0 f F (s + a) := by
        simpa only [evolutionFrom, sub_zero, duhamelFrom, F] using hU.mild (s + a) hsT
      have haEq : U a = evolutionFrom H 0 f F a := by
        simpa only [evolutionFrom, sub_zero, duhamelFrom, F] using hU.mild a ⟨ha, haT⟩
      have hrestart := evolution_restart (a := a) (t := s + a) H hpos hA hB
        hFc hF ha (by linarith only [hp]) le_rfl f
      rw [← hsEq, ← haEq] at hrestart
      have hd : duhamelFrom H a F (s + a) =
          ∫ r in Ioo 0 s, H.op (s - r) (F (r + a)) := by
        let G : ℝ → KFun Ω := fun r => H.op (s + a - r) (F r)
        have htrans : (∫ r in (0 : ℝ)..s, G (r + a)) =
            ∫ r in a..(s + a), G r := by
          simpa only [zero_add] using
            (intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := s) G a)
        have hle : a ≤ s + a := by linarith only [hp]
        have htrans' : (∫ r in Ioo 0 s, G (r + a)) =
            ∫ r in Ioo a (s + a), G r := by
          simpa only [intervalIntegral.integral_of_le hp.le,
            intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo] using htrans
        unfold duhamelFrom
        change (∫ r in Ioo a (s + a), G r) = _
        rw [← htrans']
        apply setIntegral_congr_fun measurableSet_Ioo
        intro r _
        change H.op (s + a - (r + a)) (F (r + a)) = H.op (s - r) (F (r + a))
        have he : s + a - (r + a) = s - r := by ring
        rw [he]
      have he : s + a - a = s := by ring
      rw [he, hd] at hrestart
      exact hrestart

/-- N11: constructed positive mild solutions agree on every common time. -/
theorem mild_unique (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T S : ℝ} {f : KFun Ω} {U W : ℝ → KFun Ω}
    (hT : 0 < T) (hS : 0 < S)
    (hU : IsMildSolution H P T f U) (hW : IsMildSolution H P S f W) :
    ∀ t ∈ Ico 0 (min T S), U t = W t := by
  intro t ht
  have htT : t < T := ht.2.trans_le (min_le_left _ _)
  have htS : t < S := ht.2.trans_le (min_le_right _ _)
  let I := ↥(Icc (0 : ℝ) t)
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let Eeq : Set I := {s | U (s : ℝ) = W (s : ℝ)}
  have hsubT : Icc (0 : ℝ) t ⊆ Ico 0 T :=
    fun _ hs => ⟨hs.1, hs.2.trans_lt htT⟩
  have hsubS : Icc (0 : ℝ) t ⊆ Ico 0 S :=
    fun _ hs => ⟨hs.1, hs.2.trans_lt htS⟩
  have hcU : Continuous (fun s : I => U (s : ℝ)) :=
    (hU.continuous.mono hsubT).restrict
  have hcW : Continuous (fun s : I => W (s : ℝ)) :=
    (hW.continuous.mono hsubS).restrict
  have hclosed : IsClosed Eeq := isClosed_eq hcU hcW
  have hcompact : IsCompact Eeq := hclosed.isCompact
  have hnonempty : Eeq.Nonempty := by
    refine ⟨⟨0, ⟨le_rfl, ht.1⟩⟩, ?_⟩
    change U 0 = W 0
    calc
      U 0 = H.op 0 f := by simpa using hU.mild 0 ⟨le_rfl, hT⟩
      _ = W 0 := by simpa using (hW.mild 0 ⟨le_rfl, hS⟩).symm
  obtain ⟨a, ha, hmax⟩ := hcompact.exists_isMaxOn hnonempty
    (continuous_subtype_val.continuousOn : ContinuousOn (fun s : I => (s : ℝ)) Eeq)
  have ha0 : 0 ≤ (a : ℝ) := a.property.1
  have hat : (a : ℝ) ≤ t := a.property.2
  change U (a : ℝ) = W (a : ℝ) at ha
  by_cases he : (a : ℝ) = t
  · simpa only [he] using ha
  · have hat' : (a : ℝ) < t := lt_of_le_of_ne hat he
    have haT : (a : ℝ) < T := hat'.trans htT
    have haS : (a : ℝ) < S := hat'.trans htS
    have hUs := ms_shift_mild hn hΩ H P hU ha0 haT
    have hWs : IsMildSolution H P (S - (a : ℝ)) (U a)
        (fun s => W (s + (a : ℝ))) := by
      rw [ha]
      exact ms_shift_mild hn hΩ H P hW ha0 haS
    let c := min (T - (a : ℝ)) (S - (a : ℝ))
    have hc : 0 < c := lt_min (sub_pos.mpr haT) (sub_pos.mpr haS)
    let b := min 1 (c / 2)
    have hb : 0 < b := lt_min zero_lt_one (half_pos hc)
    have hb1 : b ≤ 1 := min_le_left _ _
    have hbc : b < c := (min_le_right _ _).trans_lt (by linarith only [hc])
    have hbT : b < T - (a : ℝ) := hbc.trans_le (min_le_left _ _)
    have hbS : b < S - (a : ℝ) := hbc.trans_le (min_le_right _ _)
    obtain ⟨q, hq, _, hagree⟩ := mild_agree_short_prefix hn hΩ H P hUs hWs
      hb hb1 hbT hbS
      (ms_forcing_prefix_continuous hn hΩ H P hUs hbT)
      (ms_forcing_prefix_continuous hn hΩ H P hWs hbS)
    let r := min q (t - (a : ℝ))
    have hr : 0 < r := lt_min hq (sub_pos.mpr hat')
    have hrq : r ≤ q := min_le_left _ _
    have hrt : r ≤ t - (a : ℝ) := min_le_right _ _
    let z : I := ⟨r + (a : ℝ),
      ⟨by linarith only [hr, ha0], by linarith only [hrt]⟩⟩
    have hz : z ∈ Eeq := by
      change U (r + (a : ℝ)) = W (r + (a : ℝ))
      exact hagree r ⟨hr.le, hrq⟩
    have hh : (z : ℝ) ≤ (a : ℝ) := isMaxOn_iff.mp hmax z hz
    change r + (a : ℝ) ≤ (a : ℝ) at hh
    exfalso
    linarith only [hh, hr]

end

end ShenWork.HigherDim.Existence
