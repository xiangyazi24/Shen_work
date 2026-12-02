import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.MildSolution

/-!
# Restart, coherent union, and the maximal mild horizon

M01--M03. Maximality is constructed in the positive mild class.
The coherent union has an explicit choice definition; uniqueness makes
all choices agree on their common nonnegative time intervals.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace ShenWork.HigherDim.Existence

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

/-- Translation of a Banach-valued trajectory in time. -/
def timeShift (s : ℝ) (U : ℝ → KFun Ω) : ℝ → KFun Ω :=
  fun t => U (s + t)

/-- Splice a restarted trajectory after a cut lying strictly inside the overlap. -/
def spliceAt (s r : ℝ) (U V : ℝ → KFun Ω) : ℝ → KFun Ω :=
  fun t => if t ≤ r then U t else V (t - s)

/-- Restriction to a shorter positive horizon preserves the strong mild class. -/
theorem mild_mono (H : NeumannHeat Ω φ) (P : Parameters)
    {T S : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hS : 0 < S) (hST : S ≤ T) (hU : IsMildSolution H P T f U) :
    IsMildSolution H P S f U := by
  have hco : Ico (0 : ℝ) S ⊆ Ico 0 T :=
    fun _ ht => ⟨ht.1, ht.2.trans_le hST⟩
  have hoo : Ioo (0 : ℝ) S ⊆ Ioo 0 T :=
    fun _ ht => ⟨ht.1, ht.2.trans_le hST⟩
  exact
    { initial := hU.initial
      continuous := hU.continuous.mono hco
      positive := fun t ht => hU.positive t (hco ht)
      c1 := fun t ht => hU.c1 t (hoo ht)
      c1_continuous := fun t ht =>
        (hU.c1_continuous t (hoo ht)).mono_left (nhdsWithin_mono t hoo)
      weighted := fun b hb hbS => hU.weighted b hb (hbS.trans_le hST)
      mild := fun t ht => hU.mild t (hco ht) }

/-- Positive prefixes, including their right endpoints, have continuous forcing. -/
private theorem mct_forcing_prefix_continuous (hn : 0 < n)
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

/-- M01: the exact Duhamel identity after a restart, before any use of classicality. -/
theorem mild_restart_identity
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T s : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hT : 0 < T) (hU : IsMildSolution H P T f U)
    (hs : s ∈ Ico 0 T) :
    ∀ t ∈ Ico 0 (T - s),
      U (s + t) = H.op t (U s) +
        ∫ r in Ioc 0 t,
          H.op (t - r) (nonlinearForcing H P (U (s + r))) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hz | hp
  · subst t
    simp [H.spec.zero]
  · have hstT : s + t < T := by linarith only [ht.2]
    have hst : 0 < s + t := add_pos_of_nonneg_of_pos hs.1 hp
    let F : ℝ → KFun Ω := fun a => nonlinearForcing H P (U a)
    have hFc : ContinuousOn F (Ioc 0 (s + t)) :=
      mct_forcing_prefix_continuous hn hΩ H P hU hstT
    obtain ⟨A, B, hA, hB, hF⟩ :=
      mild_prefix_forcing_bound hn hΩ H P hU hst hstT
    have hEq : U (s + t) = evolutionFrom H 0 f F (s + t) := by
      simpa only [evolutionFrom, sub_zero, duhamelFrom, F] using
        hU.mild (s + t) ⟨hst.le, hstT⟩
    have hEqS : U s = evolutionFrom H 0 f F s := by
      simpa only [evolutionFrom, sub_zero, duhamelFrom, F] using hU.mild s hs
    have hrestart := evolution_restart (a := s) (t := s + t) H hst hA hB
      hFc hF hs.1 (by linarith only [hp]) le_rfl f
    rw [← hEq, ← hEqS] at hrestart
    let G : ℝ → KFun Ω := fun a => H.op (s + t - a) (F a)
    have htrans : (∫ r in (0 : ℝ)..t, G (s + r)) =
        ∫ r in s..(s + t), G r := by
      simpa only [add_zero] using
        (intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := t) G s)
    have hle : s ≤ s + t := by linarith only [hp]
    have htrans' : (∫ r in Ioc 0 t, G (s + r)) =
        ∫ r in Ioo s (s + t), G r := by
      simpa only [intervalIntegral.integral_of_le hp.le,
        intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo] using htrans
    have hd : duhamelFrom H s F (s + t) =
        ∫ r in Ioc 0 t, H.op (t - r) (F (s + r)) := by
      unfold duhamelFrom
      change (∫ r in Ioo s (s + t), G r) = _
      rw [← htrans']
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      change H.op (s + t - (s + r)) (F (s + r)) = H.op (t - r) (F (s + r))
      have he : s + t - (s + r) = t - r := by ring
      rw [he]
    have he : s + t - s = t := by ring
    rw [he, hd] at hrestart
    exact hrestart

/-- M01: positive-time slices can be used as new initial data in the same mild class. -/
theorem mild_restart
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T s : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hT : 0 < T) (hU : IsMildSolution H P T f U)
    (hs : s ∈ Ico 0 T) :
    IsMildSolution H P (T - s) (U s) (timeShift s U) := by
  have hmap0 : MapsTo (fun t : ℝ => s + t) (Ico 0 (T - s)) (Ico 0 T) := by
    intro t ht
    exact ⟨add_nonneg hs.1 ht.1, by linarith only [ht.2]⟩
  have hmap : MapsTo (fun t : ℝ => s + t) (Ioo 0 (T - s)) (Ioo 0 T) := by
    intro t ht
    exact ⟨add_pos_of_nonneg_of_pos hs.1 ht.1, by linarith only [ht.2]⟩
  have hc : Continuous (fun t : ℝ => s + t) := continuous_const.add continuous_id
  refine
    { initial := by simp [timeShift]
      continuous := hU.continuous.comp' hc.continuousOn hmap0
      positive := fun t ht => hU.positive (s + t) (hmap0 ht)
      c1 := fun t ht => hU.c1 (s + t) (hmap ht)
      c1_continuous := ?_
      weighted := ?_
      mild := ?_ }
  · intro t ht
    have hm : Tendsto (fun r : ℝ => s + r) (𝓝[Ioo 0 (T - s)] t)
        (𝓝[Ioo 0 T] (s + t)) :=
      hc.continuousWithinAt.tendsto_nhdsWithin hmap
    exact (hU.c1_continuous (s + t) (hmap ht)).comp hm
  · intro b hb hbT
    have hsb : 0 < s + b := add_pos_of_nonneg_of_pos hs.1 hb
    have hsbT : s + b < T := by linarith only [hbT]
    obtain ⟨A, hA, hgrad⟩ := hU.weighted (s + b) hsb hsbT
    refine ⟨A, hA, ?_⟩
    intro t ht
    have hst : s + t ∈ Ioc 0 (s + b) :=
      ⟨add_pos_of_nonneg_of_pos hs.1 ht.1, by linarith only [ht.2]⟩
    have htT : s + t ∈ Ioo 0 T := ⟨hst.1, hst.2.trans_lt hsbT⟩
    have hd : 0 ≤ supNorm Ω (dWithin Ω (ambient Ω (U (s + t)))) :=
      le_csSup (hU.c1 (s + t) htT).2.2 (Set.mem_insert 0 _)
    have hle : t ≤ s + t := by linarith only [hs.1]
    change Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (U (s + t)))) ≤ A
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) hd).trans
      (hgrad (s + t) hst)
  · intro t ht
    change U (s + t) = H.op t (U s) +
      ∫ r in Ioo 0 t, H.op (t - r) (nonlinearForcing H P (U (s + r)))
    rw [← integral_Ioc_eq_integral_Ioo]
    exact mild_restart_identity hn hΩ H P hT hU hs t ht

/-- Splicing inside an overlap avoids a new differentiability corner. -/
theorem mild_splice
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T S s r : ℝ} {f : KFun Ω} {U V : ℝ → KFun Ω}
    (hT : 0 < T) (hS : 0 < S)
    (hU : IsMildSolution H P T f U)
    (hs : s ∈ Ico 0 T)
    (hV : IsMildSolution H P S (U s) V)
    (hsr : s < r) (hrT : r < T) (hrS : r < s + S) :
    IsMildSolution H P (s + S) f (spliceAt s r U V) ∧
      ∀ t ∈ Ico 0 (min T (s + S)), spliceAt s r U V t = U t := by
  sorry

/-- Positive horizons attained by solutions in the constructed mild class. -/
def reachableHorizons (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω) : Set ℝ :=
  {T | 0 < T ∧ ∃ U : ℝ → KFun Ω, IsMildSolution H P T f U}

/-- The candidate finite endpoint, used only when the reachable set is bounded above. -/
def finiteReachableHorizon (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω) : ℝ :=
  sSup (reachableHorizons H P f)

/-- Choose a trajectory through each time if one reaches that time, and otherwise use f. -/
def coherentTrajectory (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω) :
    ℝ → KFun Ω := by
  classical
  exact fun t =>
    if h : ∃ U : ℝ → KFun Ω, ∃ T : ℝ,
        0 < T ∧ t < T ∧ IsMildSolution H P T f U
    then (Classical.choose h) t
    else f

/-- A positive continuous datum has at least one reachable horizon. -/
theorem reachableHorizons_nonempty
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x) :
    (reachableHorizons H P f).Nonempty := by
  obtain ⟨δ, hδ, hf⟩ := hf
  let M : ℝ := max δ ‖f‖
  have hδM : δ ≤ M := le_max_left _ _
  have hband : InValueBand δ M f := by
    intro x
    exact ⟨hf x, (BoundedContinuousFunction.apply_le_norm f x).trans
      (le_max_right _ _)⟩
  obtain ⟨τ, hτ, _, hex⟩ := exists_positive_mild hn hΩ H P hδ hδM
  obtain ⟨U, hU, _⟩ := hex f hband
  exact ⟨τ, hτ, U, hU⟩

/-- Reachable positive horizons are closed under shortening. -/
theorem reachableHorizons_downward
    (H : NeumannHeat Ω φ) (P : Parameters) {f : KFun Ω} {S T : ℝ}
    (hT : T ∈ reachableHorizons H P f) (hS : 0 < S) (hST : S ≤ T) :
    S ∈ reachableHorizons H P f := by
  obtain ⟨_, U, hU⟩ := hT
  exact ⟨hS, U, mild_mono H P hS hST hU⟩

/-- Uniqueness identifies the coherent choice with every existing trajectory. -/
theorem coherentTrajectory_agrees
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hT : 0 < T) (hU : IsMildSolution H P T f U) :
    ∀ t ∈ Ico 0 T, coherentTrajectory H P f t = U t := by
  intro t ht
  have hex : ∃ V : ℝ → KFun Ω, ∃ R : ℝ,
      0 < R ∧ t < R ∧ IsMildSolution H P R f V :=
    ⟨U, T, hT, ht.2, hU⟩
  unfold coherentTrajectory
  rw [dif_pos hex]
  obtain ⟨R, hR, htR, hV⟩ := Classical.choose_spec hex
  exact mild_unique hn hΩ H P hR hT hV hU t ⟨ht.1, lt_min htR ht.2⟩

/-- The coherent union is mild on every reachable interval. -/
theorem coherentTrajectory_mild_at_reachable
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} (hT : T ∈ reachableHorizons H P f) :
    IsMildSolution H P T f (coherentTrajectory H P f) := by
  obtain ⟨hT, U, hU⟩ := hT
  let W := coherentTrajectory H P f
  have he : EqOn W U (Ico 0 T) :=
    coherentTrajectory_agrees hn hΩ H P hT hU
  refine
    { initial := (he ⟨le_rfl, hT⟩).trans hU.initial
      continuous := hU.continuous.congr he
      positive := ?_
      c1 := ?_
      c1_continuous := ?_
      weighted := ?_
      mild := ?_ }
  · intro t ht x
    change 0 < W t x
    rw [he ht]
    exact hU.positive t ht x
  · intro t ht
    change C1Regular Ω (ambient Ω (W t))
    rw [he ⟨ht.1.le, ht.2⟩]
    exact hU.c1 t ht
  · intro t ht
    change Tendsto (fun s => c1Norm Ω (ambient Ω (W s - W t)))
      (𝓝[Ioo 0 T] t) (𝓝 0)
    refine (hU.c1_continuous t ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [he ⟨hs.1.le, hs.2⟩, he ⟨ht.1.le, ht.2⟩]
  · intro b hb hbT
    obtain ⟨A, hA, hgrad⟩ := hU.weighted b hb hbT
    refine ⟨A, hA, ?_⟩
    intro t ht
    change Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (W t))) ≤ A
    rw [he ⟨ht.1.le, ht.2.trans_lt hbT⟩]
    exact hgrad t ht
  · intro t ht
    change W t = H.op t f +
      ∫ s in Ioo 0 t, H.op (t - s) (nonlinearForcing H P (W s))
    rw [he ht, hU.mild t ht]
    apply congrArg (fun v : KFun Ω => H.op t f + v)
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    change H.op (t - s) (nonlinearForcing H P (U s)) =
      H.op (t - s) (nonlinearForcing H P (W s))
    rw [he ⟨hs.1.le, hs.2.trans ht.2⟩]

/-- A bounded reachable set has a strictly positive supremum. -/
theorem finiteReachableHorizon_pos
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x)
    (hb : BddAbove (reachableHorizons H P f)) :
    0 < finiteReachableHorizon H P f := by
  obtain ⟨T, hT⟩ := reachableHorizons_nonempty hn hΩ H P f hf
  have hT0 : 0 < T := hT.1
  exact hT0.trans_le (le_csSup hb hT)

/-- Every time strictly below the finite supremum is crossed by a reachable horizon. -/
theorem finiteReachableHorizon_approx
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x)
    (hb : BddAbove (reachableHorizons H P f)) :
    ∀ s < finiteReachableHorizon H P f,
      ∃ T ∈ reachableHorizons H P f, s < T := by
  intro s hs
  exact exists_lt_of_lt_csSup (reachableHorizons_nonempty hn hΩ H P f hf) hs

/-- M02: the coherent union is mild on the entire finite maximal interval. -/
theorem coherentTrajectory_mild_finite
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x)
    (hb : BddAbove (reachableHorizons H P f)) :
    IsMildSolution H P (finiteReachableHorizon H P f) f
      (coherentTrajectory H P f) := by
  let L := finiteReachableHorizon H P f
  let W := coherentTrajectory H P f
  have hL : 0 < L := finiteReachableHorizon_pos hn hΩ H P f hf hb
  have hp (a : ℝ) (ha : a < L) :
      ∃ R : ℝ, a < R ∧ IsMildSolution H P R f W := by
    obtain ⟨R, hR, haR⟩ := finiteReachableHorizon_approx hn hΩ H P f hf hb a ha
    exact ⟨R, haR, coherentTrajectory_mild_at_reachable hn hΩ H P hR⟩
  obtain ⟨R₀, _, h₀⟩ := hp 0 hL
  have hnear (t R : ℝ) (htR : t < R) (J : Set ℝ) :
      ∀ᶠ z in 𝓝[J] t, z < R :=
    nhdsWithin_le_nhds (Iio_mem_nhds htR)
  change IsMildSolution H P L f W
  refine
    { initial := h₀.initial
      continuous := ?_
      positive := ?_
      c1 := ?_
      c1_continuous := ?_
      weighted := ?_
      mild := ?_ }
  · intro t ht
    obtain ⟨R, htR, hR⟩ := hp t ht.2
    apply (hR.continuous t ⟨ht.1, htR⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, hnear t R htR (Ico 0 L)] with z hz hzR
    exact ⟨hz.1, hzR⟩
  · intro t ht
    obtain ⟨R, htR, hR⟩ := hp t ht.2
    exact hR.positive t ⟨ht.1, htR⟩
  · intro t ht
    obtain ⟨R, htR, hR⟩ := hp t ht.2
    exact hR.c1 t ⟨ht.1, htR⟩
  · intro t ht
    obtain ⟨R, htR, hR⟩ := hp t ht.2
    apply (hR.c1_continuous t ⟨ht.1, htR⟩).mono_left
    apply nhdsWithin_le_of_mem
    filter_upwards [self_mem_nhdsWithin, hnear t R htR (Ioo 0 L)] with z hz hzR
    exact ⟨hz.1, hzR⟩
  · intro b hb0 hbL
    obtain ⟨R, hbR, hR⟩ := hp b hbL
    exact hR.weighted b hb0 hbR
  · intro t ht
    obtain ⟨R, htR, hR⟩ := hp t ht.2
    exact hR.mild t ⟨ht.1, htR⟩

/-- The finite supremum cannot be exceeded by another positive mild solution. -/
theorem finiteReachableHorizon_maximal
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hb : BddAbove (reachableHorizons H P f)) :
    ∀ T, 0 < T → finiteReachableHorizon H P f < T →
      ¬ ∃ U : ℝ → KFun Ω, IsMildSolution H P T f U := by
  intro T hT hlt h
  obtain ⟨U, hU⟩ := h
  have hmem : T ∈ reachableHorizons H P f := ⟨hT, U, hU⟩
  exact (not_lt_of_ge (le_csSup hb hmem)) hlt

/-- M02: an unbounded reachable set gives one coherent global mild trajectory. -/
theorem coherentTrajectory_mild_global
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hb : ¬ BddAbove (reachableHorizons H P f)) :
    ∀ T, 0 < T → IsMildSolution H P T f (coherentTrajectory H P f) := by
  intro T hT
  have hex : ∃ R ∈ reachableHorizons H P f, T < R := by
    by_contra h
    apply hb
    refine ⟨T, ?_⟩
    intro R hR
    by_contra hle
    exact h ⟨R, hR, lt_of_not_ge hle⟩
  obtain ⟨R, hR, hTR⟩ := hex
  exact mild_mono H P hT hTR.le
    (coherentTrajectory_mild_at_reachable hn hΩ H P hR)

/-- M03: a common range band gives a common restart lifetime, before the datum is chosen. -/
theorem uniform_restart
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      ∀ f : KFun Ω, (∀ x, δ ≤ f x ∧ f x ≤ M) →
        ∃ U : ℝ → KFun Ω, IsMildSolution H P τ f U := by
  obtain ⟨τ, hτ, hτ1, hex⟩ := exists_positive_mild hn hΩ H P hδ hδM
  refine ⟨τ, hτ, hτ1, ?_⟩
  intro f hf
  obtain ⟨U, hU, _⟩ := hex f hf
  exact ⟨U, hU⟩

/-- Uniform restart and overlap uniqueness extend any trajectory from a band-valued slice. -/
theorem extend_from_band
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ (T : ℝ) (f : KFun Ω) (U : ℝ → KFun Ω),
        0 < T → IsMildSolution H P T f U →
        ∀ s ∈ Ico 0 T, (∀ x, δ ≤ U s x ∧ U s x ≤ M) →
          ∃ W : ℝ → KFun Ω,
            IsMildSolution H P (s + τ) f W ∧
              ∀ t ∈ Ico 0 (min T (s + τ)), W t = U t := by
  obtain ⟨τ, hτ, _, hex⟩ := uniform_restart hn hΩ H P hδ hδM
  refine ⟨τ, hτ, ?_⟩
  intro T f U hT hU s hs hband
  obtain ⟨V, hV⟩ := hex (U s) hband
  let d := min (T - s) τ
  let r := s + d / 2
  have hd : 0 < d := lt_min (sub_pos.mpr hs.2) hτ
  have hdT : d ≤ T - s := min_le_left _ _
  have hdτ : d ≤ τ := min_le_right _ _
  have hsr : s < r := by
    change s < s + d / 2
    linarith only [hd]
  have hrT : r < T := by
    change s + d / 2 < T
    linarith only [hd, hdT]
  have hrτ : r < s + τ := by
    change s + d / 2 < s + τ
    linarith only [hd, hdτ]
  exact ⟨spliceAt s r U V, mild_splice hn hΩ H P hT hτ hU hs hV hsr hrT hrτ⟩

end ShenWork.HigherDim.Existence
