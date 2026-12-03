import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.MildContinuation

/-!
# Endpoint escape and the exported maximal-continuation type

M04--M05. The internal construction is maximal in the positive mild class.
The exported carrier retains exactly the existing classical solution
predicate and the requested finite-horizon alternative.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace ShenWork.HigherDim.Existence

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

/-- Arbitrarily large values occur arbitrarily close to the finite terminal time. -/
def UnboundedNear (Ω : Set (E n)) (T : ℝ) (u : ℝ → Scalar n) : Prop :=
  ∀ K : ℝ, ∀ s ∈ Ico 0 T,
    ∃ t ∈ Ioo s T, ∃ x ∈ closure Ω, K < u t x

/-- Values fall below every positive threshold arbitrarily close to the terminal time.
The predicate does not assert positivity; `IsSolution.pos` supplies it. -/
def ArbitrarilySmallNear (Ω : Set (E n)) (T : ℝ) (u : ℝ → Scalar n) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ s ∈ Ico 0 T,
    ∃ t ∈ Ioo s T, ∃ x ∈ closure Ω, u t x < δ

/-- The exact upper-blowup or lower-floor-loss alternative requested for IsSolution. -/
def EndpointAlternative (Ω : Set (E n)) (T : ℝ) (u : ℝ → Scalar n) : Prop :=
  UnboundedNear Ω T u ∨ ArbitrarilySmallNear Ω T u

/-- Every compact positive range band is eventually left by every terminal-time slice. -/
def EscapesPositiveBands (Ω : Set (E n)) (T : ℝ) (u : ℝ → Scalar n) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ s ∈ Ico 0 T,
    ∀ t ∈ Ioo s T, ¬ ∀ x ∈ closure Ω, δ ≤ u t x ∧ u t x ≤ M

/-- The infimum of a continuous slice on the closure. -/
def valueMin (Ω : Set (E n)) (f : KFun Ω) : ℝ :=
  sInf (Set.range (fun x : ↥(closure Ω) => f x))

/-- For a positive slice, this is maximum value plus reciprocal minimum value. -/
def escapeSize (Ω : Set (E n)) (f : KFun Ω) : ℝ :=
  ‖f‖ + (valueMin Ω f)⁻¹

/-- Positive continuous slices on the compact nonempty closure have positive minima. -/
theorem valueMin_pos (hΩ : IsSmoothBoundedDomain Ω φ)
    (f : KFun Ω) (hf : ∀ x, 0 < f x) :
    0 < valueMin Ω f ∧
      ∃ x : ↥(closure Ω), f x = valueMin Ω f := by
  have hc : ContinuousOn (ambient Ω f) (closure Ω) := by
    apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (fun x : ↥(closure Ω) => ambient Ω f x)
    have he : (fun x : ↥(closure Ω) => ambient Ω f x) = fun x => f x :=
      funext fun x => ambient_apply f x.property
    rw [he]
    exact f.continuous
  have hcompact : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hne : (closure Ω).Nonempty := hΩ.isConnected.nonempty.mono subset_closure
  obtain ⟨x, hx, hmin⟩ := hcompact.exists_isMinOn hne hc
  let x₀ : ↥(closure Ω) := ⟨x, hx⟩
  have hmin' (y : ↥(closure Ω)) : f x₀ ≤ f y := by
    have h := hmin y.property
    change ambient Ω f x ≤ ambient Ω f (y : E n) at h
    rw [ambient_apply f hx, ambient_apply f y.property] at h
    exact h
  have hmem : f x₀ ∈ Set.range (fun y : ↥(closure Ω) => f y) := ⟨x₀, rfl⟩
  have hlow : ∀ r ∈ Set.range (fun y : ↥(closure Ω) => f y), f x₀ ≤ r := by
    rintro r ⟨y, rfl⟩
    exact hmin' y
  have heq : valueMin Ω f = f x₀ :=
    le_antisymm (csInf_le ⟨f x₀, hlow⟩ hmem) (le_csInf ⟨f x₀, hmem⟩ hlow)
  rw [heq]
  exact ⟨hf x₀, ⟨x₀, rfl⟩⟩

/-- M04: a finite maximal mild horizon forces eventual escape from every positive band. -/
theorem finite_mild_escapes_bands
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hT : 0 < T) (hU : IsMildSolution H P T f U)
    (hmax : ∀ S, T < S →
      ¬ ∃ V : ℝ → KFun Ω, IsMildSolution H P S f V) :
    EscapesPositiveBands Ω T (fun t => ambient Ω (U t)) := by
  intro δ hδ M
  obtain ⟨τ, hτ, hext⟩ := extend_from_band hn hΩ H P (M := max δ M)
    hδ (le_max_left δ M)
  let s := max 0 (T - τ / 2)
  have hs : s ∈ Ico 0 T := by
    change 0 ≤ max 0 (T - τ / 2) ∧ max 0 (T - τ / 2) < T
    exact ⟨le_max_left _ _, max_lt_iff.mpr ⟨hT, by linarith only [hτ]⟩⟩
  refine ⟨s, hs, ?_⟩
  intro t ht hband
  have htT : t ∈ Ico 0 T := ⟨hs.1.trans ht.1.le, ht.2⟩
  have hband' : ∀ x : ↥(closure Ω), δ ≤ U t x ∧ U t x ≤ max δ M := by
    intro x
    have h := hband x x.property
    change δ ≤ ambient Ω (U t) (x : E n) ∧ ambient Ω (U t) (x : E n) ≤ M at h
    rw [ambient_apply (U t) x.property] at h
    exact ⟨h.1, h.2.trans (le_max_right δ M)⟩
  obtain ⟨W, hW, _⟩ := hext T f U hT hU t htT hband'
  have hst : T - τ / 2 ≤ s := le_max_right _ _
  have hlong : T < t + τ := by linarith only [hst, ht.1, hτ]
  exact hmax (t + τ) hlong ⟨W, hW⟩

/-- The band formulation implies the precise combined escape limit in the route. -/
theorem escapeSize_tendsto_atTop
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {T : ℝ} (_hT : 0 < T) (U : ℝ → KFun Ω)
    (hpos : ∀ t ∈ Ico 0 T, ∀ x, 0 < U t x)
    (hescape : EscapesPositiveBands Ω T (fun t => ambient Ω (U t))) :
    Tendsto (fun t => escapeSize Ω (U t)) (𝓝[<] T) atTop := by
  apply tendsto_atTop.2
  intro K
  let L := max 1 K
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hKL : K ≤ L := le_max_right _ _
  obtain ⟨s, hs, hband⟩ := hescape (1 / L) (one_div_pos.mpr hL) L
  have hnear : Ioi s ∈ 𝓝[<] T :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs.2)
  filter_upwards [hnear, self_mem_nhdsWithin] with t hst htT
  change s < t at hst
  change t < T at htT
  have ht : t ∈ Ico 0 T := ⟨hs.1.trans hst.le, htT⟩
  have hmin : 0 < valueMin Ω (U t) := (valueMin_pos hΩ (U t) (hpos t ht)).1
  by_contra hbad
  have hsmall : ‖U t‖ + (valueMin Ω (U t))⁻¹ < K := lt_of_not_ge hbad
  have hn : ‖U t‖ ≤ L := by
    linarith only [hsmall, hKL, inv_nonneg.mpr hmin.le]
  have hi : (valueMin Ω (U t))⁻¹ ≤ L := by
    linarith only [hsmall, hKL, norm_nonneg (U t)]
  have hi' : 1 / valueMin Ω (U t) ≤ L := by simpa only [one_div] using hi
  have hlow : 1 / L ≤ valueMin Ω (U t) := by
    apply (div_le_iff₀ hL).2
    calc
      1 ≤ L * valueMin Ω (U t) := (div_le_iff₀ hmin).1 hi'
      _ = _ := mul_comm _ _
  have hb : BddBelow (Set.range (fun x : ↥(closure Ω) => U t x)) := by
    refine ⟨0, ?_⟩
    rintro r ⟨x, rfl⟩
    exact (hpos t ht x).le
  apply hband t ⟨hst, htT⟩
  intro x hx
  change 1 / L ≤ ambient Ω (U t) x ∧ ambient Ω (U t) x ≤ L
  rw [ambient_apply (U t) hx]
  have hmem : U t ⟨x, hx⟩ ∈ Set.range (fun y : ↥(closure Ω) => U t y) :=
    ⟨⟨x, hx⟩, rfl⟩
  have hminle : valueMin Ω (U t) ≤ U t ⟨x, hx⟩ := csInf_le hb hmem
  have hnorm : U t ⟨x, hx⟩ ≤ ‖U t‖ := by
    calc
      _ ≤ |U t ⟨x, hx⟩| := le_abs_self _
      _ ≤ ‖U t‖ := by
        rw [← Real.norm_eq_abs]
        exact BoundedContinuousFunction.norm_coe_le_norm (U t) ⟨x, hx⟩
  exact ⟨hlow.trans hminle, hnorm.trans hn⟩

/-- M04 in the literal maximum-plus-reciprocal-minimum formulation. -/
theorem finite_mild_escape_limit
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hT : 0 < T) (hU : IsMildSolution H P T f U)
    (hmax : ∀ S, T < S →
      ¬ ∃ V : ℝ → KFun Ω, IsMildSolution H P S f V) :
    Tendsto (fun t => escapeSize Ω (U t)) (𝓝[<] T) atTop := by
  exact escapeSize_tendsto_atTop hΩ hT U hU.positive
    (finite_mild_escapes_bands hn hΩ H P hT hU hmax)

/-- Eventual escape from every positive band implies the requested endpoint disjunction. -/
theorem endpointAlternative_of_band_escape
    {T : ℝ} (_hT : 0 < T) {u : ℝ → Scalar n}
    (hescape : EscapesPositiveBands Ω T u) :
    EndpointAlternative Ω T u := by
  classical
  unfold EndpointAlternative
  by_cases hu : UnboundedNear Ω T u
  · exact Or.inl hu
  · right
    by_contra hl
    unfold UnboundedNear at hu
    unfold ArbitrarilySmallNear at hl
    push Not at hu hl
    obtain ⟨K, s, hs, hupper⟩ := hu
    obtain ⟨δ, hδ, r, hr, hlower⟩ := hl
    obtain ⟨q, hq, hescape'⟩ := hescape δ hδ K
    let m := max q (max s r)
    have hm : m < T := max_lt_iff.mpr ⟨hq.2, max_lt_iff.mpr ⟨hs.2, hr.2⟩⟩
    let t := (m + T) / 2
    have hmt : m < t := by dsimp only [t]; linarith only [hm]
    have htT : t < T := by dsimp only [t]; linarith only [hm]
    have hqt : q < t := (le_max_left q (max s r)).trans_lt hmt
    have hst : s < t := by
      calc
        s ≤ max s r := le_max_left _ _
        _ ≤ m := le_max_right _ _
        _ < t := hmt
    have hrt : r < t := by
      calc
        r ≤ max s r := le_max_right _ _
        _ ≤ m := le_max_right _ _
        _ < t := hmt
    exact hescape' t ⟨hqt, htT⟩
      (fun x hx => ⟨hlower t ⟨hrt, htT⟩ x hx, hupper t ⟨hst, htT⟩ x hx⟩)

/-- A maximal-continuation branch using the domain's actual defining normal. -/
inductive MaximalSolution (Ω : Set (E n)) (φ : Scalar n)
    (P : Parameters) (u₀ : Scalar n) : Type where
  /-- A finite positive lifetime together with its terminal-time alternative. -/
  | finite (Tmax : ℝ) (u v : ℝ → Scalar n)
      (Tmax_pos : 0 < Tmax)
      (solution : IsSolution Ω φ P Tmax u₀ u v)
      (alternative : EndpointAlternative Ω Tmax u)
  /-- One coherent pair that is a classical solution on every finite positive horizon. -/
  | global (u v : ℝ → Scalar n)
      (solution : ∀ T : ℝ, 0 < T → IsSolution Ω φ P T u₀ u v)

/-- M05: export the coherent mild construction using an already constructed heat operator. -/
theorem exists_maximal_solution_of_heat
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x) :
    Nonempty (MaximalSolution Ω φ P (ambient Ω f)) := by
  classical
  let U := coherentTrajectory H P f
  by_cases hb : BddAbove (reachableHorizons H P f)
  · let T := finiteReachableHorizon H P f
    have hT : 0 < T := finiteReachableHorizon_pos hn hΩ H P f hf hb
    have hU : IsMildSolution H P T f U :=
      coherentTrajectory_mild_finite hn hΩ H P f hf hb
    have hmax : ∀ S, T < S → ¬ ∃ W : ℝ → KFun Ω, IsMildSolution H P S f W := by
      intro S hTS
      exact finiteReachableHorizon_maximal H P f hb S (hT.trans hTS) hTS
    exact ⟨MaximalSolution.finite T
      (fun t => ambient Ω (U t)) (fun t => ambient Ω (signalValue H P (U t)))
      hT (mild_to_isSolution hn hΩ H P hT hU)
      (endpointAlternative_of_band_escape hT
        (finite_mild_escapes_bands hn hΩ H P hT hU hmax))⟩
  · refine ⟨MaximalSolution.global
      (fun t => ambient Ω (U t)) (fun t => ambient Ω (signalValue H P (U t))) ?_⟩
    intro T hT
    exact mild_to_isSolution hn hΩ H P hT
      (coherentTrajectory_mild_global hn hΩ H P f hb T hT)

/-- Changing only the exterior values of the initial datum preserves IsSolution. -/
theorem solution_initial_congr {P : Parameters} {T : ℝ}
    {f g : Scalar n} {u v : ℝ → Scalar n}
    (hfg : EqOn f g (closure Ω)) (h : IsSolution Ω φ P T f u v) :
    IsSolution Ω φ P T g u v := by
  exact
    { continuousOn := h.continuousOn
      initial := fun x hx => (h.initial x hx).trans (hfg hx)
      pos := h.pos
      contDiffOn := h.contDiffOn
      differentiableAt := h.differentiableAt
      continuousOn_deriv := h.continuousOn_deriv
      neumann := h.neumann
      signal := h.signal
      equation := h.equation }

/-- The exported existence assertion depends only on the initial values on the closure. -/
theorem maximalSolution_initial_congr {P : Parameters} {f g : Scalar n}
    (hfg : EqOn f g (closure Ω)) :
    Nonempty (MaximalSolution Ω φ P f) ↔
      Nonempty (MaximalSolution Ω φ P g) := by
  have hforward (a b : Scalar n) (hab : EqOn a b (closure Ω))
      (h : Nonempty (MaximalSolution Ω φ P a)) :
      Nonempty (MaximalSolution Ω φ P b) := by
    obtain ⟨w⟩ := h
    cases w with
    | finite T u v hp hs ha =>
      exact ⟨MaximalSolution.finite T u v hp (solution_initial_congr hab hs) ha⟩
    | global u v hs =>
      exact ⟨MaximalSolution.global u v (fun T hT => solution_initial_congr hab (hs T hT))⟩
  exact ⟨hforward f g hfg, hforward g f hfg.symm⟩

/-- Every continuous initial datum bounded away from zero has a maximal positive branch. -/
theorem exists_maximal_solution
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (P : Parameters) (u₀ : Scalar n)
    (hcont : ContinuousOn u₀ (closure Ω))
    (hpos : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closure Ω, δ ≤ u₀ x) :
    Nonempty (MaximalSolution Ω φ P u₀) := by
  let f : KFun Ω := restrictContinuous hΩ u₀ hcont
  have hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x := by
    obtain ⟨δ, hδ, hu⟩ := hpos
    exact ⟨δ, hδ, fun x => hu x x.property⟩
  have hrep : EqOn (ambient Ω f) u₀ (closure Ω) := by
    intro x hx
    exact ambient_apply f hx
  obtain ⟨H⟩ := exists_neumannHeat hn hΩ
  exact (maximalSolution_initial_congr hrep).1
    (exists_maximal_solution_of_heat hn hΩ H P f hf)

end ShenWork.HigherDim.Existence
