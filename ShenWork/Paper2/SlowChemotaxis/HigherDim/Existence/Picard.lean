import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.WeightedPaths

/-!
# The nonlinear contraction and a profile-independent lifespan

This file contains N06--N07. The trajectory metric is the maximum of the
two product norms. The route's sum-norm upper constants remain valid for
this metric and give the same dependence only on the positive value band.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

namespace ShenWork.HigherDim.Existence

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
variable {τ δ M : ℝ} {H : NeumannHeat Ω φ} {P : Parameters}

/-- The upper bound for the distance from the heat center after one Picard step. -/
noncomputable def selfMapSize (CH : ℝ) (C : CoefficientBounds H P δ M)
    (t : ℝ) : ℝ :=
  (2 + Real.pi * CH) * C.B0 * (CH * M + δ / 2) * Real.sqrt t +
    (1 + 2 * CH) * C.C0 * t

/-- The Lipschitz factor for one Picard step. -/
noncomputable def contractionSize (CH : ℝ) (C : CoefficientBounds H P δ M)
    (t : ℝ) : ℝ :=
  (2 + Real.pi * CH) * (C.B0 + C.LB * (CH * M + δ / 2)) * Real.sqrt t +
    (1 + 2 * CH) * C.LC * t

/-- An explicit positive time depending only on the band and coefficient constants. -/
noncomputable def chosenLocalTime (CH : ℝ) (C : CoefficientBounds H P δ M) : ℝ :=
  let r := δ / 2
  let A := (2 + Real.pi * CH) * C.B0 * (CH * M + r)
  let D := (1 + 2 * CH) * C.C0
  let E := (2 + Real.pi * CH) * (C.B0 + C.LB * (CH * M + r))
  let F := (1 + 2 * CH) * C.LC
  min 1 (min ((r / (2 * (A + 1))) ^ 2)
    (min (r / (2 * (D + 1)))
      (min ((1 / (4 * (E + 1))) ^ 2) (1 / (4 * (F + 1))))))

/-- Multiplication by a nonnegative coefficient consumes at most the prescribed budget. -/
private lemma pc_small_product {a r k x : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hk : 0 < k) (hx : x ≤ r / (k * (a + 1))) : a * x ≤ r / k := by
  have ha1 : 0 < a + 1 := by linarith
  have hd : 0 < k * (a + 1) := mul_pos hk ha1
  calc
    _ ≤ a * (r / (k * (a + 1))) := mul_le_mul_of_nonneg_left hx ha
    _ ≤ (a + 1) * (r / (k * (a + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hr hd.le)
    _ = r / k := by
      field_simp

/-- N07: the explicit time satisfies both smallness inequalities. -/
theorem chosenLocalTime_spec {CH : ℝ} (hCH : 0 ≤ CH)
    (hδ : 0 < δ) (hδM : δ ≤ M) (C : CoefficientBounds H P δ M) :
    0 < chosenLocalTime CH C ∧ chosenLocalTime CH C ≤ 1 ∧
      selfMapSize CH C (chosenLocalTime CH C) ≤ δ / 2 ∧
      contractionSize CH C (chosenLocalTime CH C) ≤ 1 / 2 := by
  obtain ⟨hB, hC, hLB, hLC⟩ := C.nonneg
  have hM : 0 ≤ M := hδ.le.trans hδM
  let r : ℝ := δ / 2
  let A := (2 + Real.pi * CH) * C.B0 * (CH * M + r)
  let D := (1 + 2 * CH) * C.C0
  let E₀ := (2 + Real.pi * CH) * (C.B0 + C.LB * (CH * M + r))
  let F := (1 + 2 * CH) * C.LC
  have hr : 0 < r := by dsimp [r]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E₀ := by dsimp [E₀]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let a := r / (2 * (A + 1))
  let d := r / (2 * (D + 1))
  let e := 1 / (4 * (E₀ + 1))
  let g := 1 / (4 * (F + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  have hg : 0 < g := by dsimp [g]; positivity
  let T := min 1 (min (a ^ 2) (min d (min (e ^ 2) g)))
  have hT : 0 < T := by
    dsimp only [T]
    exact lt_min zero_lt_one (lt_min (by positivity : 0 < a ^ 2)
      (lt_min hd (lt_min (by positivity : 0 < e ^ 2) hg)))
  have hT1 : T ≤ 1 := min_le_left _ _
  have hTa : T ≤ a ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hTd : T ≤ d :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTe : T ≤ e ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hTg : T ≤ g :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hsa : Real.sqrt T ≤ a := by
    calc
      _ ≤ Real.sqrt (a ^ 2) := Real.sqrt_le_sqrt hTa
      _ = a := Real.sqrt_sq ha.le
  have hse : Real.sqrt T ≤ e := by
    calc
      _ ≤ Real.sqrt (e ^ 2) := Real.sqrt_le_sqrt hTe
      _ = e := Real.sqrt_sq he.le
  have hA' : A * Real.sqrt T ≤ r / 2 :=
    pc_small_product hA hr.le (by norm_num) hsa
  have hD' : D * T ≤ r / 2 :=
    pc_small_product hD hr.le (by norm_num) hTd
  have hE' : E₀ * Real.sqrt T ≤ 1 / 4 :=
    pc_small_product hE (by norm_num) (by norm_num) hse
  have hF' : F * T ≤ 1 / 4 :=
    pc_small_product hF (by norm_num) (by norm_num) hTg
  change 0 < T ∧ T ≤ 1 ∧ A * Real.sqrt T + D * T ≤ r ∧
    E₀ * Real.sqrt T + F * T ≤ 1 / 2
  exact ⟨hT, hT1, by linarith only [hA', hD'], by linarith only [hE', hF']⟩

/-- The actual Picard value formula, before packaging its derivative graph. -/
noncomputable def picardValues (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) (w : WeightedSpace Ω τ) (t : ℝ) : KFun Ω :=
  H.op t f +
    ∫ s in Ioo (0 : ℝ) t, H.op (t - s) (nonlinearForcing H P (weightedEval w s))

open InnerProductSpace
open scoped BigOperators

/-- A finite concrete supremum bounds each pointwise norm on the closure. -/
private lemma pc_point_sup {Y : Type*} [NormedAddCommGroup Y] {F : E n → Y}
    (hF : ValuesBounded Ω F) {x : E n} (hx : x ∈ closure Ω) :
    ‖F x‖ ≤ supNorm Ω F :=
  le_csSup hF (Set.mem_insert_of_mem 0 ⟨x, hx, rfl⟩)

/-- Finite concrete suprema are nonnegative because zero is included. -/
private lemma pc_sup_nonneg {Y : Type*} [NormedAddCommGroup Y] {F : E n → Y}
    (hF : ValuesBounded Ω F) : 0 ≤ supNorm Ω F :=
  le_csSup hF (Set.mem_insert 0 _)

/-- The pointwise difference of two bounded fields is bounded by its concrete supremum. -/
private lemma pc_point_sub_sup {Y : Type*} [NormedAddCommGroup Y] {F G : E n → Y}
    (hF : ValuesBounded Ω F) (hG : ValuesBounded Ω G) {x : E n}
    (hx : x ∈ closure Ω) :
    ‖F x - G x‖ ≤ supNorm Ω (fun y => F y - G y) := by
  have hb : ValuesBounded Ω (fun y => F y - G y) := by
    refine ⟨supNorm Ω F + supNorm Ω G, ?_⟩
    intro r hr
    change r ∈ insert 0 {q | ∃ y ∈ closure Ω, q = ‖F y - G y‖} at hr
    rcases Set.mem_insert_iff.mp hr with he | he
    · rw [he]
      exact add_nonneg (pc_sup_nonneg hF) (pc_sup_nonneg hG)
    · obtain ⟨y, hy, rfl⟩ := he
      exact (norm_sub_le _ _).trans
        (add_le_add (pc_point_sup hF hy) (pc_point_sup hG hy))
  exact pc_point_sup hb hx

/-- The zero extension of the difference is the difference of the zero extensions. -/
private lemma pc_ambient_sub (f g : KFun Ω) :
    ambient Ω (f - g) = ambient Ω f - ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · simp [ambient, hx]
  · simp [ambient, hx]

/-- The zero extension of a sum is the sum of the zero extensions. -/
private lemma pc_ambient_add (f g : KFun Ω) :
    ambient Ω (f + g) = ambient Ω f + ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · simp [ambient, hx]
  · simp [ambient, hx]

/-- Differences of classical first-order slices remain classical. -/
private lemma pc_c1_sub (hΩ : IsSmoothBoundedDomain Ω φ) {f g : KFun Ω}
    (hf : C1Regular Ω (ambient Ω f)) (hg : C1Regular Ω (ambient Ω g)) :
    C1Regular Ω (ambient Ω (f - g)) := by
  apply c1Regular_of_contDiffOn hΩ
  rw [pc_ambient_sub]
  exact hf.1.sub hg.1

/-- The first derivative of a difference is the difference of the first derivatives. -/
private lemma pc_deriv_sub (hΩ : IsSmoothBoundedDomain Ω φ) {f g : KFun Ω}
    (hf : C1Regular Ω (ambient Ω f)) (hg : C1Regular Ω (ambient Ω g))
    {x : E n} (hx : x ∈ closure Ω) :
    dWithin Ω (ambient Ω (f - g)) x =
      dWithin Ω (ambient Ω f) x - dWithin Ω (ambient Ω g) x := by
  rw [pc_ambient_sub]
  exact fderivWithin_sub (uniqueDiffOn_closure hΩ x hx)
    (hf.1.differentiableOn_one x hx) (hg.1.differentiableOn_one x hx)

/-- Each of the two first-jet components is bounded by the full first-jet norm. -/
private lemma pc_c1_components {f : KFun Ω}
    (hf : C1Regular Ω (ambient Ω f)) :
    ‖f‖ ≤ c1Norm Ω (ambient Ω f) ∧
      supNorm Ω (dWithin Ω (ambient Ω f)) ≤ c1Norm Ω (ambient Ω f) := by
  unfold c1Norm
  rw [(supNorm_ambient Ω f).2]
  exact ⟨le_add_of_nonneg_right (pc_sup_nonneg hf.2.2),
    le_add_of_nonneg_left (norm_nonneg _)⟩

/-- The within gradient represents the within derivative exactly, with no dimension factor. -/
private lemma pc_inner_grad (f : Scalar n) (x v : E n) :
    inner ℝ v (gradWithin Ω f x) = dWithin Ω f x v := by
  classical
  let L := dWithin Ω f x
  let u := (InnerProductSpace.toDual ℝ (E n)).symm L
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hb (i : Fin n) : inner ℝ (b i) u = L (b i) := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have he : gradWithin Ω f x = u := by
    unfold gradWithin
    calc
      _ = ∑ i : Fin n, L (b i) • b i := by
        simp only [L, b, EuclideanSpace.basisFun_apply, basisVector]
      _ = ∑ i : Fin n, inner ℝ (b i) u • b i := by simp only [hb]
      _ = u := b.sum_repr' u
  rw [he, real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

/-- The nonlinear forcing uses exactly the coefficient and first derivative budgets. -/
private lemma pc_forcing_bound (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (C : CoefficientBounds H P δ M)
    {f : KFun Ω} (hf : PositiveC1Slice f)
    (hband : InValueBand (δ / 2) (2 * M) f) :
    ‖nonlinearForcing H P f‖ ≤
      C.B0 * supNorm Ω (dWithin Ω (ambient Ω f)) + C.C0 := by
  obtain ⟨hB, hC, _, _⟩ := C.nonneg
  have hD := pc_sup_nonneg hf.1.2.2
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  have h := C.bounds f hband
  have hBf := (pc_point_sup h.1 x.2).trans h.2.2.1
  have hCf := (pc_point_sup h.2.1 x.2).trans h.2.2.2
  have hDf := pc_point_sup hf.1.2.2 x.2
  rw [nonlinearForcing_apply hn hΩ H P hf x, rawNonlinearForcing, pc_inner_grad]
  calc
    _ ≤ ‖dWithin Ω (ambient Ω f) x (driftValue H P f x)‖ +
        ‖reactionValue H P f x‖ := norm_add_le _ _
    _ ≤ _ := by
      have he := (dWithin Ω (ambient Ω f) x).le_opNorm (driftValue H P f x)
      have hh := he.trans (mul_le_mul hDf hBf (norm_nonneg _) hD)
      rw [mul_comm] at hh
      exact add_le_add hh hCf

/-- The forcing difference separates the derivative difference from the value difference. -/
private lemma pc_forcing_sub_bound (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (C : CoefficientBounds H P δ M)
    {f g : KFun Ω} (hf : PositiveC1Slice f) (hg : PositiveC1Slice g)
    (hfB : InValueBand (δ / 2) (2 * M) f) (hgB : InValueBand (δ / 2) (2 * M) g) :
    ‖nonlinearForcing H P f - nonlinearForcing H P g‖ ≤
      C.B0 * supNorm Ω (dWithin Ω (ambient Ω (f - g))) +
        (C.LB * ‖f - g‖) * supNorm Ω (dWithin Ω (ambient Ω g)) +
        C.LC * ‖f - g‖ := by
  obtain ⟨hB, _, hLB, hLC⟩ := C.nonneg
  have hr := pc_c1_sub hΩ hf.1 hg.1
  have hJ := pc_sup_nonneg hr.2.2
  have hG := pc_sup_nonneg hg.1.2.2
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  have hcf := C.bounds f hfB
  have hcg := C.bounds g hgB
  have hdiff := C.differences f g hfB hgB
  let Df := dWithin Ω (ambient Ω f) x
  let Dg := dWithin Ω (ambient Ω g) x
  let Bf := driftValue H P f x
  let Bg := driftValue H P g x
  let Rf := reactionValue H P f x
  let Rg := reactionValue H P g x
  have hBf : ‖Bf‖ ≤ C.B0 := (pc_point_sup hcf.1 x.2).trans hcf.2.2.1
  have hBd : ‖Bf - Bg‖ ≤ C.LB * ‖f - g‖ :=
    (pc_point_sub_sup hcf.1 hcg.1 x.2).trans hdiff.1
  have hRd : ‖Rf - Rg‖ ≤ C.LC * ‖f - g‖ :=
    (pc_point_sub_sup hcf.2.1 hcg.2.1 x.2).trans hdiff.2
  have hDg : ‖Dg‖ ≤ supNorm Ω (dWithin Ω (ambient Ω g)) :=
    pc_point_sup hg.1.2.2 x.2
  have hDd : ‖Df - Dg‖ ≤ supNorm Ω (dWithin Ω (ambient Ω (f - g))) := by
    change ‖dWithin Ω (ambient Ω f) x - dWithin Ω (ambient Ω g) x‖ ≤ _
    rw [← pc_deriv_sub hΩ hf.1 hg.1 x.2]
    exact pc_point_sup hr.2.2 x.2
  change ‖nonlinearForcing H P f x - nonlinearForcing H P g x‖ ≤ _
  rw [nonlinearForcing_apply hn hΩ H P hf x, nonlinearForcing_apply hn hΩ H P hg x]
  simp only [rawNonlinearForcing, pc_inner_grad]
  change ‖Df Bf + Rf - (Dg Bg + Rg)‖ ≤ _
  have he : Df Bf + Rf - (Dg Bg + Rg) =
      (Df - Dg) Bf + Dg (Bf - Bg) + (Rf - Rg) := by
    rw [ContinuousLinearMap.sub_apply, map_sub]
    ring
  rw [he]
  calc
    _ ≤ ‖(Df - Dg) Bf‖ + ‖Dg (Bf - Bg)‖ + ‖Rf - Rg‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ supNorm Ω (dWithin Ω (ambient Ω (f - g))) * C.B0 +
        supNorm Ω (dWithin Ω (ambient Ω g)) * (C.LB * ‖f - g‖) +
        C.LC * ‖f - g‖ :=
      add_le_add (add_le_add
        (((Df - Dg).le_opNorm Bf).trans (mul_le_mul hDd hBf (norm_nonneg _) hJ))
        ((Dg.le_opNorm (Bf - Bg)).trans (mul_le_mul hDg hBd (norm_nonneg _) hG))) hRd
    _ = _ := by ring

/-- Removing the positive square-root time weight gives the inverse-square-root profile. -/
private lemma pc_unweight {t x A : ℝ} (ht : 0 < t)
    (h : Real.sqrt t * x ≤ A) : x ≤ A * t ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.sqrt_pos.2 ht)).mpr (by simpa only [mul_comm] using h)

/-- The positive ball gives continuous forcing and the sharp weighted majorant. -/
private lemma pc_forcing_data (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : 0 < δ) (hδM : δ ≤ M) {CH : ℝ} (hCH : HeatGradientBound H CH)
    (C : CoefficientBounds H P δ M) {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c) (w : PositiveBall c f δ) :
    ContinuousOn (fun t => nonlinearForcing H P (weightedEval w.val t)) (Ioc 0 τ) ∧
      ∀ t ∈ Ioc 0 τ, ‖nonlinearForcing H P (weightedEval w.val t)‖ ≤
        (C.B0 * (CH * M + δ / 2)) * t ^ (-(1 / 2 : ℝ)) + C.C0 := by
  obtain ⟨hB, _, hLB, hLC⟩ := C.nonneg
  obtain ⟨hband, hgrad⟩ := positive_ball_bounds hΩ H hCH hδ hδM hτ hτ1 hf hc w
  have hreg := (weighted_regular hΩ w.val).2
  have hb (t : ℝ) (ht : t ∈ Ioc 0 τ) :
      InValueBand (δ / 2) (2 * M) (weightedEval w.val t) :=
    hband t ⟨ht.1.le, ht.2⟩
  have hslice (t : ℝ) (ht : t ∈ Ioc 0 τ) : PositiveC1Slice (weightedEval w.val t) :=
    ⟨hreg.1 t ht, fun x => (by linarith only [hδ] : 0 < δ / 2).trans_le
      ((hb t ht x).1)⟩
  constructor
  · intro t ht
    let G := supNorm Ω (dWithin Ω (ambient Ω (weightedEval w.val t)))
    let L := C.B0 + C.LB * G + C.LC
    have hG : 0 ≤ G := pc_sup_nonneg (hslice t ht).1.2.2
    have hlim : Tendsto (fun s => L *
        c1Norm Ω (ambient Ω (weightedEval w.val s - weightedEval w.val t)))
        (𝓝[Ioc 0 τ] t) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (hreg.2 t ht)
    change Tendsto (fun s => nonlinearForcing H P (weightedEval w.val s))
      (𝓝[Ioc 0 τ] t) (𝓝 (nonlinearForcing H P (weightedEval w.val t)))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hD := pc_c1_components (pc_c1_sub hΩ (hslice s hs).1 (hslice t ht).1)
    have hF := pc_forcing_sub_bound hn hΩ H P C (hslice s hs) (hslice t ht)
      (hb s hs) (hb t ht)
    refine hF.trans ?_
    calc
      _ ≤ C.B0 * c1Norm Ω (ambient Ω (weightedEval w.val s - weightedEval w.val t)) +
          (C.LB * c1Norm Ω (ambient Ω (weightedEval w.val s - weightedEval w.val t))) *
            G + C.LC * c1Norm Ω (ambient Ω (weightedEval w.val s - weightedEval w.val t)) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hD.2 hB)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD.1 hLB) hG))
          (mul_le_mul_of_nonneg_left hD.1 hLC)
      _ = _ := by dsimp only [L]; ring
  · intro t ht
    calc
      _ ≤ C.B0 * supNorm Ω (dWithin Ω (ambient Ω (weightedEval w.val t))) + C.C0 :=
        pc_forcing_bound hn hΩ H P C (hslice t ht) (hb t ht)
      _ ≤ C.B0 * ((CH * M + δ / 2) * t ^ (-(1 / 2 : ℝ))) + C.C0 :=
        add_le_add (mul_le_mul_of_nonneg_left (pc_unweight ht.1 (hgrad t ht)) hB)
          le_rfl
      _ = _ := by ring

/-- Evaluation of a graph element at an actual closed-interval time. -/
private lemma pc_eval (w : WeightedSpace Ω τ) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    weightedEval w t = w.val.1 ⟨t, ht⟩ := by
  classical
  rw [weightedEval, dif_pos ht]

/-- A continuous value path with continuous first jets and a bounded weighted derivative
has a representative in the concrete compatible Banach product. -/
private lemma pc_pack (hΩ : IsSmoothBoundedDomain Ω φ) (U : ℝ → KFun Ω)
    (hU : ContinuousOn U (Icc 0 τ))
    (hreg : C1TimeContinuous Ω (Ioc 0 τ) U) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ t ∈ Ioc 0 τ,
      Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (U t))) ≤ A) :
    ∃ w : WeightedSpace Ω τ, ∀ t ∈ Icc 0 τ, weightedEval w t = U t := by
  letI : CompactSpace (↥(Icc (0 : ℝ) τ)) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let V : BoundedContinuousFunction (↥(Icc (0 : ℝ) τ)) (KFun Ω) :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t => U t, continuousOn_iff_continuous_restrict.mp hU⟩
  let J : ↥(Ioc (0 : ℝ) τ) → KDerivative Ω := fun t =>
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => dWithin Ω (ambient Ω (U t)) x)
      (continuousOn_iff_continuous_restrict.mp
        ((hreg.1 t t.2).1.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl))
      (supNorm Ω (dWithin Ω (ambient Ω (U t))))
      (fun x => pc_point_sup (hreg.1 t t.2).2.2 x.2)
  have hJnorm (t : ↥(Ioc (0 : ℝ) τ)) :
      ‖J t‖ ≤ supNorm Ω (dWithin Ω (ambient Ω (U t))) :=
    (BoundedContinuousFunction.norm_le (pc_sup_nonneg (hreg.1 t t.2).2.2)).2
      (fun x => pc_point_sup (hreg.1 t t.2).2.2 x.2)
  have hJdist (s t : ↥(Ioc (0 : ℝ) τ)) :
      dist (J s) (J t) ≤ c1Norm Ω (ambient Ω (U s - U t)) := by
    have hr := pc_c1_sub hΩ (hreg.1 s s.2) (hreg.1 t t.2)
    have hnorm := pc_c1_components hr
    apply (BoundedContinuousFunction.dist_le ((norm_nonneg _).trans hnorm.1)).2
    intro x
    rw [dist_eq_norm]
    change ‖dWithin Ω (ambient Ω (U s)) x - dWithin Ω (ambient Ω (U t)) x‖ ≤ _
    rw [← pc_deriv_sub hΩ (hreg.1 s s.2) (hreg.1 t t.2) x.2]
    exact (pc_point_sup hr.2.2 x.2).trans hnorm.2
  have hJc : Continuous J := by
    rw [continuous_iff_continuousAt]
    intro t
    change Tendsto J (𝓝 t) (𝓝 (J t))
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hlim : Tendsto (fun s : ↥(Ioc (0 : ℝ) τ) =>
        c1Norm Ω (ambient Ω (U s - U t))) (𝓝 t) (𝓝 0) :=
      (tendsto_nhdsWithin_iff_subtype t.2 _ _).mp (hreg.2 t t.2)
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (Eventually.of_forall fun s => hJdist s t) hlim
  let G : ↥(Ioc (0 : ℝ) τ) → KDerivative Ω := fun t => Real.sqrt (t : ℝ) • J t
  have hGc : Continuous G := (Real.continuous_sqrt.comp continuous_subtype_val).smul hJc
  have hGn (t : ↥(Ioc (0 : ℝ) τ)) : ‖G t‖ ≤ A := by
    change ‖Real.sqrt (t : ℝ) • J t‖ ≤ A
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hJnorm t) (Real.sqrt_nonneg _)).trans
      (hbound t t.2)
  let p : WeightedRaw Ω τ :=
    (V, BoundedContinuousFunction.ofNormedAddCommGroup G hGc A hGn)
  have hp : WeightedCompatible Ω τ p := by
    intro t x
    change HasFDerivWithinAt (ambient Ω (U t))
      ((Real.sqrt (t : ℝ))⁻¹ •
        (Real.sqrt (t : ℝ) • dWithin Ω (ambient Ω (U t)) x)) (closure Ω) x
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 t.2.1).ne', one_smul]
    exact ((hreg.1 t t.2).1.differentiableOn_one x x.2).hasFDerivWithinAt
  refine ⟨⟨p, hp⟩, ?_⟩
  intro t ht
  rw [pc_eval _ ht]
  rfl

/-- Addition of compatible pairs represents addition of their value paths. -/
private lemma pc_weighted_add (w z : WeightedSpace Ω τ) :
    ∃ W : WeightedSpace Ω τ, ∀ t ∈ Icc 0 τ,
      weightedEval W t = weightedEval w t + weightedEval z t := by
  let p : WeightedRaw Ω τ := (w.val.1 + z.val.1, w.val.2 + z.val.2)
  have hp : WeightedCompatible Ω τ p := by
    intro t x
    let s : ↥(Icc (0 : ℝ) τ) := ⟨t, t.2.1.le, t.2.2⟩
    change HasFDerivWithinAt (ambient Ω (w.val.1 s + z.val.1 s))
      ((Real.sqrt (t : ℝ))⁻¹ • (w.val.2 t x + z.val.2 t x)) (closure Ω) x
    rw [pc_ambient_add, smul_add]
    exact (w.property t x).add (z.property t x)
  refine ⟨⟨p, hp⟩, ?_⟩
  intro t ht
  rw [pc_eval _ ht, pc_eval w ht, pc_eval z ht]
  rfl

/-- Conversely, bounds on values and weighted derivative differences bound the actual
product metric; this uses uniqueness of the within derivative in the compatible graph. -/
private lemma pc_distance_upper (hΩ : IsSmoothBoundedDomain Ω φ)
    (w z : WeightedSpace Ω τ) {K : ℝ} (hK : 0 ≤ K)
    (hv : ∀ t ∈ Icc 0 τ, ‖weightedEval w t - weightedEval z t‖ ≤ K)
    (hd : ∀ t ∈ Ioc 0 τ, Real.sqrt t *
      supNorm Ω (dWithin Ω (ambient Ω (weightedEval w t - weightedEval z t))) ≤ K) :
    dist w z ≤ K := by
  change dist w.val z.val ≤ K
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · apply (BoundedContinuousFunction.dist_le hK).2
    intro t
    rw [dist_eq_norm]
    simpa only [pc_eval w t.2, pc_eval z t.2] using hv t t.2
  · apply (BoundedContinuousFunction.dist_le hK).2
    intro t
    apply (BoundedContinuousFunction.dist_le hK).2
    intro x
    rw [dist_eq_norm]
    have hw := (weighted_regular hΩ w).2.1 t t.2
    have hz := (weighted_regular hΩ z).2.1 t t.2
    have hreg := pc_c1_sub hΩ hw hz
    have ht : (t : ℝ) ∈ Icc (0 : ℝ) τ := ⟨t.2.1.le, t.2.2⟩
    have hu := uniqueDiffOn_closure hΩ x x.2
    have hwt : dWithin Ω (ambient Ω (weightedEval w t)) x =
        (Real.sqrt (t : ℝ))⁻¹ • w.val.2 t x := by
      rw [pc_eval w ht]
      exact (w.property t x).fderivWithin hu
    have hzt : dWithin Ω (ambient Ω (weightedEval z t)) x =
        (Real.sqrt (t : ℝ))⁻¹ • z.val.2 t x := by
      rw [pc_eval z ht]
      exact (z.property t x).fderivWithin hu
    have hs : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.2 t.2.1).ne'
    have he : Real.sqrt (t : ℝ) •
        dWithin Ω (ambient Ω (weightedEval w t - weightedEval z t)) x =
          w.val.2 t x - z.val.2 t x := by
      rw [pc_deriv_sub hΩ hw hz x.2, hwt, hzt]
      simp only [smul_sub, smul_smul, mul_inv_cancel₀ hs, one_smul]
    change ‖w.val.2 t x - z.val.2 t x‖ ≤ K
    rw [← he, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (pc_point_sup hreg.2.2 x.2)
      (Real.sqrt_nonneg _)).trans (hd t t.2)

/-- The two Duhamel bounds imply a distance estimate for any two compatible
representatives whose difference is the Duhamel integral. -/
private lemma pc_duhamel_distance (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {CH A B : ℝ} (hCH : HeatGradientBound H CH) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {F : ℝ → KFun Ω} (hFc : ContinuousOn F (Ioc 0 τ))
    (hF : ∀ t ∈ Ioc 0 τ, ‖F t‖ ≤ A * t ^ (-(1 / 2 : ℝ)) + B)
    (w z : WeightedSpace Ω τ)
    (he : ∀ t ∈ Icc 0 τ, weightedEval w t - weightedEval z t = duhamelFrom H 0 F t) :
    dist w z ≤ (2 + Real.pi * CH) * A * Real.sqrt τ + (1 + 2 * CH) * B * τ := by
  have hCH0 := hCH.1
  have h := duhamel_weighted_bounds hn hΩ H hτ hτ1 hA hB hCH0 hCH.2 hFc hF
  let L := 2 * A * Real.sqrt τ + B * τ
  let R := Real.pi * CH * A * Real.sqrt τ + 2 * CH * B * τ
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hsum : (2 + Real.pi * CH) * A * Real.sqrt τ + (1 + 2 * CH) * B * τ =
      L + R := by dsimp [L, R]; ring
  rw [hsum]
  apply pc_distance_upper hΩ w z (add_nonneg hL hR)
  · intro t ht
    rw [he t ht]
    rcases eq_or_lt_of_le ht.1 with hz | hp
    · subst t
      simpa [duhamelFrom] using add_nonneg hL hR
    · calc
        _ ≤ 2 * A * Real.sqrt t + B * t := (h t ⟨hp, ht.2⟩).1
        _ ≤ L := add_le_add
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) (by positivity))
          (mul_le_mul_of_nonneg_left ht.2 hB)
        _ ≤ L + R := le_add_of_nonneg_right hR
  · intro t ht
    rw [he t ⟨ht.1.le, ht.2⟩]
    calc
      _ ≤ Real.pi * CH * A * Real.sqrt t + 2 * CH * B * t := (h t ht).2
      _ ≤ R := add_le_add
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) (by positivity))
        (mul_le_mul_of_nonneg_left ht.2 (by positivity))
      _ ≤ L + R := le_add_of_nonneg_left hL

/-- H04 makes the Picard formula an actual weighted trajectory on the positive ball. -/
theorem exists_picard_lift (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w : PositiveBall c f δ) :
    ∃ W : WeightedSpace Ω τ,
      ∀ t ∈ Icc 0 τ, weightedEval W t = picardValues H P f w.val t := by
  obtain ⟨CH, hCH⟩ := exists_heat_gradient_constant hn hΩ H
  obtain ⟨C⟩ := exists_coefficient_bounds hn hΩ H P hδ hδM
  let F : ℝ → KFun Ω := fun t => nonlinearForcing H P (weightedEval w.val t)
  let A := C.B0 * (CH * M + δ / 2)
  have hCH0 := hCH.1
  have hM : 0 ≤ M := hδ.le.trans hδM
  have hB := C.nonneg.1
  have hC := C.nonneg.2.1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨hFc, hF⟩ := pc_forcing_data hn hΩ H P hτ hτ1 hδ hδM hCH C hf hc w
  obtain ⟨_, hUc, _, hreg, _⟩ := duhamel_weighted_regular hn hΩ H hτ hτ1
    hA hC hFc hF
  have hbounds := duhamel_weighted_bounds hn hΩ H hτ hτ1 hA hC hCH0 hCH.2 hFc hF
  let K := Real.pi * CH * A * Real.sqrt τ + 2 * CH * C.C0 * τ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hk : ∀ t ∈ Ioc 0 τ, Real.sqrt t *
      supNorm Ω (dWithin Ω (ambient Ω (duhamelFrom H 0 F t))) ≤ K := by
    intro t ht
    exact (hbounds t ht).2.trans (add_le_add
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) (by positivity))
      (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
  obtain ⟨v, hv⟩ := pc_pack hΩ (duhamelFrom H 0 F) hUc hreg hK hk
  obtain ⟨W, hW⟩ := pc_weighted_add c v
  refine ⟨W, ?_⟩
  intro t ht
  rw [hW t ht, hc t ht, hv t ht]
  rfl

/-- The derivative-graph representative of the explicitly prescribed Picard formula. -/
noncomputable def picardLift (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w : PositiveBall c f δ) : WeightedSpace Ω τ :=
  Classical.choose (exists_picard_lift hn hΩ H P hτ hτ1 hδ hδM hf hc w)

/-- The selected lift has the exact displayed values at every closed-interval time. -/
theorem picardLift_values (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w : PositiveBall c f δ) :
    ∀ t ∈ Icc 0 τ,
      weightedEval (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w) t =
        picardValues H P f w.val t := by
  exact Classical.choose_spec (exists_picard_lift hn hΩ H P hτ hτ1 hδ hδM hf hc w)

/-- N06: the quantitative self-map estimate in the actual weighted metric. -/
theorem picard_self_map_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {CH : ℝ} (hCH : HeatGradientBound H CH)
    (C : CoefficientBounds H P δ M)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w : PositiveBall c f δ) :
    dist (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w) c ≤
      selfMapSize CH C τ := by
  obtain ⟨hFc, hF⟩ := pc_forcing_data hn hΩ H P hτ hτ1 hδ hδM hCH C hf hc w
  let F : ℝ → KFun Ω := fun t => nonlinearForcing H P (weightedEval w.val t)
  let A := C.B0 * (CH * M + δ / 2)
  have hB := C.nonneg.1
  have hC := C.nonneg.2.1
  have hCH0 := hCH.1
  have hM : 0 ≤ M := hδ.le.trans hδM
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have he : ∀ t ∈ Icc 0 τ,
      weightedEval (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w) t -
        weightedEval c t = duhamelFrom H 0 F t := by
    intro t ht
    rw [picardLift_values hn hΩ H P hτ hτ1 hδ hδM hf hc w t ht, hc t ht]
    change H.op t f + duhamelFrom H 0 F t - H.op t f = _
    abel
  simpa only [selfMapSize, A, mul_assoc] using
    (pc_duhamel_distance hn hΩ H hτ hτ1 hCH hA hC hFc hF _ _ he)

/-- N07: the quantitative difference estimate in the actual weighted metric. -/
theorem picard_difference_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {CH : ℝ} (hCH : HeatGradientBound H CH)
    (C : CoefficientBounds H P δ M)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w z : PositiveBall c f δ) :
    dist (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w)
      (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc z) ≤
        contractionSize CH C τ * dist w z := by
  obtain ⟨hB, hC, hLB, hLC⟩ := C.nonneg
  have hCH0 := hCH.1
  have hM : 0 ≤ M := hδ.le.trans hδM
  let J := CH * M + δ / 2
  let A := C.B0 + C.LB * J
  let D := dist w z
  let Fw : ℝ → KFun Ω := fun t => nonlinearForcing H P (weightedEval w.val t)
  let Fz : ℝ → KFun Ω := fun t => nonlinearForcing H P (weightedEval z.val t)
  let F : ℝ → KFun Ω := fun t => Fw t - Fz t
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := dist_nonneg
  have hAw : 0 ≤ C.B0 * J := mul_nonneg hB hJ
  obtain ⟨hwc, hwF⟩ := pc_forcing_data hn hΩ H P hτ hτ1 hδ hδM hCH C hf hc w
  obtain ⟨hzc, hzF⟩ := pc_forcing_data hn hΩ H P hτ hτ1 hδ hδM hCH C hf hc z
  have hFc : ContinuousOn F (Ioc 0 τ) := hwc.sub hzc
  obtain ⟨hwb, _⟩ := positive_ball_bounds hΩ H hCH hδ hδM hτ hτ1 hf hc w
  obtain ⟨hzb, hzg⟩ := positive_ball_bounds hΩ H hCH hδ hδM hτ hτ1 hf hc z
  have hwreg := (weighted_regular hΩ w.val).2.1
  have hzreg := (weighted_regular hΩ z.val).2.1
  obtain ⟨hval, hgrad⟩ := weighted_distance_estimates hΩ w.val z.val
  have hδ2 : 0 < δ / 2 := by linarith
  have hF : ∀ t ∈ Ioc 0 τ, ‖F t‖ ≤ (A * D) * t ^ (-(1 / 2 : ℝ)) + C.LC * D := by
    intro t ht
    have ht' : t ∈ Icc 0 τ := ⟨ht.1.le, ht.2⟩
    let u := weightedEval w.val t
    let v := weightedEval z.val t
    have hu : PositiveC1Slice u :=
      ⟨hwreg t ht, fun x => hδ2.trans_le (hwb t ht' x).1⟩
    have hv : PositiveC1Slice v :=
      ⟨hzreg t ht, fun x => hδ2.trans_le (hzb t ht' x).1⟩
    have hvd : ‖u - v‖ ≤ D := hval t ht'
    have hgd : supNorm Ω (dWithin Ω (ambient Ω (u - v))) ≤
        D * t ^ (-(1 / 2 : ℝ)) := pc_unweight ht.1 (hgrad t ht)
    have hgv : supNorm Ω (dWithin Ω (ambient Ω v)) ≤
        J * t ^ (-(1 / 2 : ℝ)) := pc_unweight ht.1 (hzg t ht)
    have hgv0 := pc_sup_nonneg hv.1.2.2
    change ‖nonlinearForcing H P u - nonlinearForcing H P v‖ ≤ _
    calc
      _ ≤ C.B0 * supNorm Ω (dWithin Ω (ambient Ω (u - v))) +
          (C.LB * ‖u - v‖) * supNorm Ω (dWithin Ω (ambient Ω v)) +
          C.LC * ‖u - v‖ :=
        pc_forcing_sub_bound hn hΩ H P C hu hv (hwb t ht') (hzb t ht')
      _ ≤ C.B0 * (D * t ^ (-(1 / 2 : ℝ))) +
          (C.LB * D) * (J * t ^ (-(1 / 2 : ℝ))) + C.LC * D :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hgd hB)
          (mul_le_mul (mul_le_mul_of_nonneg_left hvd hLB) hgv hgv0 (mul_nonneg hLB hD)))
          (mul_le_mul_of_nonneg_left hvd hLC)
      _ = _ := by dsimp only [A]; ring
  have hiw := (duhamel_weighted_regular hn hΩ H hτ hτ1 hAw hC hwc hwF).1
  have hiz := (duhamel_weighted_regular hn hΩ H hτ hτ1 hAw hC hzc hzF).1
  have he : ∀ t ∈ Icc 0 τ,
      weightedEval (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w) t -
        weightedEval (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc z) t =
          duhamelFrom H 0 F t := by
    intro t ht
    rw [picardLift_values hn hΩ H P hτ hτ1 hδ hδM hf hc w t ht,
      picardLift_values hn hΩ H P hτ hτ1 hδ hδM hf hc z t ht]
    change H.op t f + duhamelFrom H 0 Fw t -
      (H.op t f + duhamelFrom H 0 Fz t) = _
    calc
      _ = duhamelFrom H 0 Fw t - duhamelFrom H 0 Fz t := by abel
      _ = duhamelFrom H 0 F t := by
        rcases eq_or_lt_of_le ht.1 with hz | hp
        · subst t
          simp [duhamelFrom]
        · have ht' : t ∈ Ioc 0 τ := ⟨hp, ht.2⟩
          unfold duhamelFrom
          rw [← integral_sub (hiw t ht') (hiz t ht')]
          apply setIntegral_congr_fun measurableSet_Ioo
          intro s _
          change H.op (t - s) (Fw s) - H.op (t - s) (Fz s) =
            H.op (t - s) (Fw s - Fz s)
          rw [map_sub]
  calc
    _ ≤ (2 + Real.pi * CH) * (A * D) * Real.sqrt τ +
        (1 + 2 * CH) * (C.LC * D) * τ :=
      pc_duhamel_distance hn hΩ H hτ hτ1 hCH (mul_nonneg hA hD)
        (mul_nonneg hLC hD) hFc hF _ _ he
    _ = _ := by
      unfold contractionSize
      dsimp only [A, J, D]
      ring

/-- The small self-map bound places the prescribed Picard lift back in the ball. -/
theorem picardLift_mem (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {CH : ℝ} (hCH : HeatGradientBound H CH)
    (C : CoefficientBounds H P δ M) (hsmall : selfMapSize CH C τ ≤ δ / 2)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w : PositiveBall c f δ) :
    picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w ∈ positiveBall c f δ := by
  change weightedEval (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w) 0 = f ∧
    dist (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w) c ≤ δ / 2
  refine ⟨?_, (picard_self_map_bound hn hΩ H P hτ hτ1 hδ hδM hCH C hf hc w).trans
    hsmall⟩
  rw [picardLift_values hn hΩ H P hτ hτ1 hδ hδM hf hc w 0 ⟨le_rfl, hτ.le⟩]
  simp [picardValues, H.spec.zero]

/-- The genuine self-map of the complete positive ball. -/
noncomputable def picardMap (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {CH : ℝ} (hCH : HeatGradientBound H CH)
    (C : CoefficientBounds H P δ M) (hsmall : selfMapSize CH C τ ≤ δ / 2)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c) :
    PositiveBall c f δ → PositiveBall c f δ :=
  fun w =>
    ⟨picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w,
      picardLift_mem hn hΩ H P hτ hτ1 hδ hδM hCH C hsmall hf hc w⟩

/-- N07: the numerical smallness condition gives a Mathlib contraction. -/
theorem picard_contracting (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {CH : ℝ} (hCH : HeatGradientBound H CH)
    (C : CoefficientBounds H P δ M)
    (hsmall : selfMapSize CH C τ ≤ δ / 2)
    (hcontract : contractionSize CH C τ ≤ 1 / 2)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c) :
    ContractingWith (1 / 2 : ℝ≥0)
      (picardMap hn hΩ H P hτ hτ1 hδ hδM hCH C hsmall hf hc) := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro w z
  change dist (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w)
    (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc z) ≤
      ((1 / 2 : ℝ≥0) : ℝ) * dist w z
  have h := picard_difference_bound hn hΩ H P hτ hτ1 hδ hδM hCH C hf hc w z
  have hd : 0 ≤ dist w z := dist_nonneg
  have h' := h.trans (mul_le_mul_of_nonneg_right hcontract hd)
  norm_num at ⊢
  exact h'

/-- Two arbitrary positive mild paths with the same datum agree on a short
closed prefix. Their own weighted bounds, not membership in the Picard ball,
determine the contraction constant. -/
theorem mild_agree_short_prefix (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T S b : ℝ} {f : KFun Ω} {U W : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hW : IsMildSolution H P S f W)
    (hb : 0 < b) (hb1 : b ≤ 1) (hbT : b < T) (hbS : b < S)
    (hFcU : ContinuousOn (fun t => nonlinearForcing H P (U t)) (Ioc 0 b))
    (hFcW : ContinuousOn (fun t => nonlinearForcing H P (W t)) (Ioc 0 b)) :
    ∃ q : ℝ, 0 < q ∧ q ≤ b ∧ ∀ t ∈ Icc 0 q, U t = W t := by
  obtain ⟨δU, MU, hδU, hδMU, hbandU⟩ :=
    mild_prefix_band hΩ H P hU hb.le hbT
  obtain ⟨δW, MW, hδW, hδMW, hbandW⟩ :=
    mild_prefix_band hΩ H P hW hb.le hbS
  let d := min δU δW
  let m := max MU MW
  have hd : 0 < d := lt_min hδU hδW
  have hdm : d ≤ m := (min_le_left _ _).trans (hδMU.trans (le_max_left _ _))
  have hbU (t : ℝ) (ht : t ∈ Icc 0 b) : InValueBand (d / 2) (2 * m) (U t) := by
    intro x
    have hx := hbandU t ht x
    have h₁ : d ≤ δU := min_le_left _ _
    have h₂ : MU ≤ m := le_max_left _ _
    exact ⟨by linarith only [hd, h₁, hx.1],
      by linarith only [hd, hdm, h₂, hx.2]⟩
  have hbW (t : ℝ) (ht : t ∈ Icc 0 b) : InValueBand (d / 2) (2 * m) (W t) := by
    intro x
    have hx := hbandW t ht x
    have h₁ : d ≤ δW := min_le_right _ _
    have h₂ : MW ≤ m := le_max_right _ _
    exact ⟨by linarith only [hd, h₁, hx.1],
      by linarith only [hd, hdm, h₂, hx.2]⟩
  obtain ⟨C⟩ := exists_coefficient_bounds hn hΩ H P hd hdm
  obtain ⟨hB, _, hLB, hLC⟩ := C.nonneg
  obtain ⟨GU, hGU0, hGU⟩ := hU.weighted b hb hbT
  obtain ⟨GW, hGW0, hGW⟩ := hW.weighted b hb hbS
  obtain ⟨CH, hCH⟩ := exists_heat_gradient_constant hn hΩ H
  have hCH0 := hCH.1
  let A := C.B0 + C.LB * GW
  let K := (2 + Real.pi * CH) * A
  let L := (1 + 2 * CH) * C.LC
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let e := 1 / (4 * (K + 1))
  let g := 1 / (4 * (L + 1))
  have he : 0 < e := by dsimp [e]; positivity
  have hg : 0 < g := by dsimp [g]; positivity
  let q := min b (min (e ^ 2) g)
  have hq : 0 < q := lt_min hb (lt_min (by positivity : 0 < e ^ 2) hg)
  have hqb : q ≤ b := min_le_left _ _
  have hq1 : q ≤ 1 := hqb.trans hb1
  have hqT : q < T := hqb.trans_lt hbT
  have hqS : q < S := hqb.trans_lt hbS
  have hqe : q ≤ e ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hqg : q ≤ g := (min_le_right _ _).trans (min_le_right _ _)
  have hsq : Real.sqrt q ≤ e :=
    (Real.sqrt_le_sqrt hqe).trans_eq (Real.sqrt_sq he.le)
  have hsmallK : K * Real.sqrt q ≤ 1 / 4 :=
    pc_small_product hK (by norm_num : 0 ≤ (1 : ℝ)) (by norm_num : 0 < (4 : ℝ)) hsq
  have hsmallL : L * q ≤ 1 / 4 :=
    pc_small_product hL (by norm_num : 0 ≤ (1 : ℝ)) (by norm_num : 0 < (4 : ℝ)) hqg
  have hsmall : K * Real.sqrt q + L * q ≤ 1 / 2 := by
    linarith only [hsmallK, hsmallL]
  have hcc : Icc (0 : ℝ) q ⊆ Icc 0 b :=
    fun _ ht => ⟨ht.1, ht.2.trans hqb⟩
  have hoc : Ioc (0 : ℝ) q ⊆ Ioc 0 b :=
    fun _ ht => ⟨ht.1, ht.2.trans hqb⟩
  have hccT : Icc (0 : ℝ) q ⊆ Ico 0 T :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt hqT⟩
  have hccS : Icc (0 : ℝ) q ⊆ Ico 0 S :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt hqS⟩
  have hocT : Ioc (0 : ℝ) q ⊆ Ioo 0 T :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt hqT⟩
  have hocS : Ioc (0 : ℝ) q ⊆ Ioo 0 S :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt hqS⟩
  have hregU : C1TimeContinuous Ω (Ioc 0 q) U :=
    ⟨fun t ht => hU.c1 t (hocT ht),
      fun t ht => (hU.c1_continuous t (hocT ht)).mono_left (nhdsWithin_mono t hocT)⟩
  have hregW : C1TimeContinuous Ω (Ioc 0 q) W :=
    ⟨fun t ht => hW.c1 t (hocS ht),
      fun t ht => (hW.c1_continuous t (hocS ht)).mono_left (nhdsWithin_mono t hocS)⟩
  obtain ⟨u, hu⟩ := pc_pack hΩ U (hU.continuous.mono hccT) hregU hGU0
    (fun t ht => hGU t (hoc ht))
  obtain ⟨w, hw⟩ := pc_pack hΩ W (hW.continuous.mono hccS) hregW hGW0
    (fun t ht => hGW t (hoc ht))
  let D := dist u w
  have hD : 0 ≤ D := dist_nonneg
  obtain ⟨hval, hgrad⟩ := weighted_distance_estimates hΩ u w
  let Fu : ℝ → KFun Ω := fun t => nonlinearForcing H P (U t)
  let Fw : ℝ → KFun Ω := fun t => nonlinearForcing H P (W t)
  let F : ℝ → KFun Ω := fun t => Fu t - Fw t
  have hFuc : ContinuousOn Fu (Ioc 0 q) := hFcU.mono hoc
  have hFwc : ContinuousOn Fw (Ioc 0 q) := hFcW.mono hoc
  have hFc : ContinuousOn F (Ioc 0 q) := hFuc.sub hFwc
  have hF : ∀ t ∈ Ioc 0 q, ‖F t‖ ≤ (A * D) * t ^ (-(1 / 2 : ℝ)) + C.LC * D := by
    intro t ht
    have ht' : t ∈ Icc 0 q := ⟨ht.1.le, ht.2⟩
    have hsU : PositiveC1Slice (U t) :=
      ⟨hU.c1 t (hocT ht), hU.positive t (hccT ht')⟩
    have hsW : PositiveC1Slice (W t) :=
      ⟨hW.c1 t (hocS ht), hW.positive t (hccS ht')⟩
    have hvd := hval t ht'
    rw [hu t ht', hw t ht'] at hvd
    have hgd := hgrad t ht
    rw [hu t ht', hw t ht'] at hgd
    have hgd' := pc_unweight ht.1 hgd
    have hgw := pc_unweight ht.1 (hGW t (hoc ht))
    have hgw0 := pc_sup_nonneg hsW.1.2.2
    change ‖nonlinearForcing H P (U t) - nonlinearForcing H P (W t)‖ ≤ _
    calc
      _ ≤ C.B0 * supNorm Ω (dWithin Ω (ambient Ω (U t - W t))) +
          (C.LB * ‖U t - W t‖) * supNorm Ω (dWithin Ω (ambient Ω (W t))) +
          C.LC * ‖U t - W t‖ :=
        pc_forcing_sub_bound hn hΩ H P C hsU hsW (hbU t (hcc ht')) (hbW t (hcc ht'))
      _ ≤ C.B0 * (D * t ^ (-(1 / 2 : ℝ))) +
          (C.LB * D) * (GW * t ^ (-(1 / 2 : ℝ))) + C.LC * D :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hgd' hB)
          (mul_le_mul (mul_le_mul_of_nonneg_left hvd hLB) hgw hgw0
            (mul_nonneg hLB hD))) (mul_le_mul_of_nonneg_left hvd hLC)
      _ = _ := by dsimp only [A]; ring
  obtain ⟨AU, BU, hAU, hBU, hFu⟩ :=
    mild_prefix_forcing_bound hn hΩ H P hU hq hqT
  obtain ⟨AW, BW, hAW, hBW, hFw⟩ :=
    mild_prefix_forcing_bound hn hΩ H P hW hq hqS
  have hiu := (duhamel_weighted_regular hn hΩ H hq hq1 hAU hBU hFuc hFu).1
  have hiw := (duhamel_weighted_regular hn hΩ H hq hq1 hAW hBW hFwc hFw).1
  have heq : ∀ t ∈ Icc 0 q,
      weightedEval u t - weightedEval w t = duhamelFrom H 0 F t := by
    intro t ht
    rw [hu t ht, hw t ht]
    rcases eq_or_lt_of_le ht.1 with hz | hp
    · subst t
      rw [hU.initial, hW.initial, sub_self] <;> simp [duhamelFrom]
    · have ht' : t ∈ Ioc 0 q := ⟨hp, ht.2⟩
      have hUeq : U t = H.op t f + duhamelFrom H 0 Fu t := hU.mild t (hccT ht)
      have hWeq : W t = H.op t f + duhamelFrom H 0 Fw t := hW.mild t (hccS ht)
      rw [hUeq, hWeq]
      calc
        _ = duhamelFrom H 0 Fu t - duhamelFrom H 0 Fw t := by abel
        _ = duhamelFrom H 0 F t := by
          unfold duhamelFrom
          rw [← integral_sub (hiu t ht') (hiw t ht')]
          apply setIntegral_congr_fun measurableSet_Ioo
          intro s _
          change H.op (t - s) (Fu s) - H.op (t - s) (Fw s) =
            H.op (t - s) (Fu s - Fw s)
          rw [map_sub]
  have hle : D ≤ (K * Real.sqrt q + L * q) * D := by
    calc
      D ≤ (2 + Real.pi * CH) * (A * D) * Real.sqrt q +
          (1 + 2 * CH) * (C.LC * D) * q :=
        pc_duhamel_distance hn hΩ H hq hq1 hCH (mul_nonneg hA hD)
          (mul_nonneg hLC hD) hFc hF u w heq
      _ = _ := by dsimp only [K, L]; ring
  have hzero : D = 0 := by
    have h := hle.trans (mul_le_mul_of_nonneg_right hsmall hD)
    linarith only [h, hD]
  have huw : u = w := dist_eq_zero.mp hzero
  refine ⟨q, hq, hqb, ?_⟩
  intro t ht
  rw [← hu t ht, ← hw t ht, huw]

end

end ShenWork.HigherDim.Existence
