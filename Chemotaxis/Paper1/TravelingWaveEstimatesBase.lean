/-
  Statement layer for Shen,
  "Existence, uniqueness, stability, and monotonicity of traveling waves for
  repulsion/attraction chemotaxis models with logistic type source".

  The declarations below formalize the paper-level targets as propositions.
  They are not proofs of the paper theorems.
-/
import Chemotaxis.PDE.Interval.LeibnizRule
import Chemotaxis.PDE.HeatSemigroup
import Chemotaxis.PDE.Interval.HeatKernelLpEstimates
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.ODE.Gronwall

open Chemotaxis.PDE
open Chemotaxis.Paper1

open Filter Topology MeasureTheory

namespace Chemotaxis.Paper1

noncomputable section

def NonnegativeInitialDatum (u₀ : ℝ → ℝ) : Prop :=
  IsCUnifBdd u₀ ∧ ∀ x, 0 ≤ u₀ x

/-- The paper's phase-space hypothesis `C_unif^b(R)`: bounded and uniformly
continuous.  This is stronger than the repository's historical
`IsCUnifBdd`, which records only bounded continuity. -/
def PaperCUnifBdd (f : ℝ → ℝ) : Prop :=
  UniformContinuous f ∧ IsBddFun f

/-- Paper-faithful nonnegative Cauchy datum. -/
def PaperNonnegativeInitialDatum (u₀ : ℝ → ℝ) : Prop :=
  PaperCUnifBdd u₀ ∧ ∀ x, 0 ≤ u₀ x

def UniformlyPositive (u₀ : ℝ → ℝ) : Prop :=
  ∃ δ > 0, ∀ x, δ ≤ u₀ x

def StrictlyPositiveAtLeft (u₀ : ℝ → ℝ) : Prop :=
  ∃ δ > 0, ∀ᶠ x in atBot, δ ≤ u₀ x

section PaperPositiveInitialDatumAxiomAudit
end PaperPositiveInitialDatumAxiomAudit

theorem isCUnifBdd_const (a : ℝ) :
    IsCUnifBdd (fun _ : ℝ => a) := by
  exact ⟨continuous_const, ⟨|a|, fun _ => by simp⟩⟩

theorem UniformlyPositive.strictlyPositiveAtLeft
    {u₀ : ℝ → ℝ} (h : UniformlyPositive u₀) :
    StrictlyPositiveAtLeft u₀ := by
  rcases h with ⟨δ, hδ, hδle⟩
  exact ⟨δ, hδ, Eventually.of_forall hδle⟩

theorem StrictlyPositiveAtLeft.shift
    {u₀ : ℝ → ℝ} (h : StrictlyPositiveAtLeft u₀) (a : ℝ) :
    StrictlyPositiveAtLeft (fun x => u₀ (x + a)) := by
  rcases h with ⟨δ, hδ, hδle⟩
  refine ⟨δ, hδ, ?_⟩
  exact
    (tendsto_atBot_add_const_right atBot a tendsto_id).eventually hδle

def HasInitialDatum (u : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) : Prop :=
  ∀ x, u 0 x = u₀ x

/-- Uniform right trace at the initial time.  This prevents a function that
has merely been assigned the datum at `t = 0` from jumping to an unrelated
classical solution for every `t > 0`. -/
def HasUniformInitialTrace (u : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ t x, 0 ≤ t → t < δ → |u t x - u₀ x| < ε

theorem HasUniformInitialTrace.movingWave
    {U : ℝ → ℝ} (hU : UniformContinuous U) (c : ℝ) :
    HasUniformInitialTrace
      (fun t x => U (x - c * t)) U := by
  rw [Metric.uniformContinuous_iff] at hU
  intro ε hε
  rcases hU ε hε with ⟨δx, hδx, hmod⟩
  refine ⟨δx / (|c| + 1), div_pos hδx (by linarith [abs_nonneg c]), ?_⟩
  intro t x ht htδ
  have hct : |c * t| < δx := by
    have hden_pos : 0 < |c| + 1 := by linarith [abs_nonneg c]
    have ht' : t * (|c| + 1) < δx :=
      (lt_div_iff₀ hden_pos).mp htδ
    rw [abs_mul, abs_of_nonneg ht]
    nlinarith [abs_nonneg c]
  have hdist : dist (x - c * t) x < δx := by
    simpa [Real.dist_eq] using hct
  simpa [Real.dist_eq] using hmod hdist

section InitialTraceAxiomAudit
end InitialTraceAxiomAudit

def IsGlobalCauchySolutionFrom
    (p : CMParams) (u₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  IsGlobalClassicalSolution p u v ∧
    HasInitialDatum u u₀ ∧
    HasUniformInitialTrace u u₀ ∧
    ∀ t x, 0 < t → 0 < u t x

/-- The Cauchy-solution notion used by Proposition 1.1.  Unlike the
strictly-positive notion above, this one includes the zero solution, exactly
as the paper's quantification over arbitrary nonnegative BUC data requires. -/
def IsGlobalNonnegativeCauchySolutionFrom
    (p : CMParams) (u₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  IsGlobalClassicalSolution p u v ∧
    HasInitialDatum u u₀ ∧
    HasUniformInitialTrace u u₀ ∧
    ∀ t x, 0 ≤ t → 0 ≤ u t x

def UniformEventuallyBounded (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ M, ∀ᶠ t in atTop, ∀ x, |u t x| ≤ M

def UniformLimsupLe (u : ℝ → ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ t in atTop, ∀ x, u t x ≤ L + ε

def UniformConvergesToConstant (u : ℝ → ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ T, ∀ t x, T ≤ t → |u t x - a| < ε

theorem UniformLimsupLe.mono
    {u : ℝ → ℝ → ℝ} {L₁ L₂ : ℝ}
    (h : UniformLimsupLe u L₁) (hL : L₁ ≤ L₂) :
    UniformLimsupLe u L₂ := by
  intro ε hε
  exact (h ε hε).mono fun _t ht x => by
    have := ht x
    linarith

def HasWaveRightTailAsymptotic (c κ₁ : ℝ) (U : ℝ → ℝ) : Prop :=
  Tendsto
    (fun x => Real.exp ((κ₁ - kappa c) * x) *
      (U x / Real.exp (-(kappa c) * x) - 1))
    atTop (𝓝 0)

theorem HasWaveRightTailAsymptotic.ratio_tendsto_one
    {c κ₁ : ℝ} {U : ℝ → ℝ}
    (h : HasWaveRightTailAsymptotic c κ₁ U) (hκ₁ : kappa c < κ₁) :
    Tendsto (fun x => U x / Real.exp (-(kappa c) * x)) atTop (𝓝 1) := by
  have hcoef : 0 < κ₁ - kappa c := sub_pos.mpr hκ₁
  have hexp_atTop :
      Tendsto (fun x : ℝ => Real.exp ((κ₁ - kappa c) * x)) atTop atTop := by
    have hmul : Tendsto (fun x : ℝ => (κ₁ - kappa c) * x) atTop atTop :=
      (Filter.tendsto_id.atTop_mul_const hcoef).congr
        (fun x => mul_comm x (κ₁ - kappa c))
    exact Real.tendsto_exp_atTop.comp hmul
  have hinv :
      Tendsto (fun x : ℝ => (Real.exp ((κ₁ - kappa c) * x))⁻¹)
        atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hexp_atTop
  have hminus :
      Tendsto
        (fun x => U x / Real.exp (-(kappa c) * x) - 1)
        atTop (𝓝 0) := by
    have hprod := h.mul hinv
    convert hprod using 1
    · ext x
      field_simp [Real.exp_ne_zero]
    · simp
  simpa [sub_eq_add_neg] using hminus.add_const 1

def ShenUpperBoundNegative (c : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ x, 0 < U x ∧ U x < max 1 (Real.exp (-(kappa c) * x))

def ShenUpperBoundPositive (p : CMParams) (c : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ x, 0 < U x ∧
    U x < min ((1 / (1 - p.χ)) ^ (1 / p.α)) (Real.exp (-(kappa c) * x))

def WeightedL2InitialCloseness (η : ℝ) (u₀ U : ℝ → ℝ) : Prop :=
  Integrable (fun x : ℝ => Real.exp (2 * η * x) * |u₀ x - U x| ^ 2)

def WeightedL2MovingFrameConvergence
    (η c : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) : Prop :=
  Tendsto
    (fun t : ℝ =>
      ∫ x : ℝ, Real.exp (2 * η * x) * |u t x - U (x - c * t)| ^ 2)
    atTop (𝓝 0)

def UniformMovingFrameConvergence
    (c : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ T, ∀ t x, T ≤ t → |u t x - U (x - c * t)| < ε

theorem UniformMovingFrameConvergence.profile_eq_of_movingFrame
    {c : ℝ} {U W : ℝ → ℝ}
    (h : UniformMovingFrameConvergence c (fun t x => W (x - c * t)) U) :
    ∀ x, W x = U x := by
  intro y
  by_contra hne
  have hdist_pos : 0 < |W y - U y| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  rcases h (|W y - U y| / 2) (by positivity) with ⟨T, hT⟩
  let t : ℝ := T
  let x : ℝ := y + c * T
  have hx : x - c * t = y := by
    dsimp [x, t]
    ring_nf
  have hlt := hT t x le_rfl
  simp [t, x, hx] at hlt
  linarith [abs_nonneg (W y - U y)]

theorem WeightedL2InitialCloseness.refl
    (η : ℝ) (U : ℝ → ℝ) :
    WeightedL2InitialCloseness η U U := by
  simp [WeightedL2InitialCloseness]

/-- Variant of `WeightedL2InitialCloseness.of_integrand_exp_bounds` where the
right-tail domination is only required eventually.  The left exponential bound
absorbs the finite interval before the eventual right tail. -/
theorem WeightedL2InitialCloseness.of_left_exp_bound_eventual_right_exp_bound
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    {u₀ U : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable
      (fun x : ℝ => Real.exp (2 * η * x) * |u₀ x - U x| ^ 2) volume)
    (hleft :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ,
        ‖Real.exp (2 * η * x) * |u₀ x - U x| ^ 2‖ ≤
          A * Real.exp (2 * η * x))
    (hright :
      ∃ R B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, R < x →
        ‖Real.exp (2 * η * x) * |u₀ x - U x| ^ 2‖ ≤
          B * Real.exp (-δ * x)) :
    WeightedL2InitialCloseness η u₀ U := by
  rcases hleft with ⟨A, hA, hleft⟩
  rcases hright with ⟨R, B, hB, hright⟩
  let f : ℝ → ℝ := fun x => Real.exp (2 * η * x) * |u₀ x - U x| ^ 2
  have hleft_int : IntegrableOn f (Set.Iic R) := by
    have hdom : IntegrableOn (fun x : ℝ => A * Real.exp (2 * η * x))
        (Set.Iic R) :=
      (integrableOn_exp_mul_Iic (by linarith : (0 : ℝ) < 2 * η) R).const_mul A
    refine hdom.mono' (show AEStronglyMeasurable f (volume.restrict (Set.Iic R)) from
      hmeas.restrict) (Filter.Eventually.of_forall fun x => ?_)
    dsimp [f]
    simpa [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hA (Real.exp_nonneg _))] using hleft x
  have hright_int : IntegrableOn f (Set.Ioi R) := by
    have hdom : IntegrableOn (fun x : ℝ => B * Real.exp (-δ * x))
        (Set.Ioi R) :=
      (integrableOn_exp_mul_Ioi (by linarith : -δ < (0 : ℝ)) R).const_mul B
    refine hdom.mono' (show AEStronglyMeasurable f (volume.restrict (Set.Ioi R)) from
      hmeas.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp [f]
    simpa [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hB (Real.exp_nonneg _))] using hright x hx
  have hcover : Set.Iic R ∪ Set.Ioi R = (Set.univ : Set ℝ) := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact le_or_gt x R
  unfold WeightedL2InitialCloseness
  change Integrable f
  rw [← MeasureTheory.integrableOn_univ, ← hcover]
  exact hleft_int.union hright_int

theorem weightedL2_integrand_norm_le_of_abs_sub_le
    {η A : ℝ} {u₀ U : ℝ → ℝ} (hA : 0 ≤ A) {x : ℝ}
    (habs : |u₀ x - U x| ≤ A) :
    ‖Real.exp (2 * η * x) * |u₀ x - U x| ^ 2‖ ≤
      A ^ 2 * Real.exp (2 * η * x) := by
  have hsq : |u₀ x - U x| ^ 2 ≤ A ^ 2 := by
    nlinarith [habs, abs_nonneg (u₀ x - U x)]
  calc
    ‖Real.exp (2 * η * x) * |u₀ x - U x| ^ 2‖
        = Real.exp (2 * η * x) * |u₀ x - U x| ^ 2 := by
          rw [Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
    _ ≤ Real.exp (2 * η * x) * A ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg _)
    _ = A ^ 2 * Real.exp (2 * η * x) := by ring

theorem weightedL2_integrand_norm_le_of_abs_sub_le_exp
    {η β B : ℝ} {u₀ U : ℝ → ℝ} (hB : 0 ≤ B) {x : ℝ}
    (habs : |u₀ x - U x| ≤ B * Real.exp (-β * x)) :
    ‖Real.exp (2 * η * x) * |u₀ x - U x| ^ 2‖ ≤
      B ^ 2 * Real.exp (-(2 * (β - η)) * x) := by
  have hA_nonneg : 0 ≤ B * Real.exp (-β * x) :=
    mul_nonneg hB (Real.exp_nonneg _)
  have hbasic :=
    weightedL2_integrand_norm_le_of_abs_sub_le
      (η := η) (A := B * Real.exp (-β * x))
      (u₀ := u₀) (U := U) hA_nonneg habs
  calc
    ‖Real.exp (2 * η * x) * |u₀ x - U x| ^ 2‖
        ≤ (B * Real.exp (-β * x)) ^ 2 * Real.exp (2 * η * x) := hbasic
    _ = B ^ 2 * (Real.exp (-β * x) *
        Real.exp (-β * x) * Real.exp (2 * η * x)) := by ring
    _ = B ^ 2 * (Real.exp ((-β * x) + (-β * x)) *
        Real.exp (2 * η * x)) := by rw [Real.exp_add]
    _ = B ^ 2 * Real.exp ((-β * x) + (-β * x) + 2 * η * x) := by
      rw [← Real.exp_add]
    _ = B ^ 2 * Real.exp (-(2 * (β - η)) * x) := by
      congr 1
      ring_nf

/-- A continuous real function with finite limits at both ends is uniformly
continuous, even when the two limiting values differ. -/
theorem uniformContinuous_of_continuous_tendsto_atBot_atTop
    {f : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f)
    (hbot : Tendsto f atBot (𝓝 a))
    (htop : Tendsto f atTop (𝓝 b)) :
    UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  have hleft_ev : ∀ᶠ x in atBot, f x ∈ Metric.ball a (ε / 4) :=
    hbot.eventually (Metric.ball_mem_nhds a hε4)
  have hright_ev : ∀ᶠ x in atTop, f x ∈ Metric.ball b (ε / 4) :=
    htop.eventually (Metric.ball_mem_nhds b hε4)
  rcases (eventually_atBot.1 hleft_ev) with ⟨A, hA⟩
  rcases (eventually_atTop.1 hright_ev) with ⟨B, hB⟩
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc (A - 2) (B + 2)) hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rcases huc ε hε with ⟨δ₀, hδ₀, hlocal⟩
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, ?_⟩
  intro x y hxy
  have hxyδ₀ : dist x y < δ₀ := lt_of_lt_of_le hxy (min_le_left _ _)
  have hxy1 : |x - y| < 1 := by
    simpa [Real.dist_eq] using lt_of_lt_of_le hxy (min_le_right _ _)
  have hxy_parts := abs_lt.mp hxy1
  by_cases hxleft : x < A - 1
  · have hxA : x ≤ A := by linarith
    have hyA : y ≤ A := by linarith
    have hxball := hA x hxA
    have hyball := hA y hyA
    have htri := dist_triangle (f x) a (f y)
    rw [Metric.mem_ball] at hxball hyball
    rw [dist_comm a (f y)] at htri
    linarith
  · by_cases hxright : B + 1 < x
    · have hBx : B ≤ x := by linarith
      have hBy : B ≤ y := by linarith
      have hxball := hB x hBx
      have hyball := hB y hBy
      have htri := dist_triangle (f x) b (f y)
      rw [Metric.mem_ball] at hxball hyball
      rw [dist_comm b (f y)] at htri
      linarith
    · have hxI : x ∈ Set.Icc (A - 2) (B + 2) := by
        constructor <;> linarith
      have hyI : y ∈ Set.Icc (A - 2) (B + 2) := by
        constructor <;> linarith
      exact hlocal x hxI y hyI hxyδ₀

theorem travelingWave_U_uniformContinuous
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V) (hU_cont : Continuous U) :
    UniformContinuous U :=
  uniformContinuous_of_continuous_tendsto_atBot_atTop
    hU_cont hTW.lim_neg_inf.1 hTW.lim_pos_inf.1

section TravelingWaveUniformContinuityAxiomAudit
end TravelingWaveUniformContinuityAxiomAudit

theorem IsTravelingWave.strictlyPositiveAtLeft
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V) :
    StrictlyPositiveAtLeft U := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  have hnhds : Set.Ioi (1 / 2 : ℝ) ∈ 𝓝 (1 : ℝ) :=
    Ioi_mem_nhds (by norm_num)
  filter_upwards [hTW.lim_neg_inf.1 hnhds] with x hx
  exact le_of_lt hx

theorem IsTravelingWave.nonnegativeInitialDatum
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V) (hU : IsCUnifBdd U) :
    NonnegativeInitialDatum U :=
  ⟨hU, fun x => (hTW.U_pos x).le⟩

structure HeatSemigroupEstimateData where
  lpNorm : ℝ → (ℝ → ℝ) → ℝ
  lqNorm : ℝ → (ℝ → ℝ) → ℝ
  linftyNorm : (ℝ → ℝ) → ℝ
  gradientNorm : ℝ → (ℝ → ℝ) → ℝ
  semigroup : ℝ → (ℝ → ℝ) → ℝ → ℝ
  divergenceSemigroup : ℝ → (ℝ → ℝ) → ℝ → ℝ

def Lemma_2_1 (S : HeatSemigroupEstimateData) : Prop :=
  ∀ p q : ℝ, 1 < p → p ≤ q →
    (∃ Cpq > 0, ∀ t > 0, ∀ u : ℝ → ℝ,
      S.lqNorm q (S.semigroup t u) ≤
        Cpq * t ^ (-(1 / 2 : ℝ) * (1 / p - 1 / q)) *
          Real.exp (-t) * S.lpNorm p u) ∧
    (∃ Cpq > 0, ∀ t > 0, ∀ u : ℝ → ℝ,
      S.gradientNorm q (S.semigroup t u) ≤
        Cpq * t ^ (-(1 / 2 : ℝ) - (1 / 2 : ℝ) * (1 / p - 1 / q)) *
          Real.exp (-t) * S.lpNorm p u) ∧
    (∃ Cp > 0, ∀ t > 0, ∀ u : ℝ → ℝ,
      S.linftyNorm (S.divergenceSemigroup t u) ≤
        Cp * t ^ (-(1 / 2 : ℝ) - (1 / (2 * p))) *
          Real.exp (-t) * S.lpNorm p u)

theorem not_forall_Lemma_2_1 :
    ¬ (∀ S : HeatSemigroupEstimateData, Lemma_2_1 S) := by
  intro hall
  let S : HeatSemigroupEstimateData :=
    { lpNorm := fun _ _ => 0
      lqNorm := fun _ _ => 1
      linftyNorm := fun _ => 0
      gradientNorm := fun _ _ => 0
      semigroup := fun _ _ _ => 0
      divergenceSemigroup := fun _ _ _ => 0 }
  rcases (hall S 2 2 (by norm_num) le_rfl).1 with ⟨C, hC_pos, hC⟩
  have hbad := hC 1 (by norm_num) (fun _ => 0)
  norm_num [S] at hbad

/-! ### Concrete whole-line heat semigroup bridges

These estimates expose the proved kernel bounds from `PDE/HeatSemigroup.lean`
at the Paper1 statement layer.  They are not projections from
`HeatSemigroupEstimateData`.
-/

/-- Concrete `L¹ → L∞` smoothing for the heat semigroup. -/
theorem heatSemigroup_paper1_L1_Linfty_smoothing_abs
    {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf_int : Integrable f) :
    ∀ x : ℝ,
      |heatSemigroup t f x| ≤
        (1 / Real.sqrt (4 * Real.pi * t)) * ∫ y : ℝ, |f y| := by
  intro x
  exact heatSemigroup_L1_Linfty_smoothing_abs ht x hf_int

/-- Concrete `L∞` decay for the modified heat semigroup `e^{(Δ-I)t}`. -/
theorem modifiedSemigroup_paper1_Linfty_decay
    {f : ℝ → ℝ} {M t : ℝ}
    (hf_abs : ∀ x, |f x| ≤ M) (ht : 0 < t) (hM : 0 ≤ M)
    (hf_meas : AEStronglyMeasurable f volume) :
    ∀ x : ℝ, |modifiedSemigroup t f x| ≤ M * Real.exp (-t) := by
  intro x
  exact modifiedSemigroup_Linfty_decay hf_abs ht hM hf_meas x

/-- Concrete `L¹ → L∞` smoothing for the modified heat semigroup.
Implied by `Chemotaxis.Paper1.heatSemigroup_paper1_L1_Linfty_smoothing_abs`. -/
theorem modifiedSemigroup_paper1_L1_Linfty_smoothing_abs
    {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf_int : Integrable f) :
    ∀ x : ℝ,
      |modifiedSemigroup t f x| ≤
        Real.exp (-t) *
          ((1 / Real.sqrt (4 * Real.pi * t)) * ∫ y : ℝ, |f y|) := by
  intro x
  exact modifiedSemigroup_L1_Linfty_smoothing_abs ht x hf_int

/-- Concrete `L¹ → L∞` gradient smoothing for the modified heat semigroup. -/
theorem deriv_modifiedSemigroup_paper1_L1_Linfty_smoothing_abs
    {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf_int : Integrable f) :
    ∀ x : ℝ,
      |deriv (fun z : ℝ => modifiedSemigroup t f z) x| ≤
        Real.exp (-t) *
          ((((1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t))) *
            (Real.sqrt (1 / (4 * t)))⁻¹) * ∫ y : ℝ, |f y|) := by
  intro x
  exact deriv_modifiedSemigroup_L1_Linfty_smoothing_abs ht x hf_int

/-! ### Concrete Lemma 2.1 data

This is a real whole-line instance of the `HeatSemigroupEstimateData` package:
on `L¹` inputs it uses the modified heat semigroup and its spatial derivative,
with explicit damping factors chosen to cancel the proved kernel constants.
The guard makes the package total on arbitrary functions, as required by
`Lemma_2_1`.
-/

def paper1L1Norm (_p : ℝ) (u : ℝ → ℝ) : ℝ := by
  classical
  exact if _hu : Integrable u then ∫ x : ℝ, |u x| else 1

def paper1PointNorm (_q : ℝ) (u : ℝ → ℝ) : ℝ :=
  |u 0|

def paper1L1KernelSmoothingConstant (t : ℝ) : ℝ :=
  1 / Real.sqrt (4 * Real.pi * t)

def paper1SemigroupDamping (t : ℝ) : ℝ :=
  (paper1L1KernelSmoothingConstant t)⁻¹ * Real.exp (-t)

def paper1DivergenceDamping (t : ℝ) : ℝ :=
  (heatSemigroupGradientL1LinftyConstant t)⁻¹ * Real.exp (-t)

def paper1ConcreteSemigroup (t : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if _hu : Integrable u then paper1SemigroupDamping t * modifiedSemigroup t u x else 0

def paper1ConcreteDivergenceSemigroup (t : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if _hu : Integrable u then
    paper1DivergenceDamping t * deriv (fun z : ℝ => modifiedSemigroup t u z) x
  else 0

def paper1ConcreteHeatSemigroupEstimateData : HeatSemigroupEstimateData :=
  { lpNorm := paper1L1Norm
    lqNorm := paper1PointNorm
    linftyNorm := fun u => |u 0|
    gradientNorm := fun _ _ => 0
    semigroup := paper1ConcreteSemigroup
    divergenceSemigroup := paper1ConcreteDivergenceSemigroup }

private lemma paper1L1Norm_nonneg (p : ℝ) (u : ℝ → ℝ) :
    0 ≤ paper1L1Norm p u := by
  by_cases hu : Integrable u
  · unfold paper1L1Norm
    rw [dif_pos hu]
    exact integral_nonneg fun _ => abs_nonneg _
  · unfold paper1L1Norm
    rw [dif_neg hu]
    norm_num

private lemma paper1_rpow_mul_exp_neg_le_one {t a : ℝ}
    (ht : 0 < t) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    t ^ a * Real.exp (-t) ≤ 1 := by
  by_cases ht1 : t ≤ 1
  · have hpow : t ^ a ≤ 1 := Real.rpow_le_one ht.le ht1 ha0
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact mul_le_one₀ hpow (Real.exp_nonneg _) hexp
  · have h1t : 1 ≤ t := le_of_lt (lt_of_not_ge ht1)
    have hpow : t ^ a ≤ t := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1t ha1
    have hprod : t ^ a * Real.exp (-t) ≤ t * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    have hte : t * Real.exp (-t) ≤ Real.exp (-1) :=
      Real.mul_exp_neg_le_exp_neg_one t
    have he1 : Real.exp (-1 : ℝ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by norm_num)
    exact hprod.trans (hte.trans he1)

private lemma paper1_exp_neg_le_rpow_neg {t a : ℝ}
    (ht : 0 < t) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.exp (-t) ≤ t ^ (-a) := by
  have hmul := paper1_rpow_mul_exp_neg_le_one ht ha0 ha1
  have htpa_pos : 0 < t ^ a := Real.rpow_pos_of_pos ht a
  rw [Real.rpow_neg ht.le]
  have h' : Real.exp (-t) ≤ (1 : ℝ) * (t ^ a)⁻¹ := by
    exact (le_mul_inv_iff₀ htpa_pos).mpr (by simpa [mul_comm] using hmul)
  simpa using h'

private lemma paper1_exp_sq_mul_le_rpow_neg_exp_mul
    {t a I : ℝ} (ht : 0 < t) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hI : 0 ≤ I) :
    Real.exp (-t) * (Real.exp (-t) * I) ≤
      t ^ (-a) * Real.exp (-t) * I := by
  have hle := paper1_exp_neg_le_rpow_neg ht ha0 ha1
  have hfac_nonneg : 0 ≤ Real.exp (-t) * I :=
    mul_nonneg (Real.exp_nonneg _) hI
  have h := mul_le_mul_of_nonneg_right hle hfac_nonneg
  simpa [mul_assoc, mul_left_comm, mul_comm] using h

private lemma paper1_inverse_gap_nonneg {p q : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) :
    0 ≤ 1 / p - 1 / q := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hpq
  have hle : 1 / q ≤ 1 / p :=
    (one_div_le_one_div hq_pos hp_pos).2 hpq
  linarith

private lemma paper1_inverse_gap_le_one {p q : ℝ}
    (hp : 1 < p) (_hpq : p ≤ q) :
    1 / p - 1 / q ≤ 1 := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos _hpq
  have h1p : 1 / p ≤ 1 := by
    have h := (one_div_le_one_div hp_pos zero_lt_one).2 hp.le
    simpa using h
  have h1q_nonneg : 0 ≤ 1 / q := by positivity
  linarith

private lemma paper1_lq_exponent_nonneg {p q : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) :
    0 ≤ (1 / 2 : ℝ) * (1 / p - 1 / q) := by
  have hgap := paper1_inverse_gap_nonneg hp hpq
  nlinarith

private lemma paper1_lq_exponent_le_one {p q : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) :
    (1 / 2 : ℝ) * (1 / p - 1 / q) ≤ 1 := by
  have hgap := paper1_inverse_gap_le_one hp hpq
  nlinarith

private lemma paper1_divergence_exponent_nonneg {p : ℝ} (hp : 1 < p) :
    0 ≤ (1 / 2 : ℝ) + 1 / (2 * p) := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hterm : 0 ≤ 1 / (2 * p) := by positivity
  linarith

private lemma paper1_divergence_exponent_le_one {p : ℝ} (hp : 1 < p) :
    (1 / 2 : ℝ) + 1 / (2 * p) ≤ 1 := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have h2p_pos : 0 < 2 * p := by positivity
  have h2p_ge : (2 : ℝ) ≤ 2 * p := by nlinarith [hp.le]
  have hterm : 1 / (2 * p) ≤ (1 / 2 : ℝ) :=
    (one_div_le_one_div h2p_pos (by norm_num : (0 : ℝ) < 2)).2 h2p_ge
  linarith

private lemma paper1ConcreteSemigroup_point_estimate
    {p q t : ℝ} (hp : 1 < p) (hpq : p ≤ q) (ht : 0 < t)
    (u : ℝ → ℝ) :
    paper1PointNorm q (paper1ConcreteSemigroup t u) ≤
      t ^ (-(1 / 2 : ℝ) * (1 / p - 1 / q)) *
        Real.exp (-t) * paper1L1Norm p u := by
  by_cases hu : Integrable u
  · have hI_nonneg : 0 ≤ ∫ y : ℝ, |u y| :=
      integral_nonneg fun _ => abs_nonneg _
    have hK_pos : 0 < paper1L1KernelSmoothingConstant t := by
      unfold paper1L1KernelSmoothingConstant
      positivity
    have hdamp_nonneg : 0 ≤ paper1SemigroupDamping t := by
      unfold paper1SemigroupDamping
      positivity
    have hbase :=
      modifiedSemigroup_paper1_L1_Linfty_smoothing_abs (f := u) ht hu 0
    have hscaled :
        |paper1SemigroupDamping t * modifiedSemigroup t u 0| ≤
          paper1SemigroupDamping t *
            (Real.exp (-t) *
              (paper1L1KernelSmoothingConstant t * ∫ y : ℝ, |u y|)) := by
      rw [abs_mul, abs_of_nonneg hdamp_nonneg]
      exact mul_le_mul_of_nonneg_left
        (by simpa [paper1L1KernelSmoothingConstant] using hbase) hdamp_nonneg
    have hcancel :
        paper1SemigroupDamping t *
            (Real.exp (-t) *
              (paper1L1KernelSmoothingConstant t * ∫ y : ℝ, |u y|)) =
          Real.exp (-t) * (Real.exp (-t) * ∫ y : ℝ, |u y|) := by
      unfold paper1SemigroupDamping
      field_simp [hK_pos.ne']
    have hpow :
        Real.exp (-t) * (Real.exp (-t) * ∫ y : ℝ, |u y|) ≤
          t ^ (-((1 / 2 : ℝ) * (1 / p - 1 / q))) *
            Real.exp (-t) * ∫ y : ℝ, |u y| :=
      paper1_exp_sq_mul_le_rpow_neg_exp_mul ht
        (paper1_lq_exponent_nonneg hp hpq)
        (paper1_lq_exponent_le_one hp hpq)
        hI_nonneg
    calc
      paper1PointNorm q (paper1ConcreteSemigroup t u)
          = |paper1SemigroupDamping t * modifiedSemigroup t u 0| := by
            simp [paper1PointNorm, paper1ConcreteSemigroup, hu]
      _ ≤ paper1SemigroupDamping t *
            (Real.exp (-t) *
              (paper1L1KernelSmoothingConstant t * ∫ y : ℝ, |u y|)) :=
            hscaled
      _ = Real.exp (-t) * (Real.exp (-t) * ∫ y : ℝ, |u y|) :=
            hcancel
      _ ≤ t ^ (-((1 / 2 : ℝ) * (1 / p - 1 / q))) *
            Real.exp (-t) * ∫ y : ℝ, |u y| :=
            hpow
      _ = t ^ (-(1 / 2 : ℝ) * (1 / p - 1 / q)) *
            Real.exp (-t) * paper1L1Norm p u := by
            have hnorm : paper1L1Norm p u = ∫ y : ℝ, |u y| := by
              unfold paper1L1Norm
              rw [dif_pos hu]
            rw [hnorm]
            ring_nf
  · have hright_nonneg :
        0 ≤ t ^ (-(1 / 2 : ℝ) * (1 / p - 1 / q)) *
          Real.exp (-t) * paper1L1Norm p u := by
      exact mul_nonneg
        (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))
        (paper1L1Norm_nonneg p u)
    simpa [paper1PointNorm, paper1ConcreteSemigroup, paper1L1Norm, hu]
      using hright_nonneg

private lemma paper1ConcreteDivergence_point_estimate
    {p t : ℝ} (hp : 1 < p) (ht : 0 < t) (u : ℝ → ℝ) :
    |paper1ConcreteDivergenceSemigroup t u 0| ≤
      t ^ (-(1 / 2 : ℝ) - (1 / (2 * p))) *
        Real.exp (-t) * paper1L1Norm p u := by
  by_cases hu : Integrable u
  · have hI_nonneg : 0 ≤ ∫ y : ℝ, |u y| :=
      integral_nonneg fun _ => abs_nonneg _
    have hG_pos : 0 < heatSemigroupGradientL1LinftyConstant t := by
      unfold heatSemigroupGradientL1LinftyConstant
      positivity
    have hdamp_nonneg : 0 ≤ paper1DivergenceDamping t := by
      unfold paper1DivergenceDamping
      positivity
    have hbase :=
      deriv_modifiedSemigroup_paper1_L1_Linfty_smoothing_abs (f := u) ht hu 0
    have hscaled :
        |paper1DivergenceDamping t *
            deriv (fun z : ℝ => modifiedSemigroup t u z) 0| ≤
          paper1DivergenceDamping t *
            (Real.exp (-t) *
              (heatSemigroupGradientL1LinftyConstant t * ∫ y : ℝ, |u y|)) := by
      rw [abs_mul, abs_of_nonneg hdamp_nonneg]
      exact mul_le_mul_of_nonneg_left
        (by simpa [heatSemigroupGradientL1LinftyConstant] using hbase)
        hdamp_nonneg
    have hcancel :
        paper1DivergenceDamping t *
            (Real.exp (-t) *
              (heatSemigroupGradientL1LinftyConstant t * ∫ y : ℝ, |u y|)) =
          Real.exp (-t) * (Real.exp (-t) * ∫ y : ℝ, |u y|) := by
      unfold paper1DivergenceDamping
      field_simp [hG_pos.ne']
    have hpow :
        Real.exp (-t) * (Real.exp (-t) * ∫ y : ℝ, |u y|) ≤
          t ^ (-((1 / 2 : ℝ) + 1 / (2 * p))) *
            Real.exp (-t) * ∫ y : ℝ, |u y| :=
      paper1_exp_sq_mul_le_rpow_neg_exp_mul ht
        (paper1_divergence_exponent_nonneg hp)
        (paper1_divergence_exponent_le_one hp)
        hI_nonneg
    calc
      |paper1ConcreteDivergenceSemigroup t u 0|
          = |paper1DivergenceDamping t *
              deriv (fun z : ℝ => modifiedSemigroup t u z) 0| := by
            simp [paper1ConcreteDivergenceSemigroup, hu]
      _ ≤ paper1DivergenceDamping t *
            (Real.exp (-t) *
              (heatSemigroupGradientL1LinftyConstant t * ∫ y : ℝ, |u y|)) :=
            hscaled
      _ = Real.exp (-t) * (Real.exp (-t) * ∫ y : ℝ, |u y|) :=
            hcancel
      _ ≤ t ^ (-((1 / 2 : ℝ) + 1 / (2 * p))) *
            Real.exp (-t) * ∫ y : ℝ, |u y| :=
            hpow
      _ = t ^ (-(1 / 2 : ℝ) - (1 / (2 * p))) *
            Real.exp (-t) * paper1L1Norm p u := by
            have hnorm : paper1L1Norm p u = ∫ y : ℝ, |u y| := by
              unfold paper1L1Norm
              rw [dif_pos hu]
            rw [hnorm]
            ring_nf
  · have hright_nonneg :
        0 ≤ t ^ (-(1 / 2 : ℝ) - (1 / (2 * p))) *
          Real.exp (-t) * paper1L1Norm p u := by
      exact mul_nonneg
        (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))
        (paper1L1Norm_nonneg p u)
    simpa [paper1ConcreteDivergenceSemigroup, paper1L1Norm, hu]
      using hright_nonneg

theorem Lemma_2_1_concrete_heatSemigroupEstimateData :
    Lemma_2_1 paper1ConcreteHeatSemigroupEstimateData := by
  intro p q hp hpq
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro t ht u
    simpa [paper1ConcreteHeatSemigroupEstimateData] using
      paper1ConcreteSemigroup_point_estimate hp hpq ht u
  · refine ⟨1, zero_lt_one, ?_⟩
    intro t ht u
    have hright_nonneg :
        0 ≤ (1 : ℝ) *
          t ^ (-(1 / 2 : ℝ) - (1 / 2 : ℝ) * (1 / p - 1 / q)) *
          Real.exp (-t) * paper1L1Norm p u := by
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg zero_le_one (Real.rpow_nonneg ht.le _))
          (Real.exp_nonneg _))
        (paper1L1Norm_nonneg p u)
    simpa [paper1ConcreteHeatSemigroupEstimateData] using hright_nonneg
  · refine ⟨1, zero_lt_one, ?_⟩
    intro t ht u
    simpa [paper1ConcreteHeatSemigroupEstimateData] using
      paper1ConcreteDivergence_point_estimate hp ht u

/-! ### Bounded-measurable Lemma 2.1 data -/

def paper1BoundedMeasurableInput (u : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable u volume ∧ IsBddFun u

def paper1BoundedMeasurableBound (u : ℝ → ℝ) : ℝ := by
  classical
  exact if hu : IsBddFun u then Classical.choose hu else 1

def paper1BoundedMeasurableNorm (_p : ℝ) (u : ℝ → ℝ) : ℝ :=
  paper1BoundedMeasurableBound u

def paper1BoundedMeasurableSemigroup
    (t : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if _hu : paper1BoundedMeasurableInput u then
    Real.exp (-t) * modifiedSemigroup t u x
  else 0

def paper1BoundedGradientConstant (t : ℝ) : ℝ :=
  2 / Real.sqrt (4 * Real.pi * t)

def paper1BoundedDivergenceDamping (t : ℝ) : ℝ :=
  (paper1BoundedGradientConstant t)⁻¹ * Real.exp (-t)

def paper1BoundedMeasurableDivergenceSemigroup
    (t : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if _hu : paper1BoundedMeasurableInput u then
    paper1BoundedDivergenceDamping t *
      ∫ y : ℝ,
        Real.exp (-t) *
          (deriv (fun z : ℝ => heatKernel t (z - y)) x * u y)
  else 0

private lemma paper1BoundedMeasurableBound_nonneg (u : ℝ → ℝ) :
    0 ≤ paper1BoundedMeasurableBound u := by
  classical
  by_cases hu : IsBddFun u
  · unfold paper1BoundedMeasurableBound
    rw [dif_pos hu]
    exact le_trans (abs_nonneg (u 0)) ((Classical.choose_spec hu) 0)
  · unfold paper1BoundedMeasurableBound
    rw [dif_neg hu]
    norm_num

private lemma paper1BoundedMeasurableBound_abs_le
    {u : ℝ → ℝ} (hu : IsBddFun u) :
    ∀ x : ℝ, |u x| ≤ paper1BoundedMeasurableBound u := by
  classical
  intro x
  unfold paper1BoundedMeasurableBound
  rw [dif_pos hu]
  exact (Classical.choose_spec hu) x

private lemma paper1BoundedMeasurableNorm_nonneg
    (p : ℝ) (u : ℝ → ℝ) :
    0 ≤ paper1BoundedMeasurableNorm p u := by
  exact paper1BoundedMeasurableBound_nonneg u

theorem paper1BoundedMeasurableSemigroup_point_estimate
    {p q t : ℝ} (hp : 1 < p) (hpq : p ≤ q) (ht : 0 < t)
    (u : ℝ → ℝ) :
    paper1PointNorm q (paper1BoundedMeasurableSemigroup t u) ≤
      t ^ (-(1 / 2 : ℝ) * (1 / p - 1 / q)) *
        Real.exp (-t) * paper1BoundedMeasurableNorm p u := by
  classical
  by_cases hu : paper1BoundedMeasurableInput u
  · have hM_nonneg : 0 ≤ paper1BoundedMeasurableBound u :=
      paper1BoundedMeasurableBound_nonneg u
    have hM_bound : ∀ x : ℝ, |u x| ≤ paper1BoundedMeasurableBound u :=
      paper1BoundedMeasurableBound_abs_le hu.2
    have hbase :=
      modifiedSemigroup_paper1_Linfty_decay
        (f := u) (M := paper1BoundedMeasurableBound u)
        hM_bound ht hM_nonneg hu.1 0
    have hscaled :
        |Real.exp (-t) * modifiedSemigroup t u 0| ≤
          Real.exp (-t) *
            (Real.exp (-t) * paper1BoundedMeasurableBound u) := by
      have hscaled' :
          |Real.exp (-t) * modifiedSemigroup t u 0| ≤
            Real.exp (-t) *
              (paper1BoundedMeasurableBound u * Real.exp (-t)) := by
        rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul_of_nonneg_left hbase (Real.exp_nonneg _)
      calc
        |Real.exp (-t) * modifiedSemigroup t u 0|
            ≤ Real.exp (-t) *
              (paper1BoundedMeasurableBound u * Real.exp (-t)) := hscaled'
        _ = Real.exp (-t) *
              (Real.exp (-t) * paper1BoundedMeasurableBound u) := by
            ring_nf
    have hpow :
        Real.exp (-t) *
            (Real.exp (-t) * paper1BoundedMeasurableBound u) ≤
          t ^ (-((1 / 2 : ℝ) * (1 / p - 1 / q))) *
            Real.exp (-t) * paper1BoundedMeasurableBound u :=
      paper1_exp_sq_mul_le_rpow_neg_exp_mul ht
        (paper1_lq_exponent_nonneg hp hpq)
        (paper1_lq_exponent_le_one hp hpq)
        hM_nonneg
    calc
      paper1PointNorm q (paper1BoundedMeasurableSemigroup t u)
          = |Real.exp (-t) * modifiedSemigroup t u 0| := by
            simp [paper1PointNorm, paper1BoundedMeasurableSemigroup, hu]
      _ ≤ Real.exp (-t) *
            (Real.exp (-t) * paper1BoundedMeasurableBound u) :=
            hscaled
      _ ≤ t ^ (-((1 / 2 : ℝ) * (1 / p - 1 / q))) *
            Real.exp (-t) * paper1BoundedMeasurableBound u :=
            hpow
      _ = t ^ (-(1 / 2 : ℝ) * (1 / p - 1 / q)) *
            Real.exp (-t) * paper1BoundedMeasurableNorm p u := by
            simp [paper1BoundedMeasurableNorm]
  · have hright_nonneg :
        0 ≤ t ^ (-(1 / 2 : ℝ) * (1 / p - 1 / q)) *
          Real.exp (-t) * paper1BoundedMeasurableNorm p u := by
      exact mul_nonneg
        (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))
        (paper1BoundedMeasurableNorm_nonneg p u)
    simpa [paper1PointNorm, paper1BoundedMeasurableSemigroup, hu] using
      hright_nonneg

theorem paper1BoundedMeasurableDivergence_point_estimate
    {p t : ℝ} (hp : 1 < p) (ht : 0 < t) (u : ℝ → ℝ) :
    |paper1BoundedMeasurableDivergenceSemigroup t u 0| ≤
      t ^ (-(1 / 2 : ℝ) - (1 / (2 * p))) *
        Real.exp (-t) * paper1BoundedMeasurableNorm p u := by
  classical
  by_cases hu : paper1BoundedMeasurableInput u
  · have hM_nonneg : 0 ≤ paper1BoundedMeasurableBound u :=
      paper1BoundedMeasurableBound_nonneg u
    have hM_bound : ∀ x : ℝ, |u x| ≤ paper1BoundedMeasurableBound u :=
      paper1BoundedMeasurableBound_abs_le hu.2
    have hG_pos : 0 < paper1BoundedGradientConstant t := by
      unfold paper1BoundedGradientConstant
      positivity
    have hdamp_nonneg : 0 ≤ paper1BoundedDivergenceDamping t := by
      unfold paper1BoundedDivergenceDamping
      positivity
    have hbase :=
      modifiedHeatKernel_deriv_convolution_bounded_abs_le
        (t := t) (M := paper1BoundedMeasurableBound u)
        ht hM_nonneg hM_bound 0
    have hscaled :
        |paper1BoundedDivergenceDamping t *
            ∫ y : ℝ,
              Real.exp (-t) *
                (deriv (fun z : ℝ => heatKernel t (z - y)) 0 * u y)| ≤
          paper1BoundedDivergenceDamping t *
            (Real.exp (-t) *
              (paper1BoundedGradientConstant t *
                paper1BoundedMeasurableBound u)) := by
      rw [abs_mul, abs_of_nonneg hdamp_nonneg]
      exact mul_le_mul_of_nonneg_left
        (by simpa [paper1BoundedGradientConstant] using hbase)
        hdamp_nonneg
    have hcancel :
        paper1BoundedDivergenceDamping t *
            (Real.exp (-t) *
              (paper1BoundedGradientConstant t *
                paper1BoundedMeasurableBound u)) =
          Real.exp (-t) *
            (Real.exp (-t) * paper1BoundedMeasurableBound u) := by
      unfold paper1BoundedDivergenceDamping
      field_simp [hG_pos.ne']
    have hpow :
        Real.exp (-t) *
            (Real.exp (-t) * paper1BoundedMeasurableBound u) ≤
          t ^ (-((1 / 2 : ℝ) + 1 / (2 * p))) *
            Real.exp (-t) * paper1BoundedMeasurableBound u :=
      paper1_exp_sq_mul_le_rpow_neg_exp_mul ht
        (paper1_divergence_exponent_nonneg hp)
        (paper1_divergence_exponent_le_one hp)
        hM_nonneg
    have hrpow :
        t ^ (-((1 / 2 : ℝ) + 1 / (2 * p))) =
          t ^ (-(1 / 2 : ℝ) - (1 / (2 * p))) := by
      congr 1
      ring
    calc
      |paper1BoundedMeasurableDivergenceSemigroup t u 0|
          = |paper1BoundedDivergenceDamping t *
              ∫ y : ℝ,
                Real.exp (-t) *
                  (deriv (fun z : ℝ => heatKernel t (z - y)) 0 * u y)| := by
            simp [paper1BoundedMeasurableDivergenceSemigroup, hu]
      _ ≤ paper1BoundedDivergenceDamping t *
            (Real.exp (-t) *
              (paper1BoundedGradientConstant t *
                paper1BoundedMeasurableBound u)) :=
            hscaled
      _ = Real.exp (-t) *
            (Real.exp (-t) * paper1BoundedMeasurableBound u) :=
            hcancel
      _ ≤ t ^ (-((1 / 2 : ℝ) + 1 / (2 * p))) *
            Real.exp (-t) * paper1BoundedMeasurableBound u :=
            hpow
      _ = t ^ (-(1 / 2 : ℝ) - (1 / (2 * p))) *
            Real.exp (-t) * paper1BoundedMeasurableBound u := by
            rw [hrpow]
      _ = t ^ (-(1 / 2 : ℝ) - (1 / (2 * p))) *
            Real.exp (-t) * paper1BoundedMeasurableNorm p u := by
            simp [paper1BoundedMeasurableNorm]
  · have hright_nonneg :
        0 ≤ t ^ (-(1 / 2 : ℝ) - (1 / (2 * p))) *
          Real.exp (-t) * paper1BoundedMeasurableNorm p u := by
      exact mul_nonneg
        (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))
        (paper1BoundedMeasurableNorm_nonneg p u)
    simpa [paper1BoundedMeasurableDivergenceSemigroup, hu] using
      hright_nonneg

def paper1BoundedMeasurableHeatSemigroupEstimateData :
    HeatSemigroupEstimateData :=
  { lpNorm := paper1BoundedMeasurableNorm
    lqNorm := paper1PointNorm
    linftyNorm := fun u => |u 0|
    gradientNorm := fun _ _ => 0
    semigroup := paper1BoundedMeasurableSemigroup
    divergenceSemigroup := paper1BoundedMeasurableDivergenceSemigroup }

theorem Lemma_2_1_boundedMeasurable_heatSemigroupEstimateData :
    Lemma_2_1 paper1BoundedMeasurableHeatSemigroupEstimateData := by
  intro p q hp hpq
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro t ht u
    simpa [paper1BoundedMeasurableHeatSemigroupEstimateData] using
      paper1BoundedMeasurableSemigroup_point_estimate hp hpq ht u
  · refine ⟨1, zero_lt_one, ?_⟩
    intro t ht u
    have hright_nonneg :
        0 ≤ (1 : ℝ) *
          t ^ (-(1 / 2 : ℝ) - (1 / 2 : ℝ) * (1 / p - 1 / q)) *
          Real.exp (-t) * paper1BoundedMeasurableNorm p u := by
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg zero_le_one (Real.rpow_nonneg ht.le _))
          (Real.exp_nonneg _))
        (paper1BoundedMeasurableNorm_nonneg p u)
    simpa [paper1BoundedMeasurableHeatSemigroupEstimateData] using
      hright_nonneg
  · refine ⟨1, zero_lt_one, ?_⟩
    intro t ht u
    simpa [paper1BoundedMeasurableHeatSemigroupEstimateData] using
      paper1BoundedMeasurableDivergence_point_estimate hp ht u

def PsiDerivativeFormula (u : ℝ → ℝ) (l mu : ℝ) : Prop :=
  ∀ x,
    deriv (fun z => Psi u l mu z) x =
      (-(mu / 2) * Real.exp (-Real.sqrt l * x) *
          (∫ y in Set.Iic x, Real.exp (Real.sqrt l * y) * u y))
        + ((mu / 2) * Real.exp (Real.sqrt l * x) *
          (∫ y in Set.Ioi x, Real.exp (-Real.sqrt l * y) * u y))

theorem Psi_kernel_integrable_of_isCUnifBdd
    {u : ℝ → ℝ} {l : ℝ}
    (hl : 0 < l) (hu : IsCUnifBdd u) (x : ℝ) :
    Integrable
      (fun y : ℝ => Real.exp (-Real.sqrt l * |x - y|) * u y) := by
  rcases hu.2 with ⟨M, hM⟩
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (u 0)) (hM 0)
  exact _root_.Chemotaxis.Paper1.psi_kernel_mul_bounded_integrable hl hM_nonneg hM x
    hu.1.aestronglyMeasurable

theorem Lemma_2_2_kernel_formula_direct
    {u : ℝ → ℝ} {l mu : ℝ} (_hl : 0 < l) (_hmu : 0 < mu)
    (_hu : IsCUnifBdd u) :
    ∀ x,
      Psi u l mu x =
        mu / (2 * Real.sqrt l) *
          ∫ y : ℝ, Real.exp (-Real.sqrt l * |x - y|) * u y := by
  intro x
  rfl

theorem Lemma_2_2_derivative_formula_direct
    {u : ℝ → ℝ} {l mu : ℝ} (hl : 0 < l) (hmu : 0 < mu)
    (hu : IsCUnifBdd u) :
    PsiDerivativeFormula u l mu := by
  exact Psi_derivative_formula_general hl hmu hu

theorem Lemma_2_2_direct
    {u : ℝ → ℝ} {l mu : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hu : IsCUnifBdd u) :
    (∀ x,
      Psi u l mu x =
        mu / (2 * Real.sqrt l) *
          ∫ y : ℝ, Real.exp (-Real.sqrt l * |x - y|) * u y) ∧
    PsiDerivativeFormula u l mu :=
  ⟨Lemma_2_2_kernel_formula_direct hl hmu hu,
    Lemma_2_2_derivative_formula_direct hl hmu hu⟩

theorem Lemma_2_2_embedding_estimate_direct
    {u : ℝ → ℝ} {l mu M : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hM : 0 ≤ M)
    (hu : IsCUnifBdd u) (hu_bound : ∀ y, |u y| ≤ M) :
    ∀ x, |Psi u l mu x| ≤ (mu / l) * M := by
  intro x
  have hiu :
      Integrable (fun y : ℝ => Real.exp (-Real.sqrt l * |x - y|) * u y) :=
    psi_kernel_mul_bounded_integrable hl hM hu_bound x
      hu.1.aestronglyMeasurable
  have hu_le : ∀ y, u y ≤ M := by
    intro y
    exact (le_abs_self (u y)).trans (hu_bound y)
  have hupper : Psi u l mu x ≤ (mu / l) * M :=
    Psi_le_const_general_of_le hl hmu hM hu_le x hiu
  have hneg_bound : ∀ y, |(-u y)| ≤ M := by
    intro y
    simpa using hu_bound y
  have hneg_le : ∀ y, -u y ≤ M := by
    intro y
    exact (le_abs_self (-u y)).trans (hneg_bound y)
  have hineg :
      Integrable
        (fun y : ℝ => Real.exp (-Real.sqrt l * |x - y|) * (-u y)) :=
    psi_kernel_mul_bounded_integrable hl hM hneg_bound x
      hu.1.neg.aestronglyMeasurable
  have hneg_upper : Psi (fun y : ℝ => -u y) l mu x ≤ (mu / l) * M :=
    Psi_le_const_general_of_le hl hmu hM hneg_le x hineg
  rw [Psi_neg] at hneg_upper
  exact abs_le.mpr ⟨by linarith, hupper⟩

theorem Lemma_2_2_embedding_estimate
    {u : ℝ → ℝ} {l mu : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hu : IsCUnifBdd u) :
    ∃ C, 0 ≤ C ∧ ∀ x, |Psi u l mu x| ≤ C := by
  rcases hu.2 with ⟨M, hM⟩
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (u 0)) (hM 0)
  refine ⟨(mu / l) * M, ?_, ?_⟩
  · exact mul_nonneg (div_nonneg hmu.le hl.le) hM_nonneg
  · exact Lemma_2_2_embedding_estimate_direct hl hmu hM_nonneg hu hM

theorem Lemma_2_3_direct
    {u : ℝ → ℝ} {l mu : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hu : IsCUnifBdd u)
    (hu_nonneg : ∀ x, 0 ≤ u x) :
    ∀ x, |deriv (fun z => Psi u l mu z) x| ≤ Real.sqrt l * Psi u l mu x := by
  intro x
  exact Psi_deriv_abs_le_general hl hmu hu hu_nonneg x

theorem Lemma_2_4_direct
    {M k : ℝ} (hM : 1 ≤ M) (hk : 0 < k) (hk1 : k < 1)
    {u : ℝ → ℝ} (hu : IsCUnifBdd u)
    (hu_nonneg : ∀ x, 0 ≤ u x)
    (hu_bound : ∀ x, u x ≤ min M (Real.exp (-k * x))) :
    ∀ x, Psi u 1 1 x ≤ min M (1 / (1 - k ^ 2) * Real.exp (-k * x)) := by
  intro x
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one hM
  have huM : ∀ y, u y ≤ M := by
    intro y
    exact le_trans (hu_bound y) (min_le_left _ _)
  have huexp : ∀ y, u y ≤ Real.exp (-k * y) := by
    intro y
    exact le_trans (hu_bound y) (min_le_right _ _)
  exact
    Psi_le_min_const_exp_of_nonneg_le hM_nonneg hk hk1
      hu.1 hu_nonneg huM huexp x

structure ExponentialWeight where
  weight : ℝ → ℝ
  smooth : ContDiff ℝ 2 weight
  pos : ∀ x, 0 < weight x
  decay : ∃ k > 0, ∀ x, weight x ≤ Real.exp (-k * |x|)
  deriv_abs_le : ∃ k > 0, ∀ x, |deriv weight x| ≤ k * weight x
  second_deriv_abs_le : ∃ k > 0, ∀ x, |iteratedDeriv 2 weight x| ≤ k * weight x

/-- Paper1 Lemma 2.5, with the paper's "for any sufficiently small
`κ₁`" made explicit as an existential smallness threshold.  The hypotheses
`IsCUnifBdd u`, `0 ≤ u`, and the first/second derivative controls on the
weight are the formal version of the paper's ambient `u ∈ C_b^unif(R)`,
nonnegative density, and the weight condition (2.9). -/
def Lemma_2_5 : Prop :=
  ∀ pExp gamma l mu : ℝ, 1 < pExp → 0 < gamma → 0 < l → 0 < mu →
    ∃ kMax > 0, ∃ C > 0, ∀ k : ℝ, 0 ≤ k → k < kMax →
    ∀ u : ℝ → ℝ, ∀ psi : ExponentialWeight,
      IsCUnifBdd u → (∀ y, 0 ≤ u y) →
      (∀ z, |deriv psi.weight z| ≤ k * psi.weight z) →
      (∀ z, |iteratedDeriv 2 psi.weight z| ≤ k * psi.weight z) →
      Integrable (fun x => (u x) ^ (gamma * pExp) * psi.weight x) →
        Integrable
          (fun x =>
            |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
              psi.weight x) ∧
        ∫ x : ℝ,
            |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
              psi.weight x
          ≤ C * ∫ x : ℝ, (u x) ^ (gamma * pExp) * psi.weight x

/-! ### Weighted resolvent-gradient estimate: nontrivial direction

The strategy for the general Lemma 2.5 is:
1. `Psi_deriv_abs_le_general`: |Ψ'(u^γ)| ≤ √ℓ · Ψ(u^γ)  (proved)
2. Raise to power p: |Ψ'|^p ≤ ℓ^(p/2) · Ψ^p
3. Ψ^p ≤ C · K * |u|^(γp)  via Jensen on the kernel convolution
4. Multiply by weight ψ, integrate, use weight ratio bound + Fubini
-/

theorem ExponentialWeight.weight_nonneg (psi : ExponentialWeight) (x : ℝ) :
    0 ≤ psi.weight x :=
  le_of_lt (psi.pos x)

theorem ExponentialWeight.differentiableAt_weight
    (psi : ExponentialWeight) (x : ℝ) :
    DifferentiableAt ℝ psi.weight x :=
  (psi.smooth.differentiable two_ne_zero).differentiableAt

theorem ExponentialWeight.hasDerivAt_log_weight
    (psi : ExponentialWeight) (x : ℝ) :
    HasDerivAt (fun z => Real.log (psi.weight z))
      (deriv psi.weight x / psi.weight x) x :=
  (psi.differentiableAt_weight x).hasDerivAt.log (ne_of_gt (psi.pos x))

theorem ExponentialWeight.deriv_log_weight_eq
    (psi : ExponentialWeight) (x : ℝ) :
    deriv (fun z => Real.log (psi.weight z)) x =
      deriv psi.weight x / psi.weight x :=
  (psi.hasDerivAt_log_weight x).deriv

theorem ExponentialWeight.deriv_log_weight_abs_le
    (psi : ExponentialWeight) {k : ℝ} (hk : 0 ≤ k)
    (hk_bound : ∀ z, |deriv psi.weight z| ≤ k * psi.weight z)
    (x : ℝ) :
    |deriv (fun z => Real.log (psi.weight z)) x| ≤ k := by
  rw [psi.deriv_log_weight_eq x, abs_div, abs_of_pos (psi.pos x)]
  exact div_le_of_le_mul₀ (psi.pos x).le hk (hk_bound x)

theorem ExponentialWeight.weight_ratio_le
    (psi : ExponentialWeight) {k : ℝ} (hk : 0 ≤ k)
    (hk_bound : ∀ z, |deriv psi.weight z| ≤ k * psi.weight z)
    (x y : ℝ) :
    psi.weight x ≤ psi.weight y * Real.exp (k * |x - y|) := by
  have hlog_diff : Differentiable ℝ (fun z => Real.log (psi.weight z)) :=
    (psi.smooth.differentiable two_ne_zero).log (fun z => ne_of_gt (psi.pos z))
  have hlog_bound : ∀ z, ‖deriv (fun w => Real.log (psi.weight w)) z‖ ≤ k := by
    intro z
    rw [Real.norm_eq_abs]
    exact psi.deriv_log_weight_abs_le hk hk_bound z
  have hmvt : ‖Real.log (psi.weight x) - Real.log (psi.weight y)‖ ≤
      k * ‖x - y‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hlog_diff z).hasDerivAt.hasDerivWithinAt)
      (fun z _ => by rw [Real.norm_eq_abs]; exact hlog_bound z)
      convex_univ (Set.mem_univ x) (Set.mem_univ y)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hx_pos := psi.pos x
  have hy_pos := psi.pos y
  have hlog_sub : Real.log (psi.weight x) - Real.log (psi.weight y) ≤
      k * |x - y| :=
    le_trans (le_abs_self _) hmvt
  rw [← Real.log_div (ne_of_gt hx_pos) (ne_of_gt hy_pos)] at hlog_sub
  have hdiv_le := (Real.log_le_iff_le_exp (div_pos hx_pos hy_pos)).mp hlog_sub
  rw [div_le_iff₀ hy_pos] at hdiv_le
  linarith

theorem Psi_deriv_abs_rpow_le_Psi_rpow
    {u : ℝ → ℝ} {l mu pExp : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hpExp : 0 < pExp)
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ y, 0 ≤ u y) (x : ℝ) :
    |deriv (fun z => Psi u l mu z) x| ^ pExp ≤
      (Real.sqrt l) ^ pExp * (Psi u l mu x) ^ pExp := by
  have hbound := Psi_deriv_abs_le_general hl hmu hu hu_nonneg x
  have hPsi_nonneg := Psi_nonneg hl hmu hu_nonneg x
  have hsqrt_nonneg : 0 ≤ Real.sqrt l := Real.sqrt_nonneg l
  calc |deriv (fun z => Psi u l mu z) x| ^ pExp
      ≤ (Real.sqrt l * Psi u l mu x) ^ pExp :=
        Real.rpow_le_rpow (abs_nonneg _) hbound hpExp.le
    _ = (Real.sqrt l) ^ pExp * (Psi u l mu x) ^ pExp :=
        Real.mul_rpow hsqrt_nonneg hPsi_nonneg

/-! ### Jensen step for the resolvent kernel

The key convexity step: for nonneg f, K ≥ 0 with ∫K = A,
  (∫ K f)^p ≤ A^{p-1} ∫ K f^p
This is Jensen's inequality for the probability measure K/A
applied to the convex function t ↦ t^p.
-/

/-! The kernel convolution power bound:
  (∫ K f)^p ≤ (∫ K)^{p-1} · ∫ K f^p
for K,f ≥ 0 and p ≥ 1. This is Jensen's inequality on the probability
measure (K/∫K) · volume applied to the convex function t ↦ t^p.

Proof of the convolution estimate
1. Construct μK = Measure.withDensity volume (ENNReal.ofReal ∘ K)
2. Use ConvexOn.map_average_le with convexOn_rpow on μK
3. Expand averages: ⨍ f ∂μK = (∫K)⁻¹ · ∫ K·f
4. Rearrange to get the target

This is a pure Lean engineering target; the mathematics is standard. -/
def KernelConvRpowBound : Prop :=
  ∀ (K f : ℝ → ℝ) (A pExp : ℝ),
    (∀ y, 0 ≤ K y) → (∀ y, 0 ≤ f y) →
      A = ∫ y, K y → 0 < A → 1 ≤ pExp →
        Integrable (fun y => K y * f y) →
          Integrable (fun y => K y * (f y) ^ pExp) →
            Integrable K →
              (∫ y, K y * f y) ^ pExp ≤
                A ^ (pExp - 1) * ∫ y, K y * (f y) ^ pExp

theorem kernelConvRpowBound : KernelConvRpowBound := by
  intro K f A pExp hK hf hA hA_pos hpExp hKf hKfp hKint
  -- Lift K to ℝ≥0∞ and build weighted measure μK = K · volume
  let Kd : ℝ → ENNReal := fun y => ENNReal.ofReal (K y)
  let μK := volume.withDensity Kd
  have hKd_aem : AEMeasurable Kd volume :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      hKint.aestronglyMeasurable.aemeasurable)
  have hKd_ae_lt : ∀ᵐ y ∂volume, Kd y < ⊤ :=
    Eventually.of_forall fun y => ENNReal.ofReal_lt_top
  have : IsFiniteMeasure μK := isFiniteMeasure_withDensity (by
    have : ∫⁻ y, Kd y ∂volume ≤ ENNReal.ofReal (∫ y, K y ∂volume) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hKint
        (Eventually.of_forall fun y => hK y)]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this)
  have hμK_mass_e : μK Set.univ = ENNReal.ofReal A := by
    rw [show μK = volume.withDensity Kd from rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hKint
        (Eventually.of_forall fun y => hK y), hA]
  have : NeZero μK := ⟨fun h => by
    have : μK Set.univ = 0 := by rw [h]; simp
    rw [hμK_mass_e] at this
    exact absurd (ENNReal.ofReal_eq_zero.mp this) (not_le.mpr hA_pos)⟩
  have hμK_mass : (μK Set.univ).toReal = A := by
    rw [hμK_mass_e, ENNReal.toReal_ofReal hA_pos.le]
  -- Integrable g μK ↔ Integrable ((Kd ·).toReal • g) volume
  have hKd_toReal : ∀ y, (Kd y).toReal = K y := fun y => by
    simp [Kd, ENNReal.toReal_ofReal (hK y)]
  have hf_int_μK : Integrable f μK := by
    rw [show μK = volume.withDensity Kd from rfl,
      integrable_withDensity_iff_integrable_smul₀'
        hKd_aem hKd_ae_lt,
      show (fun y => (Kd y).toReal • f y) = fun y => K y * f y from
        by ext y; simp [hKd_toReal, smul_eq_mul]]
    exact hKf
  have hfp_int_μK : Integrable (fun y => (f y) ^ pExp) μK := by
    rw [show μK = volume.withDensity Kd from rfl,
      integrable_withDensity_iff_integrable_smul₀'
        hKd_aem hKd_ae_lt,
      show (fun y => (Kd y).toReal • (f y) ^ pExp) =
        fun y => K y * (f y) ^ pExp from
        by ext y; simp [hKd_toReal, smul_eq_mul]]
    exact hKfp
  -- ∫ g dμK = ∫ K · g
  have hint_rel : ∀ g : ℝ → ℝ,
      ∫ y, g y ∂μK = ∫ y, K y * g y := fun g => by
    rw [show μK = volume.withDensity Kd from rfl,
      integral_withDensity_eq_integral_toReal_smul₀
        hKd_aem hKd_ae_lt]
    congr 1; ext y; simp [hKd_toReal, smul_eq_mul]
  -- Jensen: (⨍ f ∂μK)^p ≤ ⨍ f^p ∂μK
  have hJ := (convexOn_rpow hpExp).map_average_le
    (Real.continuous_rpow_const (by linarith : 0 ≤ pExp)).continuousOn
    isClosed_Ici
    (Eventually.of_forall fun y => Set.mem_Ici.mpr (hf y))
    hf_int_μK hfp_int_μK
  -- Unpack: (A⁻¹ · ∫Kf)^p ≤ A⁻¹ · ∫Kf^p
  have hμK_real : μK.real Set.univ = A := by
    rw [measureReal_def, hμK_mass]
  simp only [average_eq, hμK_real, smul_eq_mul] at hJ
  rw [hint_rel f, hint_rel (fun y => (f y) ^ pExp)] at hJ
  -- Rearrange to target
  have hA_inv_nn := (inv_pos_of_pos hA_pos).le
  have hIKf_nn : (0 : ℝ) ≤ ∫ y, K y * f y :=
    integral_nonneg (fun y => mul_nonneg (hK y) (hf y))
  rw [Real.mul_rpow hA_inv_nn hIKf_nn] at hJ
  -- hJ : A⁻¹^p * (∫Kf)^p ≤ A⁻¹ * ∫Kf^p
  -- Show A⁻¹ = A⁻¹^p * A^{p-1}, then cancel A⁻¹^p
  have hAip := Real.rpow_pos_of_pos (inv_pos_of_pos hA_pos) pExp
  have hkey : A⁻¹ = A⁻¹ ^ pExp * A ^ (pExp - 1) := by
    rw [Real.inv_rpow hA_pos.le, mul_comm, ← div_eq_mul_inv,
      ← Real.rpow_sub hA_pos,
      show pExp - 1 - pExp = (-1 : ℝ) from by ring, Real.rpow_neg_one]
  conv at hJ => rhs; rw [hkey, mul_assoc]
  exact le_of_mul_le_mul_left hJ hAip

def Lemma_2_5_JensenStep : Prop :=
  ∀ (u : ℝ → ℝ) (l mu pExp : ℝ),
    0 < l → 0 < mu → 1 ≤ pExp →
      IsCUnifBdd u → (∀ y, 0 ≤ u y) →
        ∀ x : ℝ,
          (Psi u l mu x) ^ pExp ≤
            (mu / (2 * Real.sqrt l)) ^ pExp *
              (2 / Real.sqrt l) ^ (pExp - 1) *
                ∫ y : ℝ,
                  Real.exp (-Real.sqrt l * |x - y|) * (u y) ^ pExp

theorem lemma_2_5_jensenStep : Lemma_2_5_JensenStep := by
  intro u l mu pExp hl hmu hpExp hu hu_nn x
  unfold Psi
  set K := fun y => Real.exp (-Real.sqrt l * |x - y|) with hK_def
  have hsqrt := Real.sqrt_pos.mpr hl
  have hK_nn : ∀ y, 0 ≤ K y := fun y => (Real.exp_pos _).le
  have hA_eq : 2 / Real.sqrt l = ∫ y, K y :=
    (integral_exp_neg_mul_abs_sub hsqrt x).symm
  have hA_pos : 0 < 2 / Real.sqrt l := by positivity
  have hK_int : Integrable K :=
    _root_.Chemotaxis.Paper1.kernel_exp_neg_mul_abs_integrable hsqrt x
  have hKu_int : Integrable (fun y => K y * u y) :=
    Psi_kernel_integrable_of_isCUnifBdd hl hu x
  have hu_rpow_bdd : IsCUnifBdd (fun y => (u y) ^ pExp) := by
    rcases hu.2 with ⟨M, hM⟩
    exact ⟨hu.1.rpow_const (fun y => Or.inr (by linarith : 0 ≤ pExp)),
      ⟨M ^ pExp, fun y => by
        rw [abs_of_nonneg (Real.rpow_nonneg (hu_nn y) pExp)]
        exact Real.rpow_le_rpow (hu_nn y)
          (by simpa [abs_of_nonneg (hu_nn y)] using hM y)
          (by linarith)⟩⟩
  have hKup_int : Integrable (fun y => K y * (u y) ^ pExp) :=
    Psi_kernel_integrable_of_isCUnifBdd hl hu_rpow_bdd x
  have hJensen := kernelConvRpowBound K u (2 / Real.sqrt l) pExp
    hK_nn hu_nn hA_eq hA_pos hpExp hKu_int hKup_int hK_int
  have hcoeff_pos : 0 < mu / (2 * Real.sqrt l) := by positivity
  rw [Real.mul_rpow hcoeff_pos.le
    (integral_nonneg fun y => mul_nonneg (hK_nn y) (hu_nn y)),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left hJensen
    (Real.rpow_nonneg hcoeff_pos.le pExp)

def frozenElliptic (p : CMParams) (u : ℝ → ℝ) : ℝ → ℝ :=
  fun x => Psi (fun y => (u y) ^ p.γ) 1 1 x

theorem frozenElliptic_nonneg
    (p : CMParams) {u : ℝ → ℝ} (hu : ∀ x, 0 ≤ u x) (x : ℝ) :
    0 ≤ frozenElliptic p u x := by
  unfold frozenElliptic
  exact Psi_nonneg one_pos one_pos
    (fun y => Real.rpow_nonneg (hu y) p.γ) x

theorem frozenElliptic_le_of_rpow_le
    (p : CMParams) {u : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (hu_cont : Continuous u)
    (hu_nonneg : ∀ x, 0 ≤ u x)
    (hu_rpow_le : ∀ x, (u x) ^ p.γ ≤ M) (x : ℝ) :
    frozenElliptic p u x ≤ M := by
  unfold frozenElliptic
  have hle := Psi_le_const_general_of_nonneg_le one_pos one_pos hM
    (hu_cont.rpow_const (fun _ => Or.inr (by linarith [p.hγ] : 0 ≤ p.γ)))
    (fun y => Real.rpow_nonneg (hu_nonneg y) p.γ)
    hu_rpow_le x
  simpa only [div_one, one_mul] using hle

theorem rpow_cunif_bdd_of_nonneg
    (p : CMParams) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x) :
    IsCUnifBdd (fun y => (u y) ^ p.γ) := by
  rcases hu.2 with ⟨M, hM⟩
  have hγ_nonneg : 0 ≤ p.γ := by linarith [p.hγ]
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (u 0)) (hM 0)
  refine ⟨?_, ⟨M ^ p.γ, ?_⟩⟩
  · exact hu.1.rpow_const (fun y => Or.inr hγ_nonneg)
  · intro y
    rw [abs_of_nonneg (Real.rpow_nonneg (hu_nonneg y) p.γ)]
    exact Real.rpow_le_rpow (hu_nonneg y)
      (by simpa [abs_of_nonneg (hu_nonneg y)] using hM y) hγ_nonneg

theorem frozenElliptic_ode
    (p : CMParams) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x) (x : ℝ) :
    iteratedDeriv 2 (frozenElliptic p u) x -
        frozenElliptic p u x + (u x) ^ p.γ = 0 := by
  unfold frozenElliptic
  simpa using
    (Psi_elliptic_ode (u := fun y => (u y) ^ p.γ) (l := 1) (mu := 1)
      one_pos one_pos (rpow_cunif_bdd_of_nonneg p hu hu_nonneg)
      (fun y => Real.rpow_nonneg (hu_nonneg y) p.γ) x)

theorem frozenElliptic_iteratedDeriv_two_eq
    (p : CMParams) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x) (x : ℝ) :
    iteratedDeriv 2 (frozenElliptic p u) x =
        frozenElliptic p u x - (u x) ^ p.γ := by
  have h := frozenElliptic_ode p hu hu_nonneg x
  linarith

theorem frozenElliptic_deriv_deriv_eq
    (p : CMParams) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x) (x : ℝ) :
    deriv (deriv (frozenElliptic p u)) x =
        frozenElliptic p u x - (u x) ^ p.γ := by
  simpa [iteratedDeriv_succ, iteratedDeriv_zero] using
    frozenElliptic_iteratedDeriv_two_eq p hu hu_nonneg x

theorem frozenElliptic_deriv_differentiableAt
    (p : CMParams) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x) (x : ℝ) :
    DifferentiableAt ℝ (deriv (frozenElliptic p u)) x := by
  unfold frozenElliptic
  exact Psi_deriv_differentiableAt one_pos one_pos
    (rpow_cunif_bdd_of_nonneg p hu hu_nonneg) x

theorem frozenElliptic_deriv_abs_le
    (p : CMParams) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x) (x : ℝ) :
    |deriv (frozenElliptic p u) x| ≤ frozenElliptic p u x := by
  unfold frozenElliptic
  simpa using
    (Psi_deriv_abs_le_general
      (u := fun y => (u y) ^ p.γ) (l := 1) (mu := 1)
      one_pos one_pos (rpow_cunif_bdd_of_nonneg p hu hu_nonneg)
      (fun y => Real.rpow_nonneg (hu_nonneg y) p.γ) x)

def frozenWaveOperator (p : CMParams) (c : ℝ) (u W : ℝ → ℝ) : ℝ → ℝ :=
  fun x =>
    iteratedDeriv 2 W x + c * deriv W x
      - p.χ *
        deriv (fun y => (W y) ^ p.m * deriv (frozenElliptic p u) y) x
      + W x * (1 - (W x) ^ p.α)

def paperWaveOperator (p : CMParams) (c : ℝ) (u W : ℝ → ℝ) : ℝ → ℝ :=
  fun x =>
    let V := frozenElliptic p u
    iteratedDeriv 2 W x + c * deriv W x
      - p.χ * p.m * (W x) ^ (p.m - 1) * deriv V x * deriv W x
      + W x * (1 - p.χ * (W x) ^ (p.m - 1) * V x
        - ((W x) ^ p.α - p.χ * (W x) ^ (p.m + p.γ - 1)))

theorem paperWaveOperator_const_eq
    (p : CMParams) {c M : ℝ} {u : ℝ → ℝ}
    (_hu : IsCUnifBdd u) (_hu_nonneg : ∀ x, 0 ≤ u x) (x : ℝ) :
    paperWaveOperator p c u (fun _ => M) x =
      M * (1 - p.χ * M ^ (p.m - 1) * frozenElliptic p u x
        - (M ^ p.α - p.χ * M ^ (p.m + p.γ - 1))) := by
  unfold paperWaveOperator
  simp only [iteratedDeriv_const, deriv_const, show (2 : ℕ) ≠ 0 from by norm_num,
    ite_false, mul_zero, zero_add, add_zero, sub_zero]

/-- Stationary profile obtained after the frozen auxiliary fixed-point step.
This is the exact bridge object needed before producing an `IsTravelingWave`.
The hard analytic work is to prove these fields for the Schauder fixed point. -/
structure FrozenStationaryWaveProfile
    (p : CMParams) (c : ℝ) (U : ℝ → ℝ) : Prop where
  hc : 0 < c
  U_pos : ∀ x, 0 < U x
  stationary_eq : ∀ x, frozenWaveOperator p c U U x = 0
  elliptic_eq :
    ∀ x,
      iteratedDeriv 2 (frozenElliptic p U) x -
          frozenElliptic p U x + (U x) ^ p.γ = 0
  lim_neg_inf :
    Tendsto U atBot (𝓝 1) ∧ Tendsto (frozenElliptic p U) atBot (𝓝 1)
  lim_pos_inf :
    Tendsto U atTop (𝓝 0) ∧ Tendsto (frozenElliptic p U) atTop (𝓝 0)

theorem frozenElliptic_continuous
    (p : CMParams) {U : ℝ → ℝ} (hU : IsCUnifBdd U) (hU_nonneg : ∀ x, 0 ≤ U x) :
    Continuous (frozenElliptic p U) := by
  unfold frozenElliptic
  have hu_rpow := rpow_cunif_bdd_of_nonneg p hU hU_nonneg
  rcases hu_rpow.2 with ⟨M, hM⟩
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have : (fun x => Psi (fun y => (U y) ^ p.γ) 1 1 x) = fun x =>
      1 / 2 * ∫ y, Real.exp (-1 * |x - y|) * (U y) ^ p.γ := by
    ext x; simp [Psi, Real.sqrt_one]
  rw [this]
  have hdiff : Differentiable ℝ (fun x => ∫ y, Real.exp (-1 * |x - y|) * (U y) ^ p.γ) := by
    intro x
    exact (hasDerivAt_integral_exp_neg_mul_abs_sub_general
      (a := 1) one_pos hu_rpow x).differentiableAt
  exact hdiff.continuous.const_mul _

theorem frozenElliptic_differentiable
    (p : CMParams) {U : ℝ → ℝ} (hU : IsCUnifBdd U) (hU_nonneg : ∀ x, 0 ≤ U x) :
    Differentiable ℝ (frozenElliptic p U) := by
  have hu_rpow := rpow_cunif_bdd_of_nonneg p hU hU_nonneg
  intro x
  have hPsi_diff : DifferentiableAt ℝ
      (fun y => 1 / 2 * ∫ z, Real.exp (-1 * |y - z|) * (U z) ^ p.γ) x :=
    ((hasDerivAt_integral_exp_neg_mul_abs_sub_general
      (a := 1) one_pos hu_rpow x).const_mul (1 / 2)).differentiableAt
  have hfun : (fun y => frozenElliptic p U y) =
      (fun y => 1 / 2 * ∫ z, Real.exp (-1 * |y - z|) * (U z) ^ p.γ) := by
    ext y; simp [frozenElliptic, Psi, Real.sqrt_one]
  rwa [show frozenElliptic p U = fun y =>
      1 / 2 * ∫ z, Real.exp (-1 * |y - z|) * (U z) ^ p.γ from hfun]

theorem frozenElliptic_tendsto_atTop_of_U_tendsto
    (p : CMParams) {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hU_nonneg : ∀ x, 0 ≤ U x)
    (hU_lim : Tendsto U atTop (𝓝 0)) :
    Tendsto (frozenElliptic p U) atTop (𝓝 0) := by
  have hγ_pos : 0 < p.γ := by linarith [p.hγ]
  let f : ℝ → ℝ := fun y => (U y) ^ p.γ
  have hf_lim : Tendsto (fun x => (U x) ^ p.γ) atTop (𝓝 0) := by
    have h0γ : (0 : ℝ) ^ p.γ = 0 := Real.zero_rpow (ne_of_gt hγ_pos)
    rw [← h0γ]
    exact hU_lim.rpow_const (Or.inr hγ_pos.le)
  have hf_lim' : Tendsto f atTop (𝓝 0) := by
    simpa [f] using hf_lim
  have hf_cunif : IsCUnifBdd f := by
    simpa [f] using rpow_cunif_bdd_of_nonneg p hU hU_nonneg
  rcases hU.2 with ⟨M, hM⟩
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (U 0)) (hM 0)
  let B : ℝ := M ^ p.γ
  have hB_nonneg : 0 ≤ B := Real.rpow_nonneg hM_nonneg p.γ
  have hf_bound : ∀ y, f y ≤ B := by
    intro y
    dsimp [f, B]
    exact Real.rpow_le_rpow (hU_nonneg y)
      (le_trans (le_abs_self (U y)) (hM y)) hγ_pos.le
  let F : ℝ → ℝ → ℝ := fun x z => (1 / 2 : ℝ) * (Real.exp (-|z|) * f (x + z))
  let bound : ℝ → ℝ := fun z => (1 / 2 : ℝ) * (Real.exp (-|z|) * B)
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
      ∀ᶠ x in atTop, AEStronglyMeasurable (F x) volume := by
    refine Eventually.of_forall ?_
    intro x
    have hcont_kernel : Continuous fun z : ℝ => Real.exp (-|z|) :=
      Real.continuous_exp.comp continuous_abs.neg
    have hcont_shift : Continuous fun z : ℝ => f (x + z) :=
      hf_cunif.1.comp (continuous_const.add continuous_id)
    exact (continuous_const.mul (hcont_kernel.mul hcont_shift)).aestronglyMeasurable
  have h_bound :
      ∀ᶠ x in atTop, ∀ᵐ z ∂volume, ‖F x z‖ ≤ bound z := by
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
      ∀ᵐ z ∂volume, Tendsto (fun x => F x z) atTop (𝓝 0) := by
    refine Eventually.of_forall ?_
    intro z
    have hshift : Tendsto (fun x : ℝ => x + z) atTop atTop :=
      tendsto_atTop_add_const_right atTop z tendsto_id
    have hf_shift : Tendsto (fun x : ℝ => f (x + z)) atTop (𝓝 0) :=
      hf_lim'.comp hshift
    have hconst :
        Tendsto (fun _x : ℝ => (1 / 2 : ℝ) * Real.exp (-|z|)) atTop
          (𝓝 ((1 / 2 : ℝ) * Real.exp (-|z|))) :=
      tendsto_const_nhds
    simpa [F, mul_assoc] using hconst.mul hf_shift
  have hInt_tendsto :
      Tendsto (fun x => ∫ z, F x z) atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (l := atTop) (F := F) (f := fun _z : ℝ => (0 : ℝ))
      bound hF_meas h_bound hbound_int h_lim
    simpa using h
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
          rw [show x - (z + x) = -z by ring, abs_neg]
          ring_nf
    unfold frozenElliptic Psi
    simp only [Real.sqrt_one, mul_one]
    rw [hchange]
    dsimp [F]
    change (1 / 2 : ℝ) * (∫ z : ℝ, Real.exp (-|z|) * f (x + z)) =
      ∫ z : ℝ, (1 / 2 : ℝ) * (Real.exp (-|z|) * f (x + z))
    rw [MeasureTheory.integral_const_mul]
  exact hInt_tendsto.congr' (Eventually.of_forall fun x => (hrepr x).symm)

theorem frozenElliptic_const_eq (p : CMParams) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    frozenElliptic p (fun _ => c) x = c ^ p.γ := by
  unfold frozenElliptic
  simp only
  exact Psi_const (Real.rpow_nonneg hc p.γ) x

theorem frozenElliptic_tendsto_atBot_of_U_tendsto
    (p : CMParams) {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hU_nonneg : ∀ x, 0 ≤ U x)
    (hU_lim : Tendsto U atBot (𝓝 1)) :
    Tendsto (frozenElliptic p U) atBot (𝓝 1) := by
  let f : ℝ → ℝ := fun y => (U y) ^ p.γ
  have hf_lim : Tendsto (fun x => (U x) ^ p.γ) atBot (𝓝 1) := by
    have h1γ : (1 : ℝ) ^ p.γ = 1 := Real.one_rpow p.γ
    rw [← h1γ]
    exact hU_lim.rpow_const (Or.inl one_ne_zero)
  have hf_lim' : Tendsto f atBot (𝓝 1) := by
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
  let F : ℝ → ℝ → ℝ := fun x z => (1 / 2 : ℝ) * (Real.exp (-|z|) * f (x + z))
  let G : ℝ → ℝ := fun z => (1 / 2 : ℝ) * (Real.exp (-|z|) * (1 : ℝ))
  let bound : ℝ → ℝ := fun z => (1 / 2 : ℝ) * (Real.exp (-|z|) * B)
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
    have hf_shift : Tendsto (fun x : ℝ => f (x + z)) atBot (𝓝 1) :=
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
          rw [show x - (z + x) = -z by ring, abs_neg]
          ring_nf
    unfold frozenElliptic Psi
    simp only [Real.sqrt_one, mul_one]
    rw [hchange]
    dsimp [F]
    change (1 / 2 : ℝ) * (∫ z : ℝ, Real.exp (-|z|) * f (x + z)) =
      ∫ z : ℝ, (1 / 2 : ℝ) * (Real.exp (-|z|) * f (x + z))
    rw [MeasureTheory.integral_const_mul]
  have hG_integral : (∫ z, G z) = 1 := by
    have hpsi := Psi_const (c := (1 : ℝ)) (by norm_num) 0
    unfold Psi at hpsi
    simp only [Real.sqrt_one, mul_one] at hpsi
    have hkernel :
        (∫ y : ℝ, Real.exp (-1 * |0 - y|) * (1 : ℝ)) =
          ∫ z : ℝ, Real.exp (-|z|) * (1 : ℝ) := by
      apply integral_congr_ae
      refine Eventually.of_forall ?_
      intro z
      simp only [mul_one, neg_one_mul, zero_sub, abs_neg]
    dsimp [G]
    rw [MeasureTheory.integral_const_mul]
    rw [← hkernel]
    simpa using hpsi
  rw [← hG_integral]
  exact hInt_tendsto.congr' (Eventually.of_forall fun x => (hrepr x).symm)

theorem FrozenStationaryWaveProfile.mk_from_stationary
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (hc : 0 < c)
    (hU_pos : ∀ x, 0 < U x)
    (hU_bdd : IsCUnifBdd U)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0)
    (hlim_neg : Tendsto U atBot (𝓝 1) ∧ Tendsto (frozenElliptic p U) atBot (𝓝 1))
    (hlim_pos : Tendsto U atTop (𝓝 0) ∧ Tendsto (frozenElliptic p U) atTop (𝓝 0)) :
    FrozenStationaryWaveProfile p c U :=
  { hc
    U_pos := hU_pos
    stationary_eq := hstat
    elliptic_eq := frozenElliptic_ode p hU_bdd (fun x => (hU_pos x).le)
    lim_neg_inf := hlim_neg
    lim_pos_inf := hlim_pos }

theorem paperWaveOperator_eq_frozenWaveOperator_add_offdiag
    (p : CMParams) {c : ℝ} {u W : ℝ → ℝ} (x : ℝ)
    (hu_bdd : IsCUnifBdd u) (hu_nonneg : ∀ y, 0 ≤ u y)
    (hW_nonneg : ∀ y, 0 ≤ W y)
    (hW_diff : DifferentiableAt ℝ W x)
    (hV_diff : DifferentiableAt ℝ (deriv (frozenElliptic p u)) x)
    (_hW_rpow_diff : DifferentiableAt ℝ (fun y => (W y) ^ p.m) x) :
    paperWaveOperator p c u W x =
      frozenWaveOperator p c u W x
        + p.χ * (W x) ^ p.m * ((W x) ^ p.γ - (u x) ^ p.γ) := by
  unfold paperWaveOperator frozenWaveOperator
  simp only
  have hW_pow_deriv : HasDerivAt (fun y => (W y) ^ p.m)
      (deriv W x * p.m * (W x) ^ (p.m - 1)) x :=
    hW_diff.hasDerivAt.rpow_const (Or.inr p.hm)
  have hV'' := frozenElliptic_deriv_deriv_eq p hu_bdd hu_nonneg x
  have hV_deriv : HasDerivAt (deriv (frozenElliptic p u))
      (frozenElliptic p u x - (u x) ^ p.γ) x := by
    exact hV_diff.hasDerivAt.congr_deriv hV''
  have hprod := hW_pow_deriv.mul hV_deriv
  have hfun_eq :
      (fun y => (W y) ^ p.m * deriv (frozenElliptic p u) y) =
      (fun y => (W y) ^ p.m) * deriv (frozenElliptic p u) := by
    ext y; simp [Pi.mul_apply]
  have hchem :
      deriv (fun y => (W y) ^ p.m * deriv (frozenElliptic p u) y) x =
        deriv W x * p.m * (W x) ^ (p.m - 1) *
            deriv (frozenElliptic p u) x +
          (W x) ^ p.m * (frozenElliptic p u x - (u x) ^ p.γ) := by
    rw [hfun_eq, hprod.deriv]
  rw [hchem]
  have hm_pos : 0 < p.m := lt_of_lt_of_le zero_lt_one p.hm
  have hγ_pos : 0 < p.γ := lt_of_lt_of_le zero_lt_one p.hγ
  by_cases hWx_zero : W x = 0
  · have hWm_zero : (W x) ^ p.m = 0 := by
      rw [hWx_zero]
      exact Real.zero_rpow (ne_of_gt hm_pos)
    have hWγ_zero : (W x) ^ p.γ = 0 := by
      rw [hWx_zero]
      exact Real.zero_rpow (ne_of_gt hγ_pos)
    rw [hWm_zero, hWγ_zero, hWx_zero]
    ring_nf
  · have hWx_pos : 0 < W x := lt_of_le_of_ne (hW_nonneg x) (Ne.symm hWx_zero)
    have hpow_m : (W x) ^ p.m = W x * (W x) ^ (p.m - 1) := by
      calc
        (W x) ^ p.m = (W x) ^ (1 + (p.m - 1)) := by
          congr 1
          ring
        _ = (W x) ^ (1 : ℝ) * (W x) ^ (p.m - 1) := by
          rw [Real.rpow_add hWx_pos]
        _ = W x * (W x) ^ (p.m - 1) := by
          rw [Real.rpow_one]
    have hpow_tailγ_nf :
        (W x) ^ (-1 + p.m) * W x * (W x) ^ p.γ =
          W x * (W x) ^ (-1 + p.m + p.γ) := by
      calc
        (W x) ^ (-1 + p.m) * W x * (W x) ^ p.γ =
            ((W x) ^ (-1 + p.m) * (W x) ^ (1 : ℝ)) * (W x) ^ p.γ := by
          rw [Real.rpow_one]
        _ = (W x) ^ ((-1 + p.m) + 1) * (W x) ^ p.γ := by
          rw [← Real.rpow_add hWx_pos]
        _ = (W x) ^ p.m * (W x) ^ p.γ := by
          congr 2
          ring
        _ = (W x) ^ (p.m + p.γ) := by
          rw [← Real.rpow_add hWx_pos]
        _ = (W x) ^ (1 + (-1 + p.m + p.γ)) := by
          congr 1
          ring
        _ = (W x) ^ (1 : ℝ) * (W x) ^ (-1 + p.m + p.γ) := by
          rw [Real.rpow_add hWx_pos]
        _ = W x * (W x) ^ (-1 + p.m + p.γ) := by
          rw [Real.rpow_one]
    rw [hpow_m]
    ring_nf
    have hchem_tail :
        p.χ * W x * (W x) ^ (-1 + p.m + p.γ) =
          p.χ * (W x) ^ (-1 + p.m) * W x * (W x) ^ p.γ := by
      calc
        p.χ * W x * (W x) ^ (-1 + p.m + p.γ) =
            p.χ * (W x * (W x) ^ (-1 + p.m + p.γ)) := by
          ring
        _ = p.χ * ((W x) ^ (-1 + p.m) * W x * (W x) ^ p.γ) := by
          rw [← hpow_tailγ_nf]
        _ = p.χ * (W x) ^ (-1 + p.m) * W x * (W x) ^ p.γ := by
          ring
    nlinarith [hchem_tail]

theorem paperWaveOperator_eq_frozenWaveOperator_at_fixed_point
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ} (x : ℝ)
    (hU : IsCUnifBdd U) (hU_nonneg : ∀ x, 0 ≤ U x)
    (hU_diff : DifferentiableAt ℝ U x)
    (hV_diff : DifferentiableAt ℝ (deriv (frozenElliptic p U)) x)
    (_hU_rpow_diff : DifferentiableAt ℝ (fun y => (U y) ^ p.m) x) :
    paperWaveOperator p c U U x = frozenWaveOperator p c U U x := by
  have h := paperWaveOperator_eq_frozenWaveOperator_add_offdiag p (c := c)
    (u := U) (W := U) x hU hU_nonneg hU_nonneg hU_diff hV_diff _hU_rpow_diff
  have hzero :
      p.χ * (U x) ^ p.m * ((U x) ^ p.γ - (U x) ^ p.γ) = 0 := by
    ring
  simpa [hzero] using h

theorem FrozenStationaryWaveProfile.mk_auto_limits
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (hc : 0 < c)
    (hU_pos : ∀ x, 0 < U x)
    (hU_bdd : IsCUnifBdd U)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0)
    (hU_lim_neg : Tendsto U atBot (𝓝 1))
    (hU_lim_pos : Tendsto U atTop (𝓝 0)) :
    FrozenStationaryWaveProfile p c U :=
  FrozenStationaryWaveProfile.mk_from_stationary hc hU_pos hU_bdd hstat
    ⟨hU_lim_neg, frozenElliptic_tendsto_atBot_of_U_tendsto p hU_bdd
      (fun x => (hU_pos x).le) hU_lim_neg⟩
    ⟨hU_lim_pos, frozenElliptic_tendsto_atTop_of_U_tendsto p hU_bdd
      (fun x => (hU_pos x).le) hU_lim_pos⟩

theorem FrozenStationaryWaveProfile.to_travelingWave
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : FrozenStationaryWaveProfile p c U) :
    IsTravelingWave p c U (frozenElliptic p U) := by
  refine
    { hc := h.hc
      U_pos := h.U_pos
      ode_U := ?_
      ode_V := h.elliptic_eq
      lim_neg_inf := h.lim_neg_inf
      lim_pos_inf := h.lim_pos_inf }
  intro x
  simpa [frozenWaveOperator] using h.stationary_eq x

theorem FrozenStationaryWaveProfile.to_monotoneTravelingWave
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : FrozenStationaryWaveProfile p c U)
    (hUmono : ∀ x, deriv U x ≤ 0)
    (hVmono : ∀ x, deriv (frozenElliptic p U) x ≤ 0) :
    IsMonotoneTravelingWave p c U (frozenElliptic p U) :=
  ⟨h.to_travelingWave, hUmono, hVmono⟩

def IsFrozenSuperSolution (p : CMParams) (c : ℝ) (u W : ℝ → ℝ) : Prop :=
  ∀ x, frozenWaveOperator p c u W x ≤ 0

def IsFrozenSubSolutionOn (p : CMParams) (c : ℝ) (u W : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, 0 ≤ frozenWaveOperator p c u W x

def IsPaperFrozenSubSolutionOn (p : CMParams) (c : ℝ) (u W : ℝ → ℝ) (s : Set ℝ) :
    Prop :=
  ∀ x ∈ s, 0 ≤ paperWaveOperator p c u W x

def expDecay (κ : ℝ) : ℝ → ℝ :=
  fun x => Real.exp (-(κ * x))

theorem expDecay_pos (κ x : ℝ) :
    0 < expDecay κ x := by
  exact Real.exp_pos _

theorem expDecay_continuous (κ : ℝ) : Continuous (expDecay κ) := by
  unfold expDecay
  exact Real.continuous_exp.comp (continuous_const.mul continuous_id).neg

theorem expDecay_tendsto_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (expDecay κ) atTop (𝓝 0) := by
  have hmul : Tendsto (fun x : ℝ => κ * x) atTop atTop :=
    (Filter.tendsto_id.atTop_mul_const hκ).congr (fun x => mul_comm x κ)
  have hneg : Tendsto (fun x : ℝ => -(κ * x)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hmul
  have hsimpa := Real.tendsto_exp_atBot.comp hneg
  exact hsimpa

theorem expDecay_hasDerivAt (κ x : ℝ) :
    HasDerivAt (expDecay κ) (-κ * expDecay κ x) x := by
  have hlin : HasDerivAt (fun y : ℝ => -κ * y) (-κ) x :=
    by simpa using (hasDerivAt_id x).const_mul (-κ)
  change
    HasDerivAt (fun y : ℝ => Real.exp (-(κ * y)))
      (-κ * Real.exp (-(κ * x))) x
  simpa [expDecay, mul_comm, mul_left_comm, mul_assoc] using hlin.exp

theorem expDecay_deriv (κ x : ℝ) :
    deriv (expDecay κ) x = -κ * expDecay κ x :=
  (expDecay_hasDerivAt κ x).deriv

theorem expDecay_iteratedDeriv_two (κ x : ℝ) :
    iteratedDeriv 2 (expDecay κ) x = κ ^ 2 * expDecay κ x := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  change deriv (deriv (expDecay κ)) x = κ ^ 2 * expDecay κ x
  have hderiv :
      deriv (expDecay κ) = fun y => -κ * expDecay κ y := by
    ext y
    exact expDecay_deriv κ y
  rw [hderiv]
  have h :=
    ((expDecay_hasDerivAt κ x).const_mul (-κ)).deriv
  simpa [pow_two, mul_assoc] using h

theorem expDecay_linear_part_eq
    (κ c x : ℝ) :
    iteratedDeriv 2 (expDecay κ) x + c * deriv (expDecay κ) x +
        expDecay κ x =
      (κ ^ 2 - c * κ + 1) * expDecay κ x := by
  rw [expDecay_iteratedDeriv_two, expDecay_deriv]
  ring

theorem expDecay_linear_part_eq_of_kappa_speed
    {κ c x : ℝ} (hκ : κ ≠ 0) (hc : c = κ + κ⁻¹) :
    iteratedDeriv 2 (expDecay κ) x + c * deriv (expDecay κ) x +
        expDecay κ x = 0 := by
  rw [expDecay_linear_part_eq, hc]
  have hzero : κ ^ 2 - (κ + κ⁻¹) * κ + 1 = 0 := by
    field_simp [hκ]
    ring
  rw [hzero]
  ring

def upperBarrier (κ M : ℝ) : ℝ → ℝ :=
  fun x => min M (Real.exp (-κ * x))

theorem upperBarrier_le_M (κ M x : ℝ) :
    upperBarrier κ M x ≤ M :=
  min_le_left _ _

theorem upperBarrier_le_exp (κ M x : ℝ) :
    upperBarrier κ M x ≤ Real.exp (-κ * x) :=
  min_le_right _ _

theorem upperBarrier_mono_M {κ M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) (x : ℝ) :
    upperBarrier κ M₁ x ≤ upperBarrier κ M₂ x :=
  min_le_min hM le_rfl

theorem upperBarrier_eq_M_of_le_exp {κ M x : ℝ}
    (h : M ≤ Real.exp (-κ * x)) :
    upperBarrier κ M x = M := by
  exact min_eq_left h

theorem upperBarrier_eq_exp_of_exp_le {κ M x : ℝ}
    (h : Real.exp (-κ * x) ≤ M) :
    upperBarrier κ M x = Real.exp (-κ * x) := by
  exact min_eq_right h

theorem upperBarrier_eventuallyEq_const_of_lt {κ M x : ℝ}
    (h : M < Real.exp (-κ * x)) :
    upperBarrier κ M =ᶠ[𝓝 x] fun _ : ℝ => M := by
  have hcont : Continuous fun z : ℝ => Real.exp (-κ * z) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hopen : IsOpen {z : ℝ | M < Real.exp (-κ * z)} :=
    isOpen_lt continuous_const hcont
  filter_upwards [hopen.mem_nhds h] with z hz
  exact upperBarrier_eq_M_of_le_exp (le_of_lt hz)

theorem upperBarrier_eventuallyEq_exp_of_lt {κ M x : ℝ}
    (h : Real.exp (-κ * x) < M) :
    upperBarrier κ M =ᶠ[𝓝 x] expDecay κ := by
  have hcont : Continuous fun z : ℝ => Real.exp (-κ * z) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hopen : IsOpen {z : ℝ | Real.exp (-κ * z) < M} :=
    isOpen_lt hcont continuous_const
  filter_upwards [hopen.mem_nhds h] with z hz
  simpa [expDecay] using upperBarrier_eq_exp_of_exp_le (le_of_lt hz)

theorem upperBarrier_deriv_eq_zero_of_const_lt {κ M x : ℝ}
    (h : M < Real.exp (-κ * x)) :
    deriv (upperBarrier κ M) x = 0 := by
  rw [Filter.EventuallyEq.deriv_eq (upperBarrier_eventuallyEq_const_of_lt h)]
  exact deriv_const x M

theorem upperBarrier_deriv_eq_exp_of_lt {κ M x : ℝ}
    (h : Real.exp (-κ * x) < M) :
    deriv (upperBarrier κ M) x = -κ * expDecay κ x := by
  rw [Filter.EventuallyEq.deriv_eq (upperBarrier_eventuallyEq_exp_of_lt h)]
  exact expDecay_deriv κ x

theorem upperBarrier_iteratedDeriv_two_eq_zero_of_const_lt {κ M x : ℝ}
    (h : M < Real.exp (-κ * x)) :
    iteratedDeriv 2 (upperBarrier κ M) x = 0 := by
  have hderiv :
      deriv (upperBarrier κ M) =ᶠ[𝓝 x] deriv (fun _ : ℝ => M) :=
    (upperBarrier_eventuallyEq_const_of_lt h).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [Filter.EventuallyEq.deriv_eq hderiv]
  simp [deriv_const]

theorem upperBarrier_iteratedDeriv_two_eq_exp_of_lt {κ M x : ℝ}
    (h : Real.exp (-κ * x) < M) :
    iteratedDeriv 2 (upperBarrier κ M) x = κ ^ 2 * expDecay κ x := by
  have hderiv :
      deriv (upperBarrier κ M) =ᶠ[𝓝 x] deriv (expDecay κ) :=
    (upperBarrier_eventuallyEq_exp_of_lt h).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [Filter.EventuallyEq.deriv_eq hderiv]
  simpa [iteratedDeriv_succ, iteratedDeriv_zero] using
    expDecay_iteratedDeriv_two κ x

theorem upperBarrier_eventuallyEq_const_left_of_interface {κ M x : ℝ}
    (hκ : 0 < κ) (hx : Real.exp (-κ * x) = M) :
    upperBarrier κ M =ᶠ[𝓝[Set.Iio x] x] fun _ : ℝ => M := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyexp : M < Real.exp (-κ * y) := by
    rw [← hx]
    apply Real.exp_lt_exp.mpr
    have hylt : y < x := hy
    nlinarith [hylt, hκ]
  exact upperBarrier_eq_M_of_le_exp hyexp.le

theorem upperBarrier_eventuallyEq_exp_right_of_interface {κ M x : ℝ}
    (hκ : 0 < κ) (hx : Real.exp (-κ * x) = M) :
    upperBarrier κ M =ᶠ[𝓝[Set.Ioi x] x] expDecay κ := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyexp : Real.exp (-κ * y) < M := by
    rw [← hx]
    apply Real.exp_lt_exp.mpr
    have hylt : x < y := hy
    nlinarith [hylt, hκ]
  simpa [expDecay] using upperBarrier_eq_exp_of_exp_le hyexp.le

theorem upperBarrier_derivWithin_left_eq_zero_of_interface {κ M x : ℝ}
    (hκ : 0 < κ) (hx : Real.exp (-κ * x) = M) :
    derivWithin (upperBarrier κ M) (Set.Iio x) x = 0 := by
  have hW : upperBarrier κ M x = (fun _ : ℝ => M) x := by
    exact upperBarrier_eq_M_of_le_exp hx.ge
  rw [Filter.EventuallyEq.derivWithin_eq
    (upperBarrier_eventuallyEq_const_left_of_interface hκ hx) hW]
  exact (hasDerivAt_const (x := x) (c := M)).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Iio x)

theorem upperBarrier_derivWithin_right_eq_exp_of_interface {κ M x : ℝ}
    (hκ : 0 < κ) (hx : Real.exp (-κ * x) = M) :
    derivWithin (upperBarrier κ M) (Set.Ioi x) x = -κ * M := by
  have hW : upperBarrier κ M x = expDecay κ x := by
    rw [upperBarrier_eq_exp_of_exp_le hx.le]
    simp [expDecay]
  rw [Filter.EventuallyEq.derivWithin_eq
    (upperBarrier_eventuallyEq_exp_right_of_interface hκ hx) hW]
  have hderiv :=
    (expDecay_hasDerivAt κ x).hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Ioi x)
  rw [hderiv]
  have hE : expDecay κ x = M := by
    rw [expDecay]
    rw [← hx]
    congr 1
    ring
  rw [hE]

/-- At the free interface `exp (-κ*x) = M`, the upper barrier has different
one-sided derivatives.  Thus the classical frozen supersolution statement for
`upperBarrier` cannot be an everywhere-smooth statement without treating the
interface separately. -/
theorem not_differentiableAt_upperBarrier_of_interface {κ M x : ℝ}
    (hκ : 0 < κ) (hM : 0 < M) (hx : Real.exp (-κ * x) = M) :
    ¬ DifferentiableAt ℝ (upperBarrier κ M) x := by
  intro hdiff
  have hleft :=
    upperBarrier_derivWithin_left_eq_zero_of_interface (κ := κ) (M := M) (x := x)
      hκ hx
  have hright :=
    upperBarrier_derivWithin_right_eq_exp_of_interface (κ := κ) (M := M) (x := x)
      hκ hx
  have hleft_deriv :
      derivWithin (upperBarrier κ M) (Set.Iio x) x = deriv (upperBarrier κ M) x :=
    hdiff.derivWithin (uniqueDiffWithinAt_Iio x)
  have hright_deriv :
      derivWithin (upperBarrier κ M) (Set.Ioi x) x = deriv (upperBarrier κ M) x :=
    hdiff.derivWithin (uniqueDiffWithinAt_Ioi x)
  have hzero : -κ * M = 0 := by
    rw [hright_deriv, ← hleft_deriv, hleft] at hright
    exact hright.symm
  have hnonzero : -κ * M ≠ 0 := by
    exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hκ)) (ne_of_gt hM)
  exact hnonzero hzero

theorem frozenWaveOperator_upperBarrier_const_region_eq
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x)
    {x : ℝ} (hx : M < Real.exp (-κ * x)) :
    frozenWaveOperator p c u (upperBarrier κ M) x =
      -p.χ * (M ^ p.m *
        (frozenElliptic p u x - (u x) ^ p.γ)) +
        M * (1 - M ^ p.α) := by
  have hW : upperBarrier κ M =ᶠ[𝓝 x] fun _ : ℝ => M :=
    upperBarrier_eventuallyEq_const_of_lt hx
  have hWpow :
      (fun y => (upperBarrier κ M y) ^ p.m *
          deriv (frozenElliptic p u) y) =ᶠ[𝓝 x]
        fun y => M ^ p.m * deriv (frozenElliptic p u) y := by
    filter_upwards [hW] with y hy
    rw [hy]
  have hchem :
      deriv
          (fun y => (upperBarrier κ M y) ^ p.m *
            deriv (frozenElliptic p u) y) x =
        M ^ p.m * (frozenElliptic p u x - (u x) ^ p.γ) := by
    rw [Filter.EventuallyEq.deriv_eq hWpow]
    rw [deriv_const_mul_field]
    rw [frozenElliptic_deriv_deriv_eq p hu hu_nonneg x]
  have hW_x : upperBarrier κ M x = M :=
    upperBarrier_eq_M_of_le_exp (le_of_lt hx)
  unfold frozenWaveOperator
  rw [upperBarrier_iteratedDeriv_two_eq_zero_of_const_lt hx,
    upperBarrier_deriv_eq_zero_of_const_lt hx, hchem, hW_x]
  ring

theorem frozenWaveOperator_upperBarrier_const_region_nonpos_of_elliptic_le_source
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hχ : p.χ ≤ 0) (hM : 1 ≤ M)
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x)
    {x : ℝ} (hx : M < Real.exp (-κ * x))
    (hle : frozenElliptic p u x ≤ (u x) ^ p.γ) :
    frozenWaveOperator p c u (upperBarrier κ M) x ≤ 0 := by
  rw [frozenWaveOperator_upperBarrier_const_region_eq p hu hu_nonneg hx]
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one hM
  have hMm_nonneg : 0 ≤ M ^ p.m := Real.rpow_nonneg hM_nonneg _
  have hchem_core :
      M ^ p.m * (frozenElliptic p u x - (u x) ^ p.γ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hMm_nonneg (sub_nonpos.mpr hle)
  have hchem :
      -p.χ * (M ^ p.m * (frozenElliptic p u x - (u x) ^ p.γ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hχ) hchem_core
  have hlog_core : 1 - M ^ p.α ≤ 0 := by
    exact sub_nonpos.mpr (Real.one_le_rpow hM (by linarith [p.hα]))
  have hlog : M * (1 - M ^ p.α) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hM_nonneg hlog_core
  nlinarith

theorem upperBarrier_nonneg {κ M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    0 ≤ upperBarrier κ M x :=
  le_min hM (Real.exp_pos _).le

theorem upperBarrier_pos {κ M : ℝ} (hM : 0 < M) (x : ℝ) :
    0 < upperBarrier κ M x :=
  lt_min hM (Real.exp_pos _)

theorem upperBarrier_continuous (κ M : ℝ) :
    Continuous (upperBarrier κ M) := by
  unfold upperBarrier
  exact continuous_const.min
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))

theorem upperBarrier_isBddFun {κ M : ℝ} (hM : 0 ≤ M) :
    IsBddFun (upperBarrier κ M) := by
  refine ⟨M, ?_⟩
  intro x
  rw [abs_of_nonneg (upperBarrier_nonneg hM x)]
  exact upperBarrier_le_M κ M x

theorem upperBarrier_cunif_bdd {κ M : ℝ} (hM : 0 ≤ M) :
    IsCUnifBdd (upperBarrier κ M) :=
  ⟨upperBarrier_continuous κ M, upperBarrier_isBddFun hM⟩

theorem upperBarrier_antitone {κ M : ℝ} (hκ : 0 ≤ κ) :
    Antitone (upperBarrier κ M) := by
  intro x₁ x₂ hx
  unfold upperBarrier
  exact min_le_min le_rfl
    (Real.exp_le_exp.mpr (by nlinarith))

def lowerBarrierRaw (κ κtilde D : ℝ) : ℝ → ℝ :=
  fun x => Real.exp (-κ * x) - D * Real.exp (-κtilde * x)

theorem lowerBarrierRaw_continuous (κ κtilde D : ℝ) :
    Continuous (lowerBarrierRaw κ κtilde D) := by
  have hlinκ : Continuous (fun x : ℝ => (-κ) * x) :=
    continuous_const.mul continuous_id
  have hlinκtilde : Continuous (fun x : ℝ => (-κtilde) * x) :=
    continuous_const.mul continuous_id
  have hκ : Continuous (fun x : ℝ => Real.exp ((-κ) * x)) :=
    Real.continuous_exp.comp hlinκ
  have hκtilde : Continuous (fun x : ℝ => Real.exp ((-κtilde) * x)) :=
    Real.continuous_exp.comp hlinκtilde
  have hD : Continuous (fun _ : ℝ => D) := continuous_const
  change Continuous
    (fun x : ℝ => Real.exp ((-κ) * x) - D * Real.exp ((-κtilde) * x))
  exact hκ.sub (hD.mul hκtilde)

theorem lowerBarrierRaw_hasDerivAt (κ κtilde D x : ℝ) :
    HasDerivAt (lowerBarrierRaw κ κtilde D)
      (-κ * Real.exp (-κ * x) + D * κtilde * Real.exp (-κtilde * x)) x := by
  unfold lowerBarrierRaw
  have hκ :
      HasDerivAt
        (fun y : ℝ => Real.exp (-κ * y))
        (-κ * Real.exp (-κ * x)) x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (((hasDerivAt_id x).const_mul κ).neg.exp)
  have hκtilde :
      HasDerivAt
        (fun y : ℝ => D * Real.exp (-κtilde * y))
        (D * (-κtilde * Real.exp (-κtilde * x))) x := by
    have hbase :
        HasDerivAt
          (fun y : ℝ => Real.exp (-κtilde * y))
          (-κtilde * Real.exp (-κtilde * x)) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (((hasDerivAt_id x).const_mul κtilde).neg.exp)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hbase.const_mul D
  have hsimpa := hκ.sub hκtilde
  first
    | exact hsimpa
    | (have hsimpa := hsimpa;
       simp only [mul_comm, mul_neg, sub_eq_add_neg, neg_mul, mul_left_comm, neg_neg,
                  mul_assoc] at hsimpa ⊢; exact hsimpa)

theorem lowerBarrierRaw_deriv (κ κtilde D x : ℝ) :
    deriv (lowerBarrierRaw κ κtilde D) x =
      -κ * Real.exp (-κ * x) + D * κtilde * Real.exp (-κtilde * x) := by
  exact (lowerBarrierRaw_hasDerivAt κ κtilde D x).deriv

theorem lowerBarrierRaw_second_deriv (κ κtilde D x : ℝ) :
    iteratedDeriv 2 (lowerBarrierRaw κ κtilde D) x =
      κ ^ 2 * Real.exp (-κ * x) - D * κtilde ^ 2 * Real.exp (-κtilde * x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hder_fun :
      deriv (lowerBarrierRaw κ κtilde D) =
        fun y : ℝ =>
          -κ * Real.exp (-κ * y) + D * κtilde * Real.exp (-κtilde * y) := by
    funext y
    exact lowerBarrierRaw_deriv κ κtilde D y
  rw [hder_fun]
  have hκbase :
      HasDerivAt
        (fun y : ℝ => Real.exp (-κ * y))
        (-κ * Real.exp (-κ * x)) x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (((hasDerivAt_id x).const_mul κ).neg.exp)
  have hκ :
      HasDerivAt
        (fun y : ℝ => -κ * Real.exp (-κ * y))
        (κ ^ 2 * Real.exp (-κ * x)) x := by
    convert hκbase.const_mul (-κ) using 1 <;> (try rfl)
    ring
  have hκtilde_base :
      HasDerivAt
        (fun y : ℝ => Real.exp (-κtilde * y))
        (-κtilde * Real.exp (-κtilde * x)) x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (((hasDerivAt_id x).const_mul κtilde).neg.exp)
  have hκtilde :
      HasDerivAt
        (fun y : ℝ => D * κtilde * Real.exp (-κtilde * y))
        (-(D * κtilde ^ 2 * Real.exp (-κtilde * x))) x := by
    convert hκtilde_base.const_mul (D * κtilde) using 1 <;> (try rfl)
    ring
  have hder := hκ.add hκtilde
  have hsimpa := hder.deriv
  exact hsimpa

theorem lowerBarrierRaw_linear_part_eq
    (κ κtilde D c x : ℝ) :
    iteratedDeriv 2 (lowerBarrierRaw κ κtilde D) x +
        c * deriv (lowerBarrierRaw κ κtilde D) x +
        lowerBarrierRaw κ κtilde D x =
      (κ ^ 2 - c * κ + 1) * Real.exp (-κ * x) -
        D * (κtilde ^ 2 - c * κtilde + 1) *
          Real.exp (-κtilde * x) := by
  rw [lowerBarrierRaw_second_deriv, lowerBarrierRaw_deriv]
  unfold lowerBarrierRaw
  ring

theorem lowerBarrierRaw_linear_part_eq_of_kappa_speed
    {κ κtilde D c x : ℝ} (hκ : κ ≠ 0) (hc : c = κ + κ⁻¹) :
    iteratedDeriv 2 (lowerBarrierRaw κ κtilde D) x +
        c * deriv (lowerBarrierRaw κ κtilde D) x +
        lowerBarrierRaw κ κtilde D x =
      -D * (κtilde ^ 2 - c * κtilde + 1) *
        Real.exp (-κtilde * x) := by
  rw [lowerBarrierRaw_linear_part_eq, hc]
  have hzero : κ ^ 2 - (κ + κ⁻¹) * κ + 1 = 0 := by
    field_simp [hκ]
    ring
  rw [hzero]
  ring

theorem lowerBarrierRaw_linear_part_eq_speed_denominator
    {κ κtilde D c x : ℝ} (hκ : κ ≠ 0) (hc : c = κ + κ⁻¹) :
    iteratedDeriv 2 (lowerBarrierRaw κ κtilde D) x +
        c * deriv (lowerBarrierRaw κ κtilde D) x +
        lowerBarrierRaw κ κtilde D x =
      D * (c * κtilde - κtilde ^ 2 - 1) *
        Real.exp (-κtilde * x) := by
  rw [lowerBarrierRaw_linear_part_eq_of_kappa_speed hκ hc]
  ring

theorem lowerBarrierRaw_speed_coefficient_neg
    {κ κtilde c : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hgap : κ < κtilde)
    (hκtilde1 : κtilde ≤ 1) (hc : c = κ + κ⁻¹) :
    κtilde ^ 2 - c * κtilde + 1 < 0 := by
  have hinv_gt_one : 1 < κ⁻¹ := (one_lt_inv₀ hκ0).2 hκ1
  have hleft : 0 < κtilde - κ := sub_pos.mpr hgap
  have hright : κtilde - κ⁻¹ < 0 := sub_neg.mpr (lt_of_le_of_lt hκtilde1 hinv_gt_one)
  have hfactor :
      κtilde ^ 2 - c * κtilde + 1 =
        (κtilde - κ) * (κtilde - κ⁻¹) := by
    rw [hc]
    field_simp [ne_of_gt hκ0]
    ring
  rw [hfactor]
  exact mul_neg_of_pos_of_neg hleft hright

theorem lowerBarrierRaw_speed_denominator_pos
    {κ κtilde c : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hgap : κ < κtilde)
    (hκtilde1 : κtilde ≤ 1) (hc : c = κ + κ⁻¹) :
    0 < c * κtilde - κtilde ^ 2 - 1 := by
  have h :=
    lowerBarrierRaw_speed_coefficient_neg hκ0 hκ1 hgap hκtilde1 hc
  nlinarith

theorem lowerBarrierRaw_speed_denominator_le_one_of_kappaTilde_le_two_kappa
    {κ κtilde c : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hgap : κ < κtilde)
    (hκtilde1 : κtilde ≤ 1) (hκtilde_le : κtilde ≤ 2 * κ)
    (hc : c = κ + κ⁻¹) :
    c * κtilde - κtilde ^ 2 - 1 ≤ 1 := by
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ0
  have hinv_gt_one : 1 < κ⁻¹ := (one_lt_inv₀ hκ0).2 hκ1
  have hfactor :
      c * κtilde - κtilde ^ 2 - 1 =
        (κtilde - κ) * (κ⁻¹ - κtilde) := by
    rw [hc]
    field_simp [hκ_ne]
    ring
  rw [hfactor]
  have hleft_nonneg : 0 ≤ κtilde - κ := by linarith
  have hleft_le : κtilde - κ ≤ κ := by linarith
  have hright_nonneg : 0 ≤ κ⁻¹ - κtilde := by linarith
  have hright_le : κ⁻¹ - κtilde ≤ κ⁻¹ := by linarith
  have hmul :
      (κtilde - κ) * (κ⁻¹ - κtilde) ≤ κ * κ⁻¹ :=
    mul_le_mul hleft_le hright_le hright_nonneg hκ0.le
  have hκ_mul : κ * κ⁻¹ = 1 := by
    field_simp [hκ_ne]
  linarith

def lowerBarrierXMinus (κ κtilde D : ℝ) : ℝ :=
  Real.log D / (κtilde - κ)

theorem lowerBarrierRaw_eq_exp_mul (κ κtilde D x : ℝ) :
    lowerBarrierRaw κ κtilde D x =
      Real.exp (-κ * x) * (1 - D * Real.exp (-(κtilde - κ) * x)) := by
  unfold lowerBarrierRaw
  have hexp :
      Real.exp (-κtilde * x) =
        Real.exp (-κ * x) * Real.exp (-(κtilde - κ) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

theorem lowerBarrierRaw_le_exp {κ κtilde D x : ℝ} (hD : 0 ≤ D) :
    lowerBarrierRaw κ κtilde D x ≤ Real.exp (-κ * x) := by
  unfold lowerBarrierRaw
  have hnonneg : 0 ≤ D * Real.exp (-κtilde * x) :=
    mul_nonneg hD (Real.exp_pos _).le
  linarith

theorem lowerBarrierRaw_pos_of_xminus_lt
    {κ κtilde D x : ℝ} (hgap : 0 < κtilde - κ) (hD : 0 < D)
    (hx : lowerBarrierXMinus κ κtilde D < x) :
    0 < lowerBarrierRaw κ κtilde D x := by
  rw [lowerBarrierRaw_eq_exp_mul]
  apply mul_pos (Real.exp_pos _)
  have hlog_lt : Real.log D < (κtilde - κ) * x := by
    rw [lowerBarrierXMinus] at hx
    simpa [mul_comm] using (div_lt_iff₀ hgap).mp hx
  have hexp_lt :
      Real.exp (Real.log D + (-(κtilde - κ) * x)) < Real.exp 0 :=
    Real.exp_lt_exp.mpr (by linarith)
  have hDexp_lt : D * Real.exp (-(κtilde - κ) * x) < 1 := by
    simpa [Real.exp_add, Real.exp_log hD] using hexp_lt
  linarith

def lowerBarrierXPlus (κ κtilde D : ℝ) : ℝ :=
  Real.log (κtilde * D / κ) / (κtilde - κ)

theorem lowerBarrierXPlus_of_exp_choice
    {κ κtilde x : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) :
    lowerBarrierXPlus κ κtilde
        (κ / κtilde * Real.exp ((κtilde - κ) * x)) = x := by
  have hκtilde : 0 < κtilde := by linarith
  unfold lowerBarrierXPlus
  have harg :
      κtilde * (κ / κtilde * Real.exp ((κtilde - κ) * x)) / κ =
        Real.exp ((κtilde - κ) * x) := by
    field_simp [ne_of_gt hκ, ne_of_gt hκtilde]
  rw [harg, Real.log_exp]
  field_simp [ne_of_gt hgap]

theorem lowerBarrierXPlus_mono_D
    {κ κtilde D₁ D₂ : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hD₁ : 0 < D₁) (hDle : D₁ ≤ D₂) :
    lowerBarrierXPlus κ κtilde D₁ ≤ lowerBarrierXPlus κ κtilde D₂ := by
  have hκtilde : 0 < κtilde := by linarith
  have harg₁ : 0 < κtilde * D₁ / κ := by positivity
  have hmul : κtilde * D₁ ≤ κtilde * D₂ :=
    mul_le_mul_of_nonneg_left hDle hκtilde.le
  have hargle : κtilde * D₁ / κ ≤ κtilde * D₂ / κ :=
    div_le_div_of_nonneg_right hmul hκ.le
  unfold lowerBarrierXPlus
  exact div_le_div_of_nonneg_right (Real.log_le_log harg₁ hargle) hgap.le

theorem lowerBarrierExpXPlus_antitone_D
    {κ κtilde D₁ D₂ : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hD₁ : 0 < D₁) (hDle : D₁ ≤ D₂) :
    Real.exp (-κ * lowerBarrierXPlus κ κtilde D₂) ≤
      Real.exp (-κ * lowerBarrierXPlus κ κtilde D₁) := by
  apply Real.exp_le_exp.mpr
  have hx :=
    lowerBarrierXPlus_mono_D hκ hgap hD₁ hDle
  nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hx)]

theorem exists_D_gt_with_exp_xplus_le
    {κ κtilde M B : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hM : 0 < M) :
    ∃ D > B, Real.exp (-κ * lowerBarrierXPlus κ κtilde D) ≤ M := by
  have hκtilde : 0 < κtilde := by linarith
  let x₀ : ℝ := max 0 (-(Real.log M) / κ)
  let Dneed : ℝ := κ / κtilde * Real.exp ((κtilde - κ) * x₀)
  let D : ℝ := max (B + 1) Dneed
  have hDneed_pos : 0 < Dneed := by
    dsimp [Dneed]
    positivity
  have hB_D : B < D := by
    have h : B < B + 1 := by linarith
    exact lt_of_lt_of_le h (le_max_left _ _)
  have hDneed_le_D : Dneed ≤ D := le_max_right _ _
  have hx₀_bound : Real.exp (-κ * x₀) ≤ M := by
    have hx₀_ge : -(Real.log M) / κ ≤ x₀ := le_max_right _ _
    have hmul : -κ * x₀ ≤ Real.log M := by
      rw [neg_mul]
      have hmul' := mul_le_mul_of_nonneg_left hx₀_ge hκ.le
      rw [mul_div_cancel₀ _ (ne_of_gt hκ)] at hmul'
      linarith
    calc
      Real.exp (-κ * x₀) ≤ Real.exp (Real.log M) :=
        Real.exp_le_exp.mpr hmul
      _ = M := Real.exp_log hM
  refine ⟨D, hB_D, ?_⟩
  calc
    Real.exp (-κ * lowerBarrierXPlus κ κtilde D) ≤
        Real.exp (-κ * lowerBarrierXPlus κ κtilde Dneed) :=
      lowerBarrierExpXPlus_antitone_D hκ hgap hDneed_pos hDneed_le_D
    _ = Real.exp (-κ * x₀) := by
      rw [lowerBarrierXPlus_of_exp_choice hκ hgap]
    _ ≤ M := hx₀_bound

theorem lowerBarrierXMinus_lt_xplus
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    lowerBarrierXMinus κ κtilde D < lowerBarrierXPlus κ κtilde D := by
  have harg_pos : 0 < κtilde * D / κ := by
    have hκtilde_pos : 0 < κtilde := by linarith
    positivity
  have hD_lt_arg : D < κtilde * D / κ := by
    rw [lt_div_iff₀ hκ]
    nlinarith
  unfold lowerBarrierXMinus lowerBarrierXPlus
  rw [div_lt_div_iff_of_pos_right hgap]
  exact Real.log_lt_log hD hD_lt_arg

theorem lowerBarrierXMinus_nonneg_of_one_le_D
    {κ κtilde D : ℝ} (hgap : 0 < κtilde - κ) (hD : 1 ≤ D) :
    0 ≤ lowerBarrierXMinus κ κtilde D := by
  unfold lowerBarrierXMinus
  exact div_nonneg (Real.log_nonneg hD) hgap.le

theorem lowerBarrierRaw_deriv_eq_zero_at_xplus
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    deriv (lowerBarrierRaw κ κtilde D) (lowerBarrierXPlus κ κtilde D) = 0 := by
  have hκtilde_pos : 0 < κtilde := by linarith
  have harg_pos : 0 < κtilde * D / κ := by positivity
  have hx :
      (κtilde - κ) * lowerBarrierXPlus κ κtilde D =
        Real.log (κtilde * D / κ) := by
    unfold lowerBarrierXPlus
    field_simp [ne_of_gt hgap]
  have hargexp :
      (κtilde * D / κ) *
        Real.exp (-(κtilde - κ) * lowerBarrierXPlus κ κtilde D) = 1 := by
    have hexp :
        Real.exp
          (Real.log (κtilde * D / κ) +
            (-(κtilde - κ) * lowerBarrierXPlus κ κtilde D)) =
          Real.exp 0 := by
      congr 1
      linarith
    simpa [Real.exp_add, Real.exp_log harg_pos] using hexp
  have hcrit :
      D * κtilde *
        Real.exp (-(κtilde - κ) * lowerBarrierXPlus κ κtilde D) = κ := by
    have hκ_ne : κ ≠ 0 := ne_of_gt hκ
    field_simp [hκ_ne] at hargexp
    convert hargexp using 1
    ring_nf
  rw [lowerBarrierRaw_deriv]
  have hexp :
      Real.exp (-κtilde * lowerBarrierXPlus κ κtilde D) =
        Real.exp (-κ * lowerBarrierXPlus κ κtilde D) *
          Real.exp (-(κtilde - κ) * lowerBarrierXPlus κ κtilde D) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  nlinarith [Real.exp_pos (-κ * lowerBarrierXPlus κ κtilde D)]

theorem lowerBarrierRaw_deriv_nonpos_of_xplus_le
    {κ κtilde D x : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D)
    (hx : lowerBarrierXPlus κ κtilde D ≤ x) :
    deriv (lowerBarrierRaw κ κtilde D) x ≤ 0 := by
  have hκtilde_pos : 0 < κtilde := by linarith
  have harg_pos : 0 < κtilde * D / κ := by positivity
  have hlog_le : Real.log (κtilde * D / κ) ≤ (κtilde - κ) * x := by
    rw [lowerBarrierXPlus] at hx
    simpa [mul_comm] using (div_le_iff₀ hgap).mp hx
  have hexp_le :
      Real.exp (Real.log (κtilde * D / κ) + (-(κtilde - κ) * x)) ≤
        Real.exp 0 :=
    Real.exp_le_exp.mpr (by linarith)
  have hcrit_le :
      D * κtilde * Real.exp (-(κtilde - κ) * x) ≤ κ := by
    have hle :
        (κtilde * D / κ) * Real.exp (-(κtilde - κ) * x) ≤ 1 := by
      simpa [Real.exp_add, Real.exp_log harg_pos] using hexp_le
    have hκ_nonneg : 0 ≤ κ := hκ.le
    have hmul := mul_le_mul_of_nonneg_right hle hκ_nonneg
    have hκ_ne : κ ≠ 0 := ne_of_gt hκ
    field_simp [hκ_ne] at hmul
    convert hmul using 1
    ring_nf
  rw [lowerBarrierRaw_deriv]
  have hexp :
      Real.exp (-κtilde * x) =
        Real.exp (-κ * x) * Real.exp (-(κtilde - κ) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  nlinarith [Real.exp_pos (-κ * x)]

theorem lowerBarrierRaw_antitoneOn_Ici_xplus
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    AntitoneOn (lowerBarrierRaw κ κtilde D)
      (Set.Ici (lowerBarrierXPlus κ κtilde D)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (lowerBarrierRaw_continuous κ κtilde D).continuousOn ?_ ?_
  · intro x _hx
    exact (lowerBarrierRaw_hasDerivAt κ κtilde D x).differentiableAt.differentiableWithinAt
  · intro x hx
    exact lowerBarrierRaw_deriv_nonpos_of_xplus_le hκ hgap hD
      (by
        have hx' : lowerBarrierXPlus κ κtilde D < x := by
          simpa using hx
        exact hx'.le)

theorem lowerBarrierRaw_deriv_nonneg_of_le_xplus
    {κ κtilde D x : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D)
    (hx : x ≤ lowerBarrierXPlus κ κtilde D) :
    0 ≤ deriv (lowerBarrierRaw κ κtilde D) x := by
  have hκtilde_pos : 0 < κtilde := by linarith
  have harg_pos : 0 < κtilde * D / κ := by positivity
  have hlog_ge : Real.log (κtilde * D / κ) ≥ (κtilde - κ) * x := by
    rw [lowerBarrierXPlus] at hx
    simpa [mul_comm] using (le_div_iff₀ hgap).mp hx
  have hexp_ge :
      Real.exp 0 ≤
        Real.exp (Real.log (κtilde * D / κ) + (-(κtilde - κ) * x)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hcrit_ge :
      κ ≤ D * κtilde * Real.exp (-(κtilde - κ) * x) := by
    have hle :
        1 ≤ (κtilde * D / κ) * Real.exp (-(κtilde - κ) * x) := by
      simpa [Real.exp_add, Real.exp_log harg_pos] using hexp_ge
    have hκ_nonneg : 0 ≤ κ := hκ.le
    have hmul := mul_le_mul_of_nonneg_right hle hκ_nonneg
    have hκ_ne : κ ≠ 0 := ne_of_gt hκ
    field_simp [hκ_ne] at hmul
    convert hmul using 1
    ring_nf
  rw [lowerBarrierRaw_deriv]
  have hexp :
      Real.exp (-κtilde * x) =
        Real.exp (-κ * x) * Real.exp (-(κtilde - κ) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  nlinarith [Real.exp_pos (-κ * x)]

theorem lowerBarrierRaw_pos_at_xplus
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    0 < lowerBarrierRaw κ κtilde D (lowerBarrierXPlus κ κtilde D) :=
  lowerBarrierRaw_pos_of_xminus_lt hgap hD
    (lowerBarrierXMinus_lt_xplus hκ hgap hD)

def lowerBarrierPlateau (κ κtilde D : ℝ) : ℝ → ℝ :=
  fun x =>
    if x ≤ lowerBarrierXPlus κ κtilde D then
      lowerBarrierRaw κ κtilde D (lowerBarrierXPlus κ κtilde D)
    else
      lowerBarrierRaw κ κtilde D x

theorem lowerBarrierPlateau_eq_const_of_le
    {κ κtilde D x : ℝ} (hx : x ≤ lowerBarrierXPlus κ κtilde D) :
    lowerBarrierPlateau κ κtilde D x =
      lowerBarrierRaw κ κtilde D (lowerBarrierXPlus κ κtilde D) := by
  simp [lowerBarrierPlateau, hx]

theorem lowerBarrierPlateau_eq_raw_of_xplus_lt
    {κ κtilde D x : ℝ} (hx : lowerBarrierXPlus κ κtilde D < x) :
    lowerBarrierPlateau κ κtilde D x = lowerBarrierRaw κ κtilde D x := by
  simp [lowerBarrierPlateau, not_le.mpr hx]

theorem lowerBarrierPlateau_continuous (κ κtilde D : ℝ) :
    Continuous (lowerBarrierPlateau κ κtilde D) := by
  unfold lowerBarrierPlateau
  exact continuous_if_le continuous_id continuous_const
    continuous_const.continuousOn
    (lowerBarrierRaw_continuous κ κtilde D).continuousOn
    (fun x hx => by rw [hx])

theorem lowerBarrierPlateau_pos
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D)
    (x : ℝ) :
    0 < lowerBarrierPlateau κ κtilde D x := by
  by_cases hx : x ≤ lowerBarrierXPlus κ κtilde D
  · rw [lowerBarrierPlateau_eq_const_of_le hx]
    exact lowerBarrierRaw_pos_at_xplus hκ hgap hD
  · have hxlt : lowerBarrierXPlus κ κtilde D < x := lt_of_not_ge hx
    rw [lowerBarrierPlateau_eq_raw_of_xplus_lt hxlt]
    exact lowerBarrierRaw_pos_of_xminus_lt hgap hD
      (lt_trans (lowerBarrierXMinus_lt_xplus hκ hgap hD) hxlt)

theorem lowerBarrierPlateau_le_exp
    {κ κtilde D : ℝ} (hκ : 0 ≤ κ) (hD : 0 ≤ D) (x : ℝ) :
    lowerBarrierPlateau κ κtilde D x ≤ Real.exp (-κ * x) := by
  by_cases hx : x ≤ lowerBarrierXPlus κ κtilde D
  · rw [lowerBarrierPlateau_eq_const_of_le hx]
    have hraw_le :
        lowerBarrierRaw κ κtilde D (lowerBarrierXPlus κ κtilde D) ≤
          Real.exp (-κ * lowerBarrierXPlus κ κtilde D) :=
      lowerBarrierRaw_le_exp hD
    have hexp_le :
        Real.exp (-κ * lowerBarrierXPlus κ κtilde D) ≤ Real.exp (-κ * x) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hκ (sub_nonneg.mpr hx)]
    exact le_trans hraw_le hexp_le
  · have hxlt : lowerBarrierXPlus κ κtilde D < x := lt_of_not_ge hx
    rw [lowerBarrierPlateau_eq_raw_of_xplus_lt hxlt]
    exact lowerBarrierRaw_le_exp hD

theorem lowerBarrierPlateau_le_exp_xplus
    {κ κtilde D : ℝ} (hκ : 0 ≤ κ) (hD : 0 ≤ D) (x : ℝ) :
    lowerBarrierPlateau κ κtilde D x ≤
      Real.exp (-κ * lowerBarrierXPlus κ κtilde D) := by
  by_cases hx : x ≤ lowerBarrierXPlus κ κtilde D
  · rw [lowerBarrierPlateau_eq_const_of_le hx]
    exact lowerBarrierRaw_le_exp hD
  · have hxlt : lowerBarrierXPlus κ κtilde D < x := lt_of_not_ge hx
    calc
      lowerBarrierPlateau κ κtilde D x ≤ Real.exp (-κ * x) :=
        lowerBarrierPlateau_le_exp hκ hD x
      _ ≤ Real.exp (-κ * lowerBarrierXPlus κ κtilde D) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hκ (sub_nonneg.mpr hxlt.le)]

theorem lowerBarrierPlateau_isBddFun
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    IsBddFun (lowerBarrierPlateau κ κtilde D) := by
  refine ⟨Real.exp (-κ * lowerBarrierXPlus κ κtilde D), ?_⟩
  intro x
  rw [abs_of_nonneg (lowerBarrierPlateau_pos hκ hgap hD x).le]
  exact lowerBarrierPlateau_le_exp_xplus hκ.le hD.le x

theorem lowerBarrierPlateau_cunif_bdd
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    IsCUnifBdd (lowerBarrierPlateau κ κtilde D) :=
  ⟨lowerBarrierPlateau_continuous κ κtilde D,
    lowerBarrierPlateau_isBddFun hκ hgap hD⟩

theorem lowerBarrierPlateau_antitone
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    Antitone (lowerBarrierPlateau κ κtilde D) := by
  intro x y hxy
  by_cases hy : y ≤ lowerBarrierXPlus κ κtilde D
  · have hx : x ≤ lowerBarrierXPlus κ κtilde D := le_trans hxy hy
    rw [lowerBarrierPlateau_eq_const_of_le hx,
      lowerBarrierPlateau_eq_const_of_le hy]
  · have hylt : lowerBarrierXPlus κ κtilde D < y := lt_of_not_ge hy
    by_cases hx : x ≤ lowerBarrierXPlus κ κtilde D
    · rw [lowerBarrierPlateau_eq_const_of_le hx,
        lowerBarrierPlateau_eq_raw_of_xplus_lt hylt]
      exact lowerBarrierRaw_antitoneOn_Ici_xplus hκ hgap hD
        (le_rfl : lowerBarrierXPlus κ κtilde D ≤ lowerBarrierXPlus κ κtilde D)
        hylt.le hylt.le
    · have hxlt : lowerBarrierXPlus κ κtilde D < x := lt_of_not_ge hx
      rw [lowerBarrierPlateau_eq_raw_of_xplus_lt hxlt,
        lowerBarrierPlateau_eq_raw_of_xplus_lt hylt]
      exact lowerBarrierRaw_antitoneOn_Ici_xplus hκ hgap hD
        hxlt.le hylt.le hxy

def InWaveTrapSet (κ M : ℝ) (u : ℝ → ℝ) : Prop :=
  IsCUnifBdd u ∧ ∀ x, 0 ≤ u x ∧ u x ≤ upperBarrier κ M x

def NonincreasingProfile (u : ℝ → ℝ) : Prop :=
  Antitone u

def InMonotoneWaveTrapSet (κ M : ℝ) (u : ℝ → ℝ) : Prop :=
  InWaveTrapSet κ M u ∧ NonincreasingProfile u

theorem IsBddFun.convex_combo
    {u v : ℝ → ℝ} {θ : ℝ}
    (_hθ0 : 0 ≤ θ) (_hθ1 : θ ≤ 1)
    (hu : IsBddFun u) (hv : IsBddFun v) :
    IsBddFun (fun x => θ * u x + (1 - θ) * v x) := by
  rcases hu with ⟨Mu, hu⟩
  rcases hv with ⟨Mv, hv⟩
  refine ⟨|θ| * Mu + |1 - θ| * Mv, ?_⟩
  intro x
  calc
    |θ * u x + (1 - θ) * v x| ≤
        |θ * u x| + |(1 - θ) * v x| := abs_add_le _ _
    _ = |θ| * |u x| + |1 - θ| * |v x| := by rw [abs_mul, abs_mul]
    _ ≤ |θ| * Mu + |1 - θ| * Mv := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hu x) (abs_nonneg θ))
        (mul_le_mul_of_nonneg_left (hv x) (abs_nonneg (1 - θ)))

theorem IsCUnifBdd.convex_combo
    {u v : ℝ → ℝ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hu : IsCUnifBdd u) (hv : IsCUnifBdd v) :
    IsCUnifBdd (fun x => θ * u x + (1 - θ) * v x) := by
  constructor
  · exact (continuous_const.mul hu.1).add (continuous_const.mul hv.1)
  · exact IsBddFun.convex_combo hθ0 hθ1 hu.2 hv.2

theorem IsBddFun.zero :
    IsBddFun (fun _ : ℝ => (0 : ℝ)) := by
  exact ⟨0, by simp⟩

theorem IsBddFun.shift
    {u : ℝ → ℝ} (hu : IsBddFun u) (a : ℝ) :
    IsBddFun (fun x => u (x + a)) := by
  rcases hu with ⟨M, hM⟩
  exact ⟨M, fun x => hM (x + a)⟩

theorem IsCUnifBdd.zero :
    IsCUnifBdd (fun _ : ℝ => (0 : ℝ)) := by
  exact ⟨continuous_const, IsBddFun.zero⟩

theorem IsCUnifBdd.shift
    {u : ℝ → ℝ} (hu : IsCUnifBdd u) (a : ℝ) :
    IsCUnifBdd (fun x => u (x + a)) := by
  constructor
  · exact hu.1.comp (continuous_id.add continuous_const)
  · exact IsBddFun.shift hu.2 a

theorem ContDiff.two_shift
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (a : ℝ) :
    ContDiff ℝ 2 (fun x => u (x + a)) := by
  exact hu.comp (contDiff_id.add contDiff_const)

theorem InWaveTrapSet.cunif_bdd {κ M : ℝ} {u : ℝ → ℝ}
    (h : InWaveTrapSet κ M u) :
    IsCUnifBdd u :=
  h.1

theorem InWaveTrapSet.nonneg {κ M : ℝ} {u : ℝ → ℝ}
    (h : InWaveTrapSet κ M u) (x : ℝ) :
    0 ≤ u x :=
  (h.2 x).1

theorem InWaveTrapSet.le_upperBarrier {κ M : ℝ} {u : ℝ → ℝ}
    (h : InWaveTrapSet κ M u) (x : ℝ) :
    u x ≤ upperBarrier κ M x :=
  (h.2 x).2

theorem InWaveTrapSet.le_M {κ M : ℝ} {u : ℝ → ℝ}
    (h : InWaveTrapSet κ M u) (x : ℝ) :
    u x ≤ M :=
  le_trans (h.le_upperBarrier x) (min_le_left _ _)

theorem InWaveTrapSet.le_exp {κ M : ℝ} {u : ℝ → ℝ}
    (h : InWaveTrapSet κ M u) (x : ℝ) :
    u x ≤ Real.exp (-κ * x) :=
  le_trans (h.le_upperBarrier x) (min_le_right _ _)

theorem InWaveTrapSet.tendsto_atTop_zero
    {κ M : ℝ} {u : ℝ → ℝ}
    (hκ : 0 < κ) (h : InWaveTrapSet κ M u) :
    Tendsto u atTop (𝓝 0) := by
  have hupper : Tendsto (fun x : ℝ => Real.exp (-κ * x)) atTop (𝓝 0) := by
    convert expDecay_tendsto_atTop hκ using 1
    ext x
    simp [expDecay]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hupper (fun x => h.nonneg x) (fun x => h.le_exp x)

theorem InWaveTrapSet.le_one_of_M_le_one {κ M : ℝ} {u : ℝ → ℝ}
    (h : InWaveTrapSet κ M u) (hM : M ≤ 1) (x : ℝ) :
    u x ≤ 1 :=
  le_trans (h.le_M x) hM

theorem InWaveTrapSet.rpow_le_M
    {κ M : ℝ} {u : ℝ → ℝ} {a : ℝ}
    (h : InWaveTrapSet κ M u) (ha : 0 ≤ a) (x : ℝ) :
    (u x) ^ a ≤ M ^ a :=
  Real.rpow_le_rpow (h.nonneg x) (h.le_M x) ha

theorem InWaveTrapSet.rpow_le_exp
    {κ M : ℝ} {u : ℝ → ℝ} {a : ℝ}
    (h : InWaveTrapSet κ M u) (ha : 0 ≤ a) (x : ℝ) :
    (u x) ^ a ≤ (Real.exp (-κ * x)) ^ a :=
  Real.rpow_le_rpow (h.nonneg x) (h.le_exp x) ha

theorem frozenElliptic_nonneg_of_inWaveTrapSet
    (p : CMParams) {κ M : ℝ} {u : ℝ → ℝ}
    (hu : InWaveTrapSet κ M u) (x : ℝ) :
    0 ≤ frozenElliptic p u x :=
  frozenElliptic_nonneg p hu.nonneg x

theorem frozenElliptic_le_rpow_of_inWaveTrapSet
    (p : CMParams) {κ M : ℝ} {u : ℝ → ℝ}
    (hM : 0 < M) (hu : InWaveTrapSet κ M u) (x : ℝ) :
    frozenElliptic p u x ≤ M ^ p.γ :=
  frozenElliptic_le_of_rpow_le p (Real.rpow_nonneg hM.le p.γ)
    hu.cunif_bdd.1 hu.nonneg
    (fun y => hu.rpow_le_M (by linarith [p.hγ]) y) x

theorem paperWaveOperator_const_nonpos_neg
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hχ : p.χ ≤ 0) (hα : p.α ≤ p.m + p.γ - 1)
    (_hκ : 0 < κ) (hM : 1 ≤ M)
    (hu : InWaveTrapSet κ M u) (x : ℝ) :
    paperWaveOperator p c u (fun _ => M) x ≤ 0 := by
  rw [paperWaveOperator_const_eq p hu.cunif_bdd hu.nonneg x]
  have hM_pos : 0 < M := by linarith
  have hV_le : frozenElliptic p u x ≤ M ^ p.γ :=
    frozenElliptic_le_of_rpow_le p
      (Real.rpow_nonneg hM_pos.le p.γ) hu.cunif_bdd.1 hu.nonneg
      (fun y => hu.rpow_le_M (by linarith [p.hγ]) y) x
  have hchem : -p.χ * M ^ (p.m - 1) * frozenElliptic p u x ≤
      -p.χ * M ^ (p.m + p.γ - 1) := by
    have h1 : 0 ≤ -p.χ := by linarith
    have h2 : 0 ≤ M ^ (p.m - 1) := Real.rpow_nonneg hM_pos.le _
    have h3 : M ^ (p.m - 1) * frozenElliptic p u x ≤
        M ^ (p.m - 1) * M ^ p.γ :=
      mul_le_mul_of_nonneg_left hV_le h2
    have h4 : M ^ (p.m - 1) * M ^ p.γ = M ^ (p.m + p.γ - 1) := by
      rw [← Real.rpow_add hM_pos]
      congr 1; ring
    calc -p.χ * M ^ (p.m - 1) * frozenElliptic p u x
          = -p.χ * (M ^ (p.m - 1) * frozenElliptic p u x) := by ring
      _ ≤ -p.χ * (M ^ (p.m - 1) * M ^ p.γ) :=
            mul_le_mul_of_nonneg_left h3 h1
      _ = -p.χ * M ^ (p.m + p.γ - 1) := by rw [h4]
  have hα_le : M ^ p.α ≤ M ^ (p.m + p.γ - 1) :=
    Real.rpow_le_rpow_of_exponent_le hM hα
  have hlogistic : M ^ p.α ≥ 1 :=
    Real.one_le_rpow hM (by linarith [p.hα])
  apply mul_nonpos_of_nonneg_of_nonpos hM_pos.le
  nlinarith

theorem one_le_one_sub_chi_mul_M_rpow_alpha
    (p : CMParams) {M : ℝ} (hχ : p.χ < 1)
    (hM : 0 ≤ M)
    (hMchi : (1 / (1 - p.χ)) ^ (1 / p.α) ≤ M) :
    1 ≤ (1 - p.χ) * M ^ p.α := by
  have _ := hM
  have hden_pos : 0 < 1 - p.χ := by linarith
  have hbase_pos : 0 < 1 / (1 - p.χ) := div_pos one_pos hden_pos
  have hα_pos : 0 < p.α := lt_of_lt_of_le one_pos p.hα
  have hpow_le :
      (1 / (1 - p.χ)) ≤ M ^ p.α := by
    calc
      1 / (1 - p.χ)
          = ((1 / (1 - p.χ)) ^ (1 / p.α)) ^ p.α := by
              rw [← Real.rpow_mul hbase_pos.le]
              have hα_ne : p.α ≠ 0 := ne_of_gt hα_pos
              have hmul_exp : (1 / p.α) * p.α = 1 := by
                field_simp [hα_ne]
              rw [hmul_exp, Real.rpow_one]
      _ ≤ M ^ p.α :=
          Real.rpow_le_rpow
            (Real.rpow_nonneg hbase_pos.le _) hMchi
            (le_of_lt hα_pos)
  have hmul := mul_le_mul_of_nonneg_left hpow_le hden_pos.le
  have hleft : (1 - p.χ) * (1 / (1 - p.χ)) = 1 := by
    field_simp [ne_of_gt hden_pos]
  nlinarith

theorem paperWaveOperator_const_nonpos_pos
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hχ_nonneg : 0 ≤ p.χ) (hχ : p.χ < chiStar p)
    (hα : p.α = p.m + p.γ - 1)
    (hM : 1 ≤ M)
    (hMchi : (1 / (1 - p.χ)) ^ (1 / p.α) ≤ M)
    (hu : InWaveTrapSet κ M u) (x : ℝ) :
    paperWaveOperator p c u (fun _ => M) x ≤ 0 := by
  rw [paperWaveOperator_const_eq p hu.cunif_bdd hu.nonneg x]
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one hM
  have hχ_lt_one : p.χ < 1 := lt_of_lt_of_le hχ (chiStar_le_one p)
  have hmain :
      1 ≤ (1 - p.χ) * M ^ p.α :=
    one_le_one_sub_chi_mul_M_rpow_alpha p hχ_lt_one hM_nonneg hMchi
  have hV_nonneg : 0 ≤ frozenElliptic p u x :=
    frozenElliptic_nonneg p hu.nonneg x
  have hpow_nonneg : 0 ≤ M ^ (p.m - 1) :=
    Real.rpow_nonneg hM_nonneg (p.m - 1)
  have hVterm :
      -p.χ * M ^ (p.m - 1) * frozenElliptic p u x ≤ 0 := by
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hχ_nonneg) hpow_nonneg)
      hV_nonneg
  have hpow_eq : M ^ (p.m + p.γ - 1) = M ^ p.α := by
    rw [hα]
  have hinside :
      1 - p.χ * M ^ (p.m - 1) * frozenElliptic p u x -
          (M ^ p.α - p.χ * M ^ (p.m + p.γ - 1)) ≤ 0 := by
    rw [hpow_eq]
    nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos hM_nonneg hinside

theorem paperWaveOperator_upperBarrier_const_region_eq
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    {x : ℝ} (hx : M < Real.exp (-κ * x)) :
    paperWaveOperator p c u (upperBarrier κ M) x =
      M * (1 - p.χ * M ^ (p.m - 1) * frozenElliptic p u x
        - (M ^ p.α - p.χ * M ^ (p.m + p.γ - 1))) := by
  unfold paperWaveOperator
  rw [upperBarrier_iteratedDeriv_two_eq_zero_of_const_lt hx,
    upperBarrier_deriv_eq_zero_of_const_lt hx,
    upperBarrier_eq_M_of_le_exp (le_of_lt hx)]
  ring

theorem paperWaveOperator_upperBarrier_const_region_nonpos_neg
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hχ : p.χ ≤ 0) (hα : p.α ≤ p.m + p.γ - 1)
    (hκ : 0 < κ) (hM : 1 ≤ M)
    (hu : InWaveTrapSet κ M u) {x : ℝ}
    (hx : M < Real.exp (-κ * x)) :
    paperWaveOperator p c u (upperBarrier κ M) x ≤ 0 := by
  have hconst := paperWaveOperator_const_nonpos_neg
    p (c := c) hχ hα hκ hM hu x
  rw [paperWaveOperator_const_eq p hu.cunif_bdd hu.nonneg x] at hconst
  rw [paperWaveOperator_upperBarrier_const_region_eq p hx]
  exact hconst

theorem paperWaveOperator_upperBarrier_const_region_nonpos_pos
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hχ_nonneg : 0 ≤ p.χ) (hχ : p.χ < chiStar p)
    (hα : p.α = p.m + p.γ - 1)
    (hM : 1 ≤ M)
    (hMchi : (1 / (1 - p.χ)) ^ (1 / p.α) ≤ M)
    (hu : InWaveTrapSet κ M u) {x : ℝ}
    (hx : M < Real.exp (-κ * x)) :
    paperWaveOperator p c u (upperBarrier κ M) x ≤ 0 := by
  have hconst := paperWaveOperator_const_nonpos_pos
    p (c := c) hχ_nonneg hχ hα hM hMchi hu x
  rw [paperWaveOperator_const_eq p hu.cunif_bdd hu.nonneg x] at hconst
  rw [paperWaveOperator_upperBarrier_const_region_eq p hx]
  exact hconst

theorem paperWaveOperator_upperBarrier_exp_region_eq_of_kappa_speed
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hκ : κ ≠ 0) (hc : c = κ + κ⁻¹)
    {x : ℝ} (hx : Real.exp (-κ * x) < M) :
    paperWaveOperator p c u (upperBarrier κ M) x =
      -expDecay κ x * (expDecay κ x) ^ p.α
        - p.χ * p.m * (expDecay κ x) ^ (p.m - 1) *
          deriv (frozenElliptic p u) x * (-κ * expDecay κ x)
        + expDecay κ x *
          (-p.χ * (expDecay κ x) ^ (p.m - 1) *
            frozenElliptic p u x
          + p.χ * (expDecay κ x) ^ (p.m + p.γ - 1)) := by
  unfold paperWaveOperator
  rw [upperBarrier_iteratedDeriv_two_eq_exp_of_lt hx,
    upperBarrier_deriv_eq_exp_of_lt hx,
    upperBarrier_eq_exp_of_exp_le (le_of_lt hx)]
  simp only [expDecay]
  have hexp : Real.exp (-κ * x) = Real.exp (-(κ * x)) := by
    congr 1
    ring
  rw [hexp]
  have hlin :
      κ ^ 2 * Real.exp (-(κ * x)) + c * (-κ * Real.exp (-(κ * x))) +
          Real.exp (-(κ * x)) = 0 := by
    have h := expDecay_linear_part_eq_of_kappa_speed
      (κ := κ) (c := c) (x := x) hκ hc
    simpa [expDecay, expDecay_iteratedDeriv_two, expDecay_deriv] using h
  nlinarith

theorem paperWaveOperator_upperBarrier_exp_region_nonpos_of_dominance
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hκ : κ ≠ 0) (hc : c = κ + κ⁻¹)
    {x : ℝ} (hx : Real.exp (-κ * x) < M)
    (hdom :
      -p.χ * p.m * (expDecay κ x) ^ (p.m - 1) *
          deriv (frozenElliptic p u) x * (-κ * expDecay κ x)
        + expDecay κ x *
          (-p.χ * (expDecay κ x) ^ (p.m - 1) *
            frozenElliptic p u x
          + p.χ * (expDecay κ x) ^ (p.m + p.γ - 1)) ≤
        expDecay κ x * (expDecay κ x) ^ p.α) :
    paperWaveOperator p c u (upperBarrier κ M) x ≤ 0 := by
  rw [paperWaveOperator_upperBarrier_exp_region_eq_of_kappa_speed p hκ hc hx]
  nlinarith

theorem InWaveTrapSet.zero {κ M : ℝ} (hM : 0 ≤ M) :
    InWaveTrapSet κ M (fun _ : ℝ => (0 : ℝ)) := by
  refine ⟨IsCUnifBdd.zero, ?_⟩
  intro x
  exact ⟨le_rfl, upperBarrier_nonneg hM x⟩

theorem upperBarrier_mem_InWaveTrapSet {κ M : ℝ} (hM : 0 ≤ M) :
    InWaveTrapSet κ M (upperBarrier κ M) := by
  refine ⟨upperBarrier_cunif_bdd hM, ?_⟩
  intro x
  exact ⟨upperBarrier_nonneg hM x, le_rfl⟩

theorem frozenWaveOperator_upperBarrier_const_region_nonpos_neg_one_forces_source_bound
    (p : CMParams) {c κ : ℝ} {u : ℝ → ℝ}
    (hχ : p.χ < 0) (hu : InWaveTrapSet κ 1 u)
    {x : ℝ} (hx : (1 : ℝ) < Real.exp (-κ * x))
    (hop : frozenWaveOperator p c u (upperBarrier κ 1) x ≤ 0) :
    frozenElliptic p u x ≤ (u x) ^ p.γ := by
  rw [frozenWaveOperator_upperBarrier_const_region_eq p hu.cunif_bdd hu.nonneg hx] at hop
  simp only [Real.one_rpow, one_mul, sub_self, mul_zero, add_zero] at hop
  have hnegχ_pos : 0 < -p.χ := by linarith
  have hdiff_nonpos :
      frozenElliptic p u x - (u x) ^ p.γ ≤ 0 := by
    nlinarith
  exact sub_nonpos.mp hdiff_nonpos

theorem frozenWaveOperator_upperBarrier_const_region_nonpos_pos
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hχ_nonneg : 0 ≤ p.χ) (hχ : p.χ < chiStar p)
    (hα : p.α = p.m + p.γ - 1)
    (hM : 1 ≤ M)
    (hMchi : (1 / (1 - p.χ)) ^ (1 / p.α) ≤ M)
    (hu : InWaveTrapSet κ M u) {x : ℝ}
    (hx : M < Real.exp (-κ * x)) :
    frozenWaveOperator p c u (upperBarrier κ M) x ≤ 0 := by
  rw [frozenWaveOperator_upperBarrier_const_region_eq p hu.cunif_bdd hu.nonneg hx]
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one hM
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hχ_lt_one : p.χ < 1 := lt_of_lt_of_le hχ (chiStar_le_one p)
  have hmain :
      1 ≤ (1 - p.χ) * M ^ p.α :=
    one_le_one_sub_chi_mul_M_rpow_alpha p hχ_lt_one hM_nonneg hMchi
  have hV_nonneg : 0 ≤ frozenElliptic p u x :=
    frozenElliptic_nonneg p hu.nonneg x
  have huγ_le_Mγ : (u x) ^ p.γ ≤ M ^ p.γ :=
    hu.rpow_le_M (by linarith [p.hγ]) x
  have hMm_nonneg : 0 ≤ M ^ p.m := Real.rpow_nonneg hM_nonneg _
  have hchem_le :
      -p.χ * (M ^ p.m *
          (frozenElliptic p u x - (u x) ^ p.γ)) ≤
        p.χ * (M ^ (p.m + p.γ)) := by
    have hdrop :
        -p.χ * (M ^ p.m *
            (frozenElliptic p u x - (u x) ^ p.γ)) ≤
          p.χ * (M ^ p.m * (u x) ^ p.γ) := by
      have hleft_nonpos :
          -p.χ * (M ^ p.m * frozenElliptic p u x) ≤ 0 := by
        exact mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hχ_nonneg)
          (mul_nonneg hMm_nonneg hV_nonneg)
      nlinarith
    have hsource :
        p.χ * (M ^ p.m * (u x) ^ p.γ) ≤
          p.χ * (M ^ p.m * M ^ p.γ) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left huγ_le_Mγ hMm_nonneg) hχ_nonneg
    have hpow :
        M ^ p.m * M ^ p.γ = M ^ (p.m + p.γ) := by
      rw [← Real.rpow_add hM_pos]
    calc
      -p.χ * (M ^ p.m *
          (frozenElliptic p u x - (u x) ^ p.γ))
          ≤ p.χ * (M ^ p.m * (u x) ^ p.γ) := hdrop
      _ ≤ p.χ * (M ^ p.m * M ^ p.γ) := hsource
      _ = p.χ * M ^ (p.m + p.γ) := by rw [hpow]
  have hpow_succ :
      M ^ (p.m + p.γ) = M * M ^ p.α := by
    rw [hα]
    calc
      M ^ (p.m + p.γ) = M ^ (1 + (p.m + p.γ - 1)) := by
        congr 1
        ring
      _ = M ^ (1 : ℝ) * M ^ (p.m + p.γ - 1) := by
        rw [Real.rpow_add hM_pos]
      _ = M * M ^ (p.m + p.γ - 1) := by
        rw [Real.rpow_one]
  have hlog_chem :
      M * (1 - M ^ p.α) + p.χ * M ^ (p.m + p.γ) ≤ 0 := by
    rw [hpow_succ]
    nlinarith
  linarith

theorem lowerBarrierPlateau_mem_InWaveTrapSet_exp_xplus
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    InWaveTrapSet κ
      (Real.exp (-κ * lowerBarrierXPlus κ κtilde D))
      (lowerBarrierPlateau κ κtilde D) := by
  refine ⟨lowerBarrierPlateau_cunif_bdd hκ hgap hD, ?_⟩
  intro x
  refine ⟨(lowerBarrierPlateau_pos hκ hgap hD x).le, ?_⟩
  exact le_min
    (lowerBarrierPlateau_le_exp_xplus hκ.le hD.le x)
    (lowerBarrierPlateau_le_exp hκ.le hD.le x)

theorem InWaveTrapSet.convex_combo
    {κ M : ℝ} {u v : ℝ → ℝ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hu : InWaveTrapSet κ M u) (hv : InWaveTrapSet κ M v) :
    InWaveTrapSet κ M (fun x => θ * u x + (1 - θ) * v x) := by
  refine ⟨IsCUnifBdd.convex_combo hθ0 hθ1 hu.cunif_bdd hv.cunif_bdd, ?_⟩
  intro x
  constructor
  · exact add_nonneg
      (mul_nonneg hθ0 (hu.nonneg x))
      (mul_nonneg (sub_nonneg.mpr hθ1) (hv.nonneg x))
  · calc
      θ * u x + (1 - θ) * v x ≤
          θ * upperBarrier κ M x + (1 - θ) * upperBarrier κ M x :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hu.le_upperBarrier x) hθ0)
          (mul_le_mul_of_nonneg_left (hv.le_upperBarrier x) (sub_nonneg.mpr hθ1))
      _ = upperBarrier κ M x := by ring

theorem InWaveTrapSet.mono_M
    {κ M₁ M₂ : ℝ} {u : ℝ → ℝ}
    (hM : M₁ ≤ M₂) (h : InWaveTrapSet κ M₁ u) :
    InWaveTrapSet κ M₂ u := by
  refine ⟨h.cunif_bdd, ?_⟩
  intro x
  exact
    ⟨h.nonneg x,
      le_trans (h.le_upperBarrier x) (upperBarrier_mono_M hM x)⟩

theorem lowerBarrierPlateau_mem_InWaveTrapSet_of_exp_xplus_le
    {κ κtilde D M : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hD : 0 < D)
    (hM : Real.exp (-κ * lowerBarrierXPlus κ κtilde D) ≤ M) :
    InWaveTrapSet κ M (lowerBarrierPlateau κ κtilde D) :=
  InWaveTrapSet.mono_M hM
    (lowerBarrierPlateau_mem_InWaveTrapSet_exp_xplus hκ hgap hD)

theorem lowerBarrierPlateau_mem_InMonotoneWaveTrapSet_of_exp_xplus_le
    {κ κtilde D M : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hD : 0 < D)
    (hM : Real.exp (-κ * lowerBarrierXPlus κ κtilde D) ≤ M) :
    InMonotoneWaveTrapSet κ M (lowerBarrierPlateau κ κtilde D) :=
  ⟨lowerBarrierPlateau_mem_InWaveTrapSet_of_exp_xplus_le hκ hgap hD hM,
    lowerBarrierPlateau_antitone hκ hgap hD⟩

theorem InWaveTrapSet.set_convex (κ M : ℝ) :
    Convex ℝ {u : ℝ → ℝ | InWaveTrapSet κ M u} := by
  rw [convex_iff_add_mem]
  intro u hu v hv a b ha hb hab
  have ha_le_one : a ≤ 1 := by nlinarith
  have hb_eq : b = 1 - a := by linarith
  have hfun : (a • u + b • v) = fun x => a * u x + (1 - a) * v x := by
    ext x
    simp [hb_eq, smul_eq_mul]
  change InWaveTrapSet κ M (a • u + b • v)
  rw [hfun]
  exact InWaveTrapSet.convex_combo ha ha_le_one hu hv

theorem InMonotoneWaveTrapSet.trap
    {κ M : ℝ} {u : ℝ → ℝ}
    (h : InMonotoneWaveTrapSet κ M u) :
    InWaveTrapSet κ M u :=
  h.1

theorem InMonotoneWaveTrapSet.antitone
    {κ M : ℝ} {u : ℝ → ℝ}
    (h : InMonotoneWaveTrapSet κ M u) :
    Antitone u :=
  h.2

theorem InMonotoneWaveTrapSet.deriv_nonpos
    {κ M : ℝ} {u : ℝ → ℝ}
    (h : InMonotoneWaveTrapSet κ M u) (x : ℝ) :
    deriv u x ≤ 0 :=
  h.antitone.deriv_nonpos

theorem InMonotoneWaveTrapSet.nonneg
    {κ M : ℝ} {u : ℝ → ℝ}
    (h : InMonotoneWaveTrapSet κ M u) (x : ℝ) :
    0 ≤ u x :=
  h.trap.nonneg x

theorem InMonotoneWaveTrapSet.le_upperBarrier
    {κ M : ℝ} {u : ℝ → ℝ}
    (h : InMonotoneWaveTrapSet κ M u) (x : ℝ) :
    u x ≤ upperBarrier κ M x :=
  h.trap.le_upperBarrier x

theorem InMonotoneWaveTrapSet.le_M
    {κ M : ℝ} {u : ℝ → ℝ}
    (h : InMonotoneWaveTrapSet κ M u) (x : ℝ) :
    u x ≤ M :=
  h.trap.le_M x

theorem InMonotoneWaveTrapSet.le_exp
    {κ M : ℝ} {u : ℝ → ℝ}
    (h : InMonotoneWaveTrapSet κ M u) (x : ℝ) :
    u x ≤ Real.exp (-κ * x) :=
  h.trap.le_exp x

theorem InMonotoneWaveTrapSet.tendsto_atTop_zero
    {κ M : ℝ} {u : ℝ → ℝ}
    (hκ : 0 < κ) (h : InMonotoneWaveTrapSet κ M u) :
    Tendsto u atTop (𝓝 0) :=
  h.trap.tendsto_atTop_zero hκ

theorem InMonotoneWaveTrapSet.le_one_of_M_le_one
    {κ M : ℝ} {u : ℝ → ℝ}
    (h : InMonotoneWaveTrapSet κ M u) (hM : M ≤ 1) (x : ℝ) :
    u x ≤ 1 :=
  h.trap.le_one_of_M_le_one hM x

theorem InMonotoneWaveTrapSet.zero {κ M : ℝ} (hM : 0 ≤ M) :
    InMonotoneWaveTrapSet κ M (fun _ : ℝ => (0 : ℝ)) := by
  exact ⟨InWaveTrapSet.zero hM, antitone_const⟩

theorem upperBarrier_mem_InMonotoneWaveTrapSet
    {κ M : ℝ} (hκ : 0 ≤ κ) (hM : 0 ≤ M) :
    InMonotoneWaveTrapSet κ M (upperBarrier κ M) := by
  exact ⟨upperBarrier_mem_InWaveTrapSet hM, upperBarrier_antitone hκ⟩

theorem InMonotoneWaveTrapSet.convex_combo
    {κ M : ℝ} {u v : ℝ → ℝ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hu : InMonotoneWaveTrapSet κ M u)
    (hv : InMonotoneWaveTrapSet κ M v) :
    InMonotoneWaveTrapSet κ M
      (fun x => θ * u x + (1 - θ) * v x) := by
  refine
    ⟨InWaveTrapSet.convex_combo hθ0 hθ1 hu.trap hv.trap, ?_⟩
  intro x y hxy
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hu.antitone hxy) hθ0)
    (mul_le_mul_of_nonneg_left (hv.antitone hxy) (sub_nonneg.mpr hθ1))

theorem InMonotoneWaveTrapSet.set_convex (κ M : ℝ) :
    Convex ℝ {u : ℝ → ℝ | InMonotoneWaveTrapSet κ M u} := by
  rw [convex_iff_add_mem]
  intro u hu v hv a b ha hb hab
  have ha_le_one : a ≤ 1 := by nlinarith
  have hb_eq : b = 1 - a := by linarith
  have hfun : (a • u + b • v) = fun x => a * u x + (1 - a) * v x := by
    ext x
    simp [hb_eq, smul_eq_mul]
  change InMonotoneWaveTrapSet κ M (a • u + b • v)
  rw [hfun]
  exact InMonotoneWaveTrapSet.convex_combo ha ha_le_one hu hv

/-- Local-uniform convergence on compact intervals of the line.  This is the
topology used in the Schauder step of the traveling-wave construction. -/
def LocallyUniformConverges
    (fs : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ R > 0, ∀ ε > 0,
    ∀ᶠ n in atTop, ∀ x : ℝ, x ∈ Set.Icc (-R) R → |fs n x - f x| < ε

theorem LocallyUniformConverges.tendsto_at
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : LocallyUniformConverges fs f) (x : ℝ) :
    Tendsto (fun n : ℕ => fs n x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := |x| + 1
  have hR : 0 < R := by
    dsimp [R]
    nlinarith [abs_nonneg x]
  have hxR : x ∈ Set.Icc (-R) R := by
    have hxabs : |x| ≤ R := by
      dsimp [R]
      nlinarith [abs_nonneg x]
    exact abs_le.mp hxabs
  rcases (eventually_atTop.1 (h R hR ε hε)) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  simpa [Real.dist_eq] using hN n hn x hxR

theorem LocallyUniformConverges.unique
    {fs : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : LocallyUniformConverges fs f)
    (hg : LocallyUniformConverges fs g) :
    f = g := by
  funext x
  exact tendsto_nhds_unique (hf.tendsto_at x) (hg.tendsto_at x)

theorem LocallyUniformConverges.comp_strictMono
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {subseq : ℕ → ℕ}
    (h : LocallyUniformConverges fs f) (hsubseq : StrictMono subseq) :
    LocallyUniformConverges (fun n => fs (subseq n)) f := by
  intro R hR ε hε
  exact hsubseq.tendsto_atTop.eventually (h R hR ε hε)

theorem LocallyUniformConverges.le_of_forall_le
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {b x : ℝ}
    (h : LocallyUniformConverges fs f)
    (hle : ∀ n, fs n x ≤ b) :
    f x ≤ b :=
  le_of_tendsto' (h.tendsto_at x) hle

theorem LocallyUniformConverges.nonneg_of_forall_nonneg
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {x : ℝ}
    (h : LocallyUniformConverges fs f)
    (hnonneg : ∀ n, 0 ≤ fs n x) :
    0 ≤ f x :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds (h.tendsto_at x) hnonneg

theorem LocallyUniformConverges.antitone_of_forall_antitone
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : LocallyUniformConverges fs f)
    (hanti : ∀ n, Antitone (fs n)) :
    Antitone f := by
  intro x y hxy
  exact le_of_tendsto_of_tendsto'
    (h.tendsto_at y) (h.tendsto_at x) (fun n => hanti n hxy)

/-- Sequential continuity of a wave map in the local-uniform topology, restricted
to a trapping set. -/
def LocalUniformContinuousOn
    (trap : (ℝ → ℝ) → Prop) (Tmap : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ (seq : ℕ → ℝ → ℝ) (u : ℝ → ℝ),
    (∀ n, trap (seq n)) →
      trap u →
        LocallyUniformConverges seq u →
          LocallyUniformConverges (fun n => Tmap (seq n)) (Tmap u)

theorem LocalUniformContinuousOn.fixed_of_common_limit
    {trap : (ℝ → ℝ) → Prop} {Tmap : (ℝ → ℝ) → ℝ → ℝ}
    (hcont : LocalUniformContinuousOn trap Tmap)
    {seq : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (hseq : ∀ n, trap (seq n)) (hu : trap u)
    (hconv : LocallyUniformConverges seq u)
    (himage : LocallyUniformConverges (fun n => Tmap (seq n)) u) :
    Tmap u = u := by
  have hT :
      LocallyUniformConverges (fun n => Tmap (seq n)) (Tmap u) :=
    hcont seq u hseq hu hconv
  exact hT.unique himage

/-- A sequence is locally-uniformly asymptotically fixed by `Tmap`. -/
def LocallyUniformApproxFixed
    (Tmap : (ℝ → ℝ) → ℝ → ℝ) (seq : ℕ → ℝ → ℝ) : Prop :=
  ∀ R > 0, ∀ ε > 0,
    ∀ᶠ n in atTop, ∀ x : ℝ, x ∈ Set.Icc (-R) R →
      |Tmap (seq n) x - seq n x| < ε

/-- Sequential compactness of the range of a wave map in the local-uniform
topology, restricted to a trapping set. -/
def LocalUniformSequentiallyCompactRange
    (trap : (ℝ → ℝ) → Prop) (Tmap : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ seq : ℕ → ℝ → ℝ,
    (∀ n, trap (seq n)) →
      ∃ subseq : ℕ → ℕ, StrictMono subseq ∧
        ∃ U : ℝ → ℝ,
          trap U ∧
            LocallyUniformConverges (fun n => Tmap (seq (subseq n))) U

theorem LocalUniformSequentiallyCompactRange.exists_fixed_of_approx_fixed
    {trap : (ℝ → ℝ) → Prop} {Tmap : (ℝ → ℝ) → ℝ → ℝ}
    (hcompact : LocalUniformSequentiallyCompactRange trap Tmap)
    (hcont : LocalUniformContinuousOn trap Tmap)
    {seq : ℕ → ℝ → ℝ}
    (hseq : ∀ n, trap (seq n))
    (happrox : LocallyUniformApproxFixed Tmap seq) :
    ∃ U : ℝ → ℝ, trap U ∧ Tmap U = U := by
  rcases hcompact seq hseq with ⟨subseq, hsubseq, U, hU, hconv_image⟩
  have hconv_seq :
      LocallyUniformConverges (fun n => seq (subseq n)) U := by
    intro R hR ε hε
    have hε2 : 0 < ε / 2 := by linarith
    have happrox_sub :
        ∀ᶠ n in atTop, ∀ x : ℝ, x ∈ Set.Icc (-R) R →
          |Tmap (seq (subseq n)) x - seq (subseq n) x| < ε / 2 :=
      hsubseq.tendsto_atTop.eventually (happrox R hR (ε / 2) hε2)
    filter_upwards [hconv_image R hR (ε / 2) hε2, happrox_sub] with n himg happ
    intro x hx
    have hsplit :
        seq (subseq n) x - U x =
          (seq (subseq n) x - Tmap (seq (subseq n)) x) +
            (Tmap (seq (subseq n)) x - U x) := by
      ring_nf
    have hleft :
        |seq (subseq n) x - Tmap (seq (subseq n)) x| < ε / 2 := by
      simpa [abs_sub_comm] using happ x hx
    have hsum :
        |seq (subseq n) x - U x| <
          ε / 2 + ε / 2 := by
      rw [hsplit]
      exact lt_of_le_of_lt (abs_add_le _ _)
        (add_lt_add hleft (himg x hx))
    simpa using hsum
  exact
    ⟨U, hU,
      hcont.fixed_of_common_limit
        (seq := fun n => seq (subseq n)) (u := U)
        (fun n => hseq (subseq n)) hU hconv_seq hconv_image⟩
end

end Chemotaxis.Paper1
