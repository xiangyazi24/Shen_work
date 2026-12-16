import Chemotaxis.Paper1.WaveLemma42Paper
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Chemotaxis.Paper1

open Filter Topology MeasureTheory Real Set

noncomputable section

namespace Chemotaxis.Paper1

/-!
Paper operator term convergence on compact intervals.

This file keeps the analytic convergence input explicit: once the four
expanded paper-wave terms converge locally uniformly, the whole paper operator
converges locally uniformly.  The input expected from the Green/compactness
layer is exactly `PaperWaveOperatorTermConvergence`.
-/

namespace LocallyUniformConverges

theorem const (f : ℝ → ℝ) :
    LocallyUniformConverges (fun _ => f) f := by
  intro R hR ε hε
  exact Eventually.of_forall fun _ x _ => by simpa using hε

theorem tendstoLocallyUniformlyOn_univ
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : LocallyUniformConverges fs f) :
    TendstoLocallyUniformlyOn fs f atTop (Set.univ : Set ℝ) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x _hx
  let R : ℝ := |x| + 1
  have hR : 0 < R := by
    dsimp [R]
    nlinarith [abs_nonneg x]
  refine ⟨Metric.ball x 1, ?_, ?_⟩
  · simpa [nhdsWithin_univ] using Metric.ball_mem_nhds x zero_lt_one
  filter_upwards [h R hR ε hε] with n hn
  intro y hy
  have hy_dist : |y - x| < 1 := by
    simpa [Real.dist_eq] using hy
  have hy_abs_lt : |y| < R := by
    have htri : |y| ≤ |y - x| + |x| := by
      calc
        |y| = |(y - x) + x| := by ring_nf
        _ ≤ |y - x| + |x| := abs_add_le _ _
    calc
      |y| ≤ |y - x| + |x| := htri
      _ < 1 + |x| := by linarith
      _ = R := by ring
  have hyR : y ∈ Set.Icc (-R) R := abs_le.mp hy_abs_lt.le
  simpa [Real.dist_eq, abs_sub_comm] using hn y hyR

theorem add {fs gs : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : LocallyUniformConverges fs f)
    (hg : LocallyUniformConverges gs g) :
    LocallyUniformConverges (fun n x => fs n x + gs n x)
      (fun x => f x + g x) := by
  intro R hR ε hε
  have hε2 : 0 < ε / 2 := by linarith
  filter_upwards [hf R hR (ε / 2) hε2, hg R hR (ε / 2) hε2] with n hfn hgn
  intro x hx
  have hf' := hfn x hx
  have hg' := hgn x hx
  calc
    |(fs n x + gs n x) - (f x + g x)|
        = |(fs n x - f x) + (gs n x - g x)| := by ring_nf
    _ ≤ |fs n x - f x| + |gs n x - g x| := abs_add_le _ _
    _ < ε := by linarith

theorem neg {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : LocallyUniformConverges fs f) :
    LocallyUniformConverges (fun n x => -fs n x) (fun x => -f x) := by
  intro R hR ε hε
  filter_upwards [hf R hR ε hε] with n hn
  intro x hx
  calc
    |-fs n x - -f x| = |-(fs n x - f x)| := by ring_nf
    _ = |fs n x - f x| := abs_neg _
    _ < ε := hn x hx

theorem sub {fs gs : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : LocallyUniformConverges fs f)
    (hg : LocallyUniformConverges gs g) :
    LocallyUniformConverges (fun n x => fs n x - gs n x)
      (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem const_mul (a : ℝ) {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : LocallyUniformConverges fs f) :
    LocallyUniformConverges (fun n x => a * fs n x) (fun x => a * f x) := by
  intro R hR ε hε
  let δ : ℝ := ε / (|a| + 1)
  have hden : 0 < |a| + 1 := by nlinarith [abs_nonneg a]
  have hδ : 0 < δ := div_pos hε hden
  filter_upwards [hf R hR δ hδ] with n hn
  intro x hx
  have hsmall := hn x hx
  have hle : |a| * |fs n x - f x| ≤ |a| * δ :=
    mul_le_mul_of_nonneg_left hsmall.le (abs_nonneg a)
  have hlt : |a| * δ < (|a| + 1) * δ :=
    mul_lt_mul_of_pos_right (by linarith) hδ
  calc
    |a * fs n x - a * f x| = |a| * |fs n x - f x| := by
      rw [← mul_sub, abs_mul]
    _ < (|a| + 1) * δ := lt_of_le_of_lt hle hlt
    _ = ε := by
      unfold δ
      field_simp [ne_of_gt hden]

theorem const_sub {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (a : ℝ)
    (hf : LocallyUniformConverges fs f) :
    LocallyUniformConverges (fun n x => a - fs n x) (fun x => a - f x) := by
  have hconst : LocallyUniformConverges (fun _ x => a) (fun x => a) := by
    intro R hR ε hε
    exact Eventually.of_forall fun _ x _ => by simpa using hε
  exact hconst.sub hf

end LocallyUniformConverges

def LocallyBoundedOnCompacts (f : ℝ → ℝ) : Prop :=
  ∀ R > 0, ∃ B, 0 ≤ B ∧ ∀ x, x ∈ Set.Icc (-R) R → |f x| ≤ B

namespace LocallyBoundedOnCompacts

theorem const (a : ℝ) : LocallyBoundedOnCompacts (fun _ => a) := by
  intro R hR
  exact ⟨|a|, abs_nonneg a, fun _ _ => le_rfl⟩

theorem add {f g : ℝ → ℝ}
    (hf : LocallyBoundedOnCompacts f) (hg : LocallyBoundedOnCompacts g) :
    LocallyBoundedOnCompacts (fun x => f x + g x) := by
  intro R hR
  obtain ⟨Bf, hBf0, hBf⟩ := hf R hR
  obtain ⟨Bg, hBg0, hBg⟩ := hg R hR
  refine ⟨Bf + Bg, by linarith, ?_⟩
  intro x hx
  calc
    |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ Bf + Bg := add_le_add (hBf x hx) (hBg x hx)

theorem neg {f : ℝ → ℝ} (hf : LocallyBoundedOnCompacts f) :
    LocallyBoundedOnCompacts (fun x => -f x) := by
  intro R hR
  obtain ⟨B, hB0, hB⟩ := hf R hR
  exact ⟨B, hB0, fun x hx => by simpa using hB x hx⟩

theorem sub {f g : ℝ → ℝ}
    (hf : LocallyBoundedOnCompacts f) (hg : LocallyBoundedOnCompacts g) :
    LocallyBoundedOnCompacts (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem const_mul (a : ℝ) {f : ℝ → ℝ}
    (hf : LocallyBoundedOnCompacts f) :
    LocallyBoundedOnCompacts (fun x => a * f x) := by
  intro R hR
  obtain ⟨B, hB0, hB⟩ := hf R hR
  refine ⟨|a| * B, mul_nonneg (abs_nonneg a) hB0, ?_⟩
  intro x hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hB x hx) (abs_nonneg a)

theorem mul {f g : ℝ → ℝ}
    (hf : LocallyBoundedOnCompacts f) (hg : LocallyBoundedOnCompacts g) :
    LocallyBoundedOnCompacts (fun x => f x * g x) := by
  intro R hR
  obtain ⟨Bf, hBf0, hBf⟩ := hf R hR
  obtain ⟨Bg, hBg0, hBg⟩ := hg R hR
  refine ⟨Bf * Bg, mul_nonneg hBf0 hBg0, ?_⟩
  intro x hx
  rw [abs_mul]
  exact mul_le_mul (hBf x hx) (hBg x hx) (abs_nonneg _) hBf0

theorem const_sub (a : ℝ) {f : ℝ → ℝ}
    (hf : LocallyBoundedOnCompacts f) :
    LocallyBoundedOnCompacts (fun x => a - f x) := by
  exact (LocallyBoundedOnCompacts.const a).sub hf

end LocallyBoundedOnCompacts

namespace LocallyUniformConverges

theorem mul {fs gs : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : LocallyUniformConverges fs f)
    (hg : LocallyUniformConverges gs g)
    (hfb : LocallyBoundedOnCompacts f)
    (hgb : LocallyBoundedOnCompacts g) :
    LocallyUniformConverges (fun n x => fs n x * gs n x)
      (fun x => f x * g x) := by
  intro R hR ε hε
  obtain ⟨Bf, hBf0, hBf⟩ := hfb R hR
  obtain ⟨Bg, hBg0, hBg⟩ := hgb R hR
  let δ : ℝ := ε / (2 * (Bg + Bf + 1))
  have hden : 0 < 2 * (Bg + Bf + 1) := by nlinarith
  have hδ : 0 < δ := div_pos hε hden
  filter_upwards [hf R hR δ hδ, hg R hR δ hδ, hg R hR 1 zero_lt_one]
    with n hfn hgn hg1
  intro x hx
  have hfsmall := hfn x hx
  have hgsmall := hgn x hx
  have hgsmall1 := hg1 x hx
  have hgs_bound : |gs n x| ≤ Bg + 1 := by
    calc
      |gs n x| = |g x + (gs n x - g x)| := by ring_nf
      _ ≤ |g x| + |gs n x - g x| := abs_add_le _ _
      _ ≤ Bg + 1 := by linarith [hBg x hx, hgsmall1.le]
  have hmain :
      |fs n x * gs n x - f x * g x|
        ≤ |fs n x - f x| * |gs n x| + |f x| * |gs n x - g x| := by
    calc
      |fs n x * gs n x - f x * g x|
          = |(fs n x - f x) * gs n x + f x * (gs n x - g x)| := by ring_nf
      _ ≤ |(fs n x - f x) * gs n x| + |f x * (gs n x - g x)| :=
        abs_add_le _ _
      _ = |fs n x - f x| * |gs n x| + |f x| * |gs n x - g x| := by
        rw [abs_mul, abs_mul]
  have hterm₁ :
      |fs n x - f x| * |gs n x| ≤ δ * (Bg + 1) :=
    mul_le_mul hfsmall.le hgs_bound (abs_nonneg _) hδ.le
  have hterm₂ : |f x| * |gs n x - g x| ≤ Bf * δ :=
    mul_le_mul (hBf x hx) hgsmall.le (abs_nonneg _) hBf0
  have hsum :
      δ * (Bg + 1) + Bf * δ ≤ δ * (Bg + Bf + 1) := by
    ring_nf
    exact le_rfl
  calc
    |fs n x * gs n x - f x * g x|
        ≤ |fs n x - f x| * |gs n x| + |f x| * |gs n x - g x| := hmain
    _ ≤ δ * (Bg + 1) + Bf * δ := add_le_add hterm₁ hterm₂
    _ ≤ δ * (Bg + Bf + 1) := hsum
    _ < ε := by
      unfold δ
      have hpos : 0 < Bg + Bf + 1 := by nlinarith
      field_simp [ne_of_gt hden]
      nlinarith

end LocallyUniformConverges

def paperWaveD2Term (W : ℝ → ℝ) : ℝ → ℝ :=
  fun x => iteratedDeriv 2 W x

def paperWaveDriftTerm (c : ℝ) (W : ℝ → ℝ) : ℝ → ℝ :=
  fun x => c * deriv W x

def paperWaveChemCore (p : CMParams) (u W : ℝ → ℝ) : ℝ → ℝ :=
  fun x =>
    (W x) ^ (p.m - 1) * (deriv (frozenElliptic p u) x * deriv W x)

def paperWaveChemTerm (p : CMParams) (u W : ℝ → ℝ) : ℝ → ℝ :=
  fun x => -(p.χ * p.m * paperWaveChemCore p u W x)

def paperWaveReactionBracket (p : CMParams) (u W : ℝ → ℝ) : ℝ → ℝ :=
  fun x =>
    1 - p.χ * ((W x) ^ (p.m - 1) * frozenElliptic p u x)
      - ((W x) ^ p.α - p.χ * (W x) ^ (p.m + p.γ - 1))

def paperWaveReactionTerm (p : CMParams) (u W : ℝ → ℝ) : ℝ → ℝ :=
  fun x => W x * paperWaveReactionBracket p u W x

theorem paperWaveOperator_eq_terms
    (p : CMParams) (c : ℝ) (u W : ℝ → ℝ) :
    paperWaveOperator p c u W =
      fun x =>
        paperWaveD2Term W x + paperWaveDriftTerm c W x
          + paperWaveChemTerm p u W x + paperWaveReactionTerm p u W x := by
  funext x
  unfold paperWaveOperator paperWaveD2Term paperWaveDriftTerm
    paperWaveChemTerm paperWaveChemCore paperWaveReactionTerm
    paperWaveReactionBracket
  ring_nf


theorem paperStepSource_self_eq_crossSource
    {p : CMParams} {c lam : ℝ} {U : ℝ → ℝ}
    (hU_cunif : IsCUnifBdd U)
    (hU_nonneg : ∀ x, 0 ≤ U x)
    (hU_deriv : ∀ x, HasDerivAt U (deriv U x) x) :
    paperStepSource p c lam U U U = crossSource p lam U U U := by
  funext x
  have hU_pow_deriv : HasDerivAt (fun y => (U y) ^ p.m)
      (deriv U x * p.m * (U x) ^ (p.m - 1)) x :=
    (hU_deriv x).rpow_const (Or.inr p.hm)
  have hV'' := frozenElliptic_deriv_deriv_eq p hU_cunif hU_nonneg x
  have hV_deriv : HasDerivAt (deriv (frozenElliptic p U))
      (frozenElliptic p U x - (U x) ^ p.γ) x := by
    exact (frozenElliptic_deriv_differentiableAt p
      hU_cunif hU_nonneg x).hasDerivAt.congr_deriv hV''
  have hprod := hU_pow_deriv.mul hV_deriv
  have hflux_deriv :
      deriv (fun t => (U t) ^ p.m * deriv (frozenElliptic p U) t) x =
        deriv U x * p.m * (U x) ^ (p.m - 1) *
            deriv (frozenElliptic p U) x +
          (U x) ^ p.m * (frozenElliptic p U x - (U x) ^ p.γ) := by
    have hfun_eq :
        (fun t => (U t) ^ p.m * deriv (frozenElliptic p U) t) =
          (fun t => (U t) ^ p.m) * deriv (frozenElliptic p U) := by
      ext t
      simp [Pi.mul_apply]
    rw [hfun_eq]
    exact hprod.deriv
  have hpow_m : U x * (U x) ^ (p.m - 1) = (U x) ^ p.m :=
    mul_rpow_sub_one p.m p.hm (hU_nonneg x)
  have hpow_m' : (U x) ^ (p.m - 1) * U x = (U x) ^ p.m := by
    rw [mul_comm, hpow_m]
  have hmg : 1 ≤ p.m + p.γ := by linarith [p.hm, p.hγ]
  have hpow_mγ_sum :
      U x * (U x) ^ (p.m + p.γ - 1) = (U x) ^ (p.m + p.γ) :=
    mul_rpow_sub_one (p.m + p.γ) hmg (hU_nonneg x)
  have hpow_add :
      (U x) ^ (p.m + p.γ) = (U x) ^ p.m * (U x) ^ p.γ := by
    by_cases hx : U x = 0
    · have hm_pos : 0 < p.m := lt_of_lt_of_le zero_lt_one p.hm
      have hγ_pos : 0 < p.γ := lt_of_lt_of_le zero_lt_one p.hγ
      have hsum_pos : 0 < p.m + p.γ := by linarith
      simp [hx, ne_of_gt hm_pos, ne_of_gt hγ_pos, ne_of_gt hsum_pos]
    · have hxpos : 0 < U x :=
        lt_of_le_of_ne (hU_nonneg x) (fun h0 => hx h0.symm)
      rw [← Real.rpow_add hxpos]
  have hpow_mγ :
      U x * (U x) ^ (p.m + p.γ - 1) =
        (U x) ^ p.m * (U x) ^ p.γ := by
    rw [hpow_mγ_sum, hpow_add]
  have hpow_mγ' :
      (U x) ^ (p.m + p.γ - 1) * U x =
        (U x) ^ p.m * (U x) ^ p.γ := by
    rw [mul_comm, hpow_mγ]
  have hpow_m_nf :
      (U x) ^ (-1 + p.m) * U x = (U x) ^ p.m := by
    convert hpow_m' using 2
    ring_nf
  have hpow_mγ_nf :
      U x * (U x) ^ (-1 + p.m + p.γ) =
        (U x) ^ p.m * (U x) ^ p.γ := by
    convert hpow_mγ using 2
    ring_nf
  have hterm_m :
      p.χ * (U x) ^ (-1 + p.m) * U x * frozenElliptic p U x =
        p.χ * frozenElliptic p U x * (U x) ^ p.m := by
    rw [mul_assoc p.χ ((U x) ^ (-1 + p.m)) (U x), hpow_m_nf]
    ring
  have hterm_mγ :
      p.χ * U x * (U x) ^ (-1 + p.m + p.γ) =
        p.χ * ((U x) ^ p.m * (U x) ^ p.γ) := by
    calc
      p.χ * U x * (U x) ^ (-1 + p.m + p.γ)
          = p.χ * (U x * (U x) ^ (-1 + p.m + p.γ)) := by ring
      _ = p.χ * ((U x) ^ p.m * (U x) ^ p.γ) := by
        rw [hpow_mγ_nf]
  unfold paperStepSource paperStepNonlinearity crossSource reactionFun
  rw [hflux_deriv]
  ring_nf
  rw [hterm_m, hterm_mγ]
  ring



namespace LocallyBoundedOnCompacts

theorem of_global_bound {f : ℝ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ x, |f x| ≤ B) :
    LocallyBoundedOnCompacts f := by
  intro R hR
  exact ⟨B, hB0, fun x _ => hB x⟩

end LocallyBoundedOnCompacts

namespace UniformLipschitzOnCompacts



end UniformLipschitzOnCompacts

namespace LipschitzOnCompacts



end LipschitzOnCompacts

namespace LocallyUniformConverges

theorem rpow_of_nonneg_le
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a M : ℝ}
    (ha : 0 ≤ a) (_hM : 0 ≤ M)
    (h : LocallyUniformConverges fs f)
    (hfs0 : ∀ n x, 0 ≤ fs n x) (hfsM : ∀ n x, fs n x ≤ M)
    (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M) :
    LocallyUniformConverges
      (fun n x => (fs n x) ^ a) (fun x => (f x) ^ a) := by
  intro R hR ε hε
  have hcont : Continuous (fun s : ℝ => s ^ a) :=
    Real.continuous_rpow_const ha
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc (0 : ℝ) M) hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδpow⟩ := huc ε hε
  filter_upwards [h R hR δ hδ] with n hn
  intro x hx
  have hfs_mem : fs n x ∈ Set.Icc (0 : ℝ) M :=
    ⟨hfs0 n x, hfsM n x⟩
  have hf_mem : f x ∈ Set.Icc (0 : ℝ) M :=
    ⟨hf0 x, hfM x⟩
  have hdist : dist (fs n x) (f x) < δ := by
    simpa [Real.dist_eq] using hn x hx
  have hpow := hδpow (fs n x) hfs_mem (f x) hf_mem hdist
  simpa [Real.dist_eq] using hpow

end LocallyUniformConverges



namespace LocallyUniformConverges


end LocallyUniformConverges



def paperStepRBoundFromLambda (c lam Λ : ℝ) : ℝ :=
  Λ / (2 * (greenDelta c lam)⁻¹)

def paperStepC2Bound (c lam M Λ : ℝ) : ℝ :=
  paperStepRBoundFromLambda c lam Λ + |c| * Λ + |lam| * M

theorem paperStepRBoundFromLambda_nonneg
    {c lam Λ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) :
    0 ≤ paperStepRBoundFromLambda c lam Λ := by
  unfold paperStepRBoundFromLambda
  have hD : 0 < 2 * (greenDelta c lam)⁻¹ :=
    mul_pos (by norm_num) (inv_pos.mpr (greenDelta_pos (c := c) hlam))
  exact div_nonneg hΛ hD.le

theorem paperStepC2Bound_nonneg
    {c lam M Λ : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) :
    0 ≤ paperStepC2Bound c lam M Λ := by
  unfold paperStepC2Bound
  have hR := paperStepRBoundFromLambda_nonneg (c := c) (lam := lam) hlam hΛ
  have hc : 0 ≤ |c| * Λ := mul_nonneg (abs_nonneg c) hΛ
  have hl : 0 ≤ |lam| * M := mul_nonneg (abs_nonneg lam) hM
  linarith

theorem paperStep_R_abs_le_from_lambda
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam)
    (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ y, |ha.R y| ≤ paperStepRBoundFromLambda c lam Λ := by
  obtain ⟨B, hB, hΛeq⟩ := ha.R_bound
  let D : ℝ := 2 * (greenDelta c lam)⁻¹
  have hDpos : 0 < D := by
    dsimp [D]
    exact mul_pos (by norm_num) (inv_pos.mpr (greenDelta_pos (c := c) hlam))
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hBeq : B = Λ / D := by
    rw [eq_div_iff hDne]
    rw [hΛeq]
    ring
  intro y
  simpa [paperStepRBoundFromLambda, D, hBeq] using hB y

theorem paperStep_hasDerivAt_value
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ x, HasDerivAt W (deriv W x) x := by
  intro x
  have hgc := greenConv_hasDerivAt
    (c := c) (lam := lam) ha.R_cont ha.R_hi ha.R_lo x
  rw [ha.green_repr]
  simpa [hgc.deriv] using hgc

theorem paperStep_hasDerivAt_deriv
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ x,
      HasDerivAt (fun y => deriv W y) (iteratedDeriv 2 W x) x := by
  intro x
  have hderiv_fun :
      (fun y => deriv W y) = fun y => greenConvDeriv c lam ha.R y := by
    funext y
    have hgc := greenConv_hasDerivAt
      (c := c) (lam := lam) ha.R_cont ha.R_hi ha.R_lo y
    have hrepr := congrArg (fun f : ℝ → ℝ => deriv f y) ha.green_repr
    have hrepr' : deriv W y = deriv (fun x => greenConv c lam ha.R x) y := by
      simpa using hrepr
    rw [hrepr', hgc.deriv]
  have hgc2 := greenConvDeriv_hasDerivAt
    (c := c) (lam := lam) ha.R_cont ha.R_hi ha.R_lo x
  have hiter : iteratedDeriv 2 W x = greenConvDeriv2 c lam ha.R x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    change deriv (fun y => deriv W y) x = greenConvDeriv2 c lam ha.R x
    rw [hderiv_fun]
    exact hgc2.deriv
  rw [hderiv_fun, hiter]
  exact hgc2

theorem paperStep_iteratedDeriv_two_eq
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam)
    (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ x,
      iteratedDeriv 2 W x =
        -ha.R x - c * deriv W x + lam * W x := by
  intro x
  have hL :
      iteratedDeriv 2 W x + c * deriv W x - lam * W x = -ha.R x := by
    have h2 :
        iteratedDeriv 2 W x =
          iteratedDeriv 2 (fun y => greenConv c lam ha.R y) x :=
      congrArg (fun f : ℝ → ℝ => iteratedDeriv 2 f x) ha.green_repr
    have h1 :
        deriv W x = deriv (fun y => greenConv c lam ha.R y) x :=
      congrArg (fun f : ℝ → ℝ => deriv f x) ha.green_repr
    have h0 : W x = greenConv c lam ha.R x := congrFun ha.green_repr x
    calc
      iteratedDeriv 2 W x + c * deriv W x - lam * W x
          = iteratedDeriv 2 (fun y => greenConv c lam ha.R y) x
              + c * deriv (fun y => greenConv c lam ha.R y) x
              - lam * (fun y => greenConv c lam ha.R y) x := by
            rw [h2, h1, h0]
      _ = -ha.R x :=
        greenConv_variation_negative
          (c := c) (lam := lam) hlam ha.R_cont ha.R_hi ha.R_lo x
  linarith

theorem paperStep_second_deriv_le
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam) (_hM : 0 ≤ M) (_hΛ : 0 ≤ Λ)
    (hW : ∀ x, |W x| ≤ M)
    (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ x, |iteratedDeriv 2 W x| ≤ paperStepC2Bound c lam M Λ := by
  intro x
  have hEq := paperStep_iteratedDeriv_two_eq (c := c) (lam := lam) hlam ha x
  have hR := paperStep_R_abs_le_from_lambda (c := c) (lam := lam) hlam ha x
  have hD := paperStep_deriv_le (c := c) (lam := lam) hlam ha x
  have hDmul : |c| * |deriv W x| ≤ |c| * Λ :=
    mul_le_mul_of_nonneg_left hD (abs_nonneg c)
  have hWmul : |lam| * |W x| ≤ |lam| * M :=
    mul_le_mul_of_nonneg_left (hW x) (abs_nonneg lam)
  rw [hEq]
  have htri₁ :
      |-ha.R x - c * deriv W x + lam * W x|
        ≤ |-ha.R x - c * deriv W x| + |lam * W x| :=
    abs_add_le _ _
  have htri₂ :
      |-ha.R x - c * deriv W x| ≤ |-ha.R x| + |-(c * deriv W x)| :=
    abs_add_le _ _
  calc
    |-ha.R x - c * deriv W x + lam * W x|
        ≤ |-ha.R x - c * deriv W x| + |lam * W x| := htri₁
    _ ≤ (|-ha.R x| + |-(c * deriv W x)|) + |lam * W x| := by
      exact add_le_add htri₂ le_rfl
    _ = |ha.R x| + |c| * |deriv W x| + |lam| * |W x| := by
      rw [abs_neg, abs_neg, abs_mul, abs_mul]
    _ ≤ paperStepC2Bound c lam M Λ := by
      unfold paperStepC2Bound
      linarith





namespace PaperC2CompactConvergence







end PaperC2CompactConvergence

namespace PaperWaveOperatorTermConvergence




end PaperWaveOperatorTermConvergence

/-! ## Green tails from a source tail limit

The stationary flatness argument needs the following analytic fact in a reusable
form: if a bounded continuous Green source has a finite left tail limit, then
the Green profile has left derivative tails `0`.  The first derivative is proved
from the translated `K'` convolution and dominated convergence.  The second
derivative then follows from the resolvent identity
`w'' + c w' - λw = -R`, avoiding any separate `K''` bookkeeping. -/










theorem greenConvDeriv2_tendsto_atBot_of_source_tendsto
    {c lam : ℝ} (hlam : 0 < lam) {H : ℝ → ℝ} {B L : ℝ}
    (hH : Continuous H) (hB : ∀ y, |H y| ≤ B)
    (hlim : Tendsto H atBot (𝓝 L)) :
    Tendsto (greenConvDeriv2 c lam H) atBot (𝓝 0) := by
  have h0 := greenConv_tendsto_atBot_of_source_tendsto
    (c := c) (lam := lam) hlam hH hB hlim
  have h1 := greenConvDeriv_tendsto_atBot_of_source_tendsto
    (c := c) (lam := lam) hlam hH hB hlim
  have hlin :
      Tendsto
        (fun x => -H x - c * greenConvDeriv c lam H x
          + lam * greenConv c lam H x)
        atBot (𝓝 0) := by
    have hsum :=
      ((hlim.neg.sub (h1.const_mul c)).add (h0.const_mul lam))
    have htarget : -L + lam * (L * lam⁻¹) = 0 := by
      field_simp [ne_of_gt hlam]
      ring
    simpa [htarget, sub_eq_add_neg] using hsum
  have hpoint :
      greenConvDeriv2 c lam H =
        fun x => -H x - c * greenConvDeriv c lam H x
          + lam * greenConv c lam H x := by
    funext x
    have hsolve := greenConv_solves (c := c) (lam := lam) hlam (H := H) x
    linarith
  simpa [hpoint] using hlin

theorem tendsto_zero_mul_of_bounded_left_atBot
    {f g : ℝ → ℝ} {C : ℝ}
    (_hC0 : 0 ≤ C) (hf : ∀ x, |f x| ≤ C)
    (hg : Tendsto g atBot (𝓝 0)) :
    Tendsto (fun x => f x * g x) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hgabs : Tendsto (fun x => |g x|) atBot (𝓝 0) := by
    simpa using hg.abs
  refine squeeze_zero
    (f := fun x => ‖f x * g x‖)
    (g := fun x => C * |g x|)
    (fun x => norm_nonneg (f x * g x)) ?_ ?_
  · intro x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)
  · simpa using hgabs.const_mul C

theorem tendsto_zero_mul_of_bounded_right_atBot
    {f g : ℝ → ℝ} {C : ℝ}
    (hC0 : 0 ≤ C) (hg : ∀ x, |g x| ≤ C)
    (hf : Tendsto f atBot (𝓝 0)) :
    Tendsto (fun x => f x * g x) atBot (𝓝 0) := by
  have h := tendsto_zero_mul_of_bounded_left_atBot
    (f := g) (g := f) hC0 hg hf
  simpa [mul_comm] using h

theorem greenConv_profile_deriv_tails_atBot_of_source_tendsto
    {c lam : ℝ} (hlam : 0 < lam) {U R : ℝ → ℝ} {B L : ℝ}
    (hRcont : Continuous R) (hRbound : ∀ y, |R y| ≤ B)
    (hRlim : Tendsto R atBot (𝓝 L))
    (hgreen : U = fun x => greenConv c lam R x) :
    Tendsto (fun x => deriv U x) atBot (𝓝 0) ∧
      Tendsto (fun x => iteratedDeriv 2 U x) atBot (𝓝 0) := by
  have hHi : ∀ x, IntegrableOn (gWeight (greenRootPlus c lam) R) (Ioi x) :=
    fun x => gWeight_integrableOn_Ioi_of_bounded
      (greenRootPlus_pos (c := c) hlam) hRcont hRbound x
  have hLo : ∀ x, IntegrableOn (gWeight (greenRootMinus c lam) R) (Iic x) :=
    fun x => gWeight_integrableOn_Iic_of_bounded
      (greenRootMinus_neg (c := c) hlam) hRcont hRbound x
  have hderiv_eq :
      (fun x => deriv U x) = fun x => greenConvDeriv c lam R x := by
    funext x
    rw [hgreen]
    exact (greenConv_hasDerivAt
      (c := c) (lam := lam) hRcont hHi hLo x).deriv
  have hiter_eq :
      (fun x => iteratedDeriv 2 U x) = fun x => greenConvDeriv2 c lam R x := by
    funext x
    have hderiv_fun :
        (fun y => deriv U y) = fun y => greenConvDeriv c lam R y := hderiv_eq
    rw [show iteratedDeriv 2 U x = deriv (fun y => deriv U y) x by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
        iteratedDeriv_one]]
    rw [hderiv_fun]
    exact (greenConvDeriv_hasDerivAt
      (c := c) (lam := lam) hRcont hHi hLo x).deriv
  constructor
  · simpa [hderiv_eq] using
      greenConvDeriv_tendsto_atBot_of_source_tendsto
        (c := c) (lam := lam) hlam hRcont hRbound hRlim
  · simpa [hiter_eq] using
      greenConvDeriv2_tendsto_atBot_of_source_tendsto
        (c := c) (lam := lam) hlam hRcont hRbound hRlim

/-- Pointwise continuity of the whole-line Green convolution with respect to
uniformly bounded pointwise source convergence.  This is the DCT bridge used to
thread a Rothe-limit Green representation from the per-step representations. -/
theorem greenConv_tendsto_of_source_tendsto_of_uniform_bound
    {c lam : ℝ} (hlam : 0 < lam) {Rs : ℕ → ℝ → ℝ} {R : ℝ → ℝ} {B : ℝ}
    (hRs_cont : ∀ n, Continuous (Rs n))
    (hR_cont : Continuous R)
    (hRs_bound : ∀ n y, |Rs n y| ≤ B)
    (hR_bound : ∀ y, |R y| ≤ B)
    (hRs_lim : ∀ y, Tendsto (fun n : ℕ => Rs n y) atTop (𝓝 (R y))) :
    ∀ x, Tendsto (fun n : ℕ => greenConv c lam (Rs n) x) atTop
      (𝓝 (greenConv c lam R x)) := by
  intro x
  let F : ℕ → ℝ → ℝ := fun n t => greenKernel c lam (-t) * Rs n (x + t)
  let G : ℝ → ℝ := fun t => greenKernel c lam (-t) * R (x + t)
  let bound : ℝ → ℝ := fun t => |greenKernel c lam (-t)| * B
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg (R 0)) (hR_bound 0)
  have hbound_int : Integrable bound := by
    have hK : Integrable (fun t => |greenKernel c lam (-t)|) :=
      ((greenKernel_integrable (c := c) hlam).abs).comp_neg
    simpa [bound] using hK.mul_const B
  have hF_meas :
      ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (F n) volume := by
    refine Eventually.of_forall ?_
    intro n
    exact ((greenKernel_continuous (c := c) (lam := lam)).comp
        (continuous_neg.comp continuous_id) |>.mul
      ((hRs_cont n).comp (continuous_const.add continuous_id))).aestronglyMeasurable
  have h_bound :
      ∀ᶠ n : ℕ in atTop, ∀ᵐ t ∂volume, ‖F n t‖ ≤ bound t := by
    refine Eventually.of_forall ?_
    intro n
    refine Eventually.of_forall ?_
    intro t
    dsimp [F, bound]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hRs_bound n (x + t)) (abs_nonneg _)
  have h_lim :
      ∀ᵐ t ∂volume, Tendsto (fun n : ℕ => F n t) atTop (𝓝 (G t)) := by
    refine Eventually.of_forall ?_
    intro t
    exact (hRs_lim (x + t)).const_mul (greenKernel c lam (-t))
  have hInt_tendsto :
      Tendsto (fun n : ℕ => ∫ t, F n t) atTop (𝓝 (∫ t, G t)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (l := atTop) (F := F) (f := G)
      bound hF_meas h_bound hbound_int h_lim
  have hseq :
      (fun n : ℕ => ∫ t, F n t)
        = fun n : ℕ => greenConv c lam (Rs n) x := by
    funext n
    exact (greenConv_eq_translated_integral_of_bounded
      (c := c) (lam := lam) hlam (hRs_cont n) (hRs_bound n) x).symm
  have htarget : (∫ t, G t) = greenConv c lam R x := by
    exact (greenConv_eq_translated_integral_of_bounded
      (c := c) (lam := lam) hlam hR_cont hR_bound x).symm
  simpa [hseq, htarget] using hInt_tendsto

theorem greenConv_tendsto_of_source_locallyUniform_of_uniform_bound
    {c lam : ℝ} (hlam : 0 < lam) {Rs : ℕ → ℝ → ℝ} {R : ℝ → ℝ} {B : ℝ}
    (hRs_cont : ∀ n, Continuous (Rs n))
    (hR_cont : Continuous R)
    (hRs_bound : ∀ n y, |Rs n y| ≤ B)
    (hR_bound : ∀ y, |R y| ≤ B)
    (hRs_lim : LocallyUniformConverges Rs R) :
    ∀ x, Tendsto (fun n : ℕ => greenConv c lam (Rs n) x) atTop
      (𝓝 (greenConv c lam R x)) :=
  greenConv_tendsto_of_source_tendsto_of_uniform_bound
    (c := c) (lam := lam) hlam hRs_cont hR_cont hRs_bound hR_bound
    (fun y => hRs_lim.tendsto_at y)



end Chemotaxis.Paper1
