/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-!
# A concave cap and powers of the positive part

For a continuous weight `w` this file defines a capped identity function `C` whose first
two derivatives are explicit in terms of integrals of `w`.  It also gives an explicit
formula for the weighted integral near the start of the cap, and shows that large real
powers of the positive part are twice continuously differentiable.
-/

open Set Filter MeasureTheory
open Laplacian
open scoped Topology BigOperators

namespace Chemotaxis.HigherDim

noncomputable section

/-- A positive-part real power can be expressed using two powers of a square. -/
private lemma vdPosPowFormula (p t : ℝ) (hp : 5 ≤ p) :
    (max t 0) ^ p =
      ((t ^ (2 : ℕ)) ^ (p / 2) +
        t * (t ^ (2 : ℕ)) ^ ((p - 1) / 2)) / 2 := by
  by_cases ht : t = 0
  · subst t
    simp [Real.zero_rpow (show p ≠ 0 by linarith),
      Real.zero_rpow (show p / 2 ≠ 0 by linarith)]
  have ha : 0 < |t| := abs_pos.mpr ht
  have hs : t ^ (2 : ℕ) = |t| ^ (2 : ℕ) := by
    rw [sq_abs]
  have h₁ : (t ^ (2 : ℕ)) ^ (p / 2) = |t| ^ p := by
    rw [hs, ← Real.rpow_two |t|, ← Real.rpow_mul ha.le]
    congr 1
    ring
  have h₂ : (t ^ (2 : ℕ)) ^ ((p - 1) / 2) = |t| ^ (p - 1) := by
    rw [hs, ← Real.rpow_two |t|, ← Real.rpow_mul ha.le]
    congr 1
    ring
  have h₃ : |t| ^ p = |t| ^ (p - 1) * |t| := by
    calc
      |t| ^ p = |t| ^ ((p - 1) + 1) := by
        congr 1
        ring
      _ = _ := by rw [Real.rpow_add ha, Real.rpow_one]
  rw [h₁, h₂]
  by_cases h : 0 < t
  · rw [max_eq_left h.le, abs_of_pos h] at *
    rw [h₃]
    ring
  · have hn : t < 0 := lt_of_le_of_ne (le_of_not_gt h) ht
    rw [max_eq_right hn.le, Real.zero_rpow (show p ≠ 0 by linarith),
      h₃, abs_of_neg hn]
    ring

/-- Positive-part real powers of exponent at least five are twice smooth. -/
lemma vdPosPowCD {p : ℝ} (hp : 5 ≤ p) :
    ContDiff ℝ 2 (fun t : ℝ => (max t 0) ^ p) := by
  have hs : ContDiff ℝ 2 (fun t : ℝ => t ^ (2 : ℕ)) := by fun_prop
  have h₁ : ContDiff ℝ 2 (fun t : ℝ => (t ^ (2 : ℕ)) ^ (p / 2)) :=
    hs.rpow_const_of_le (by
      norm_num
      linarith only [hp])
  have h₂ : ContDiff ℝ 2
      (fun t : ℝ => (t ^ (2 : ℕ)) ^ ((p - 1) / 2)) :=
    hs.rpow_const_of_le (by
      norm_num
      linarith only [hp])
  have he : (fun t : ℝ => (max t 0) ^ p) =
      (fun t : ℝ => ((t ^ (2 : ℕ)) ^ (p / 2) +
        t * (t ^ (2 : ℕ)) ^ ((p - 1) / 2)) / 2) :=
    funext fun t => vdPosPowFormula p t hp
  rw [he]
  exact (h₁.add (contDiff_id.mul h₂)).div_const 2

/-- A compactly supported nonnegative cap weight with a polynomial left end. -/
def vdWeight (a d b : ℝ) (J : ℕ) (t : ℝ) : ℝ :=
  (max (t - a) 0) ^ J * Real.smoothTransition ((b - t) / (b - d))

/-- The cap weight is twice continuously differentiable. -/
lemma vdWeightCD {a d b : ℝ} {J : ℕ} (hJ : (5 : ℝ) ≤ J) :
    ContDiff ℝ 2 (vdWeight a d b J) := by
  have hs : ContDiff ℝ 2 (fun t : ℝ => t - a) := by fun_prop
  have h₁ : ContDiff ℝ 2 (fun t : ℝ => (max (t - a) 0) ^ J) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      (vdPosPowCD (p := (J : ℝ)) hJ).comp hs
  have h₂ : ContDiff ℝ 2 (fun t : ℝ => (b - t) / (b - d)) := by fun_prop
  exact h₁.mul (Real.smoothTransition.contDiff.comp h₂)

/-- The cap weight is nonnegative everywhere. -/
lemma vdWeightNonneg (a d b : ℝ) (J : ℕ) (t : ℝ) :
    0 ≤ vdWeight a d b J t :=
  mul_nonneg (pow_nonneg (le_max_right _ _) _)
    (Real.smoothTransition.nonneg _)

/-- The cap weight vanishes on the left of its support. -/
lemma vdWeightLeft {a d b t : ℝ} {J : ℕ}
    (hJ : J ≠ 0) (ht : t ≤ a) : vdWeight a d b J t = 0 := by
  simp [vdWeight, max_eq_right (sub_nonpos.mpr ht), zero_pow hJ]

/-- The cap weight vanishes on the right of its support. -/
lemma vdWeightRight {a d b t : ℝ} {J : ℕ}
    (hdb : d < b) (ht : b ≤ t) : vdWeight a d b J t = 0 := by
  unfold vdWeight
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hdb.le))]
  ring

/-- The cap weight is strictly positive in the open transition interval. -/
lemma vdWeightPos {a d b t : ℝ} {J : ℕ}
    (hdb : d < b) (hat : a < t) (htb : t < b) :
    0 < vdWeight a d b J t := by
  unfold vdWeight
  rw [max_eq_left (sub_nonneg.mpr hat.le)]
  exact mul_pos (pow_pos (sub_pos.mpr hat) _)
    (Real.smoothTransition.pos_of_pos
      (div_pos (sub_pos.mpr htb) (sub_pos.mpr hdb)))

/-- Before the second transition starts the weight is exactly a truncated power. -/
lemma vdWeightNear {a d b t : ℝ} {J : ℕ}
    (hdb : d < b) (ht : t ≤ d) :
    vdWeight a d b J t = (max (t - a) 0) ^ J := by
  unfold vdWeight
  have hh : 1 ≤ (b - t) / (b - d) :=
    (le_div_iff₀ (sub_pos.mpr hdb)).2 (by linarith)
  rw [Real.smoothTransition.one_of_one_le hh, mul_one]

/-- An oriented interval primitive. -/
def vdInt (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in a..t, f s

/-- Fundamental theorem of calculus for a continuous integrand. -/
private lemma vdIntDeriv {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (vdInt a f) (f t) t := by
  exact intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable (μ := volume) a t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- A primitive of a continuously differentiable function is twice smooth. -/
lemma vdIntCD {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a : ℝ) :
    ContDiff ℝ 2 (vdInt a f) := by
  have hd : ∀ t, HasDerivAt (vdInt a f) (f t) t :=
    fun t => vdIntDeriv hf.continuous a t
  have he : deriv (vdInt a f) = f := funext fun t => (hd t).deriv
  have hh : ContDiff ℝ (1 + 1) (vdInt a f) := by
    refine contDiff_succ_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, by simp, ?_⟩
    rw [he]
    exact hf
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by rw [one_add_one_eq_two]
  rw [h2]
  exact hh

/-- The primitive is zero below its lower endpoint when the integrand is zero there. -/
lemma vdIntLeft {a t : ℝ} {f : ℝ → ℝ}
    (hf : ∀ s ≤ a, f s = 0) (ht : t ≤ a) : vdInt a f t = 0 := by
  unfold vdInt
  calc
    (∫ s in a..t, f s) = (∫ _s in a..t, (0 : ℝ)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_ge ht] at hs
      exact hf s hs.2
    _ = 0 := by simp

/-- The primitive is constant after the integrand has become identically zero. -/
lemma vdIntRight {a b t : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hz : ∀ s, b ≤ s → f s = 0) (ht : b ≤ t) :
    vdInt a f t = vdInt a f b := by
  have he : (∫ s in b..t, f s) = 0 := by
    calc
      (∫ s in b..t, f s) = (∫ _s in b..t, (0 : ℝ)) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        exact hz s hs.1
      _ = 0 := by simp
  have hh := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (μ := volume) a b)
    (hf.intervalIntegrable (μ := volume) b t)
  simpa [vdInt, he] using hh.symm

/-- A continuous integrand positive on an initial open subinterval has positive primitive. -/
lemma vdIntPos {a b t : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hat : a < t) (hf : Continuous f)
    (hn : ∀ s, a ≤ s → 0 ≤ f s)
    (hp : ∀ s, a < s → s < b → 0 < f s) : 0 < vdInt a f t := by
  unfold vdInt
  refine intervalIntegral.integral_pos hat hf.continuousOn
    (fun s hs => hn s hs.1.le) ?_
  let s := (a + min b t) / 2
  have hmin : a < min b t := lt_min hab hat
  have hsa : a < s := by dsimp [s]; linarith
  have hsm : s < min b t := by dsimp [s]; linarith
  exact ⟨s, ⟨hsa.le, (hsm.trans_le (min_le_right _ _)).le⟩,
    hp s hsa (hsm.trans_le (min_le_left _ _))⟩

/-- For a nonnegative supported integrand its primitive never exceeds the total integral. -/
private lemma vdIntLeTotal {a b : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hn : ∀ s, 0 ≤ f s)
    (hl : ∀ s ≤ a, f s = 0) (hr : ∀ s, b ≤ s → f s = 0)
    (hZ : 0 < vdInt a f b) (t : ℝ) : vdInt a f t ≤ vdInt a f b := by
  by_cases hta : t ≤ a
  · rw [vdIntLeft hl hta]
    exact hZ.le
  by_cases htb : t ≤ b
  · have hh := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable (μ := volume) a t)
      (hf.intervalIntegrable (μ := volume) t b)
    have hn' := intervalIntegral.integral_nonneg_of_forall (μ := volume) htb hn
    change vdInt a f t + (∫ s in t..b, f s) = vdInt a f b at hh
    linarith
  · rw [vdIntRight (a := a) hf hr (le_of_not_ge htb)]

/-- The derivative of the cap. -/
def vdEta (a b : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - vdInt a w t / vdInt a w b

/-- The cap is a weighted mean of the input and its integrated moment. -/
def vdCap (a b : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * vdEta a b w t + vdInt a (fun s => s * w s) t / vdInt a w b

/-- The derivative of eta is minus the normalized cap weight. -/
lemma vdEtaDeriv {w : ℝ → ℝ} (hw : Continuous w) (a b t : ℝ) :
    HasDerivAt (vdEta a b w) (-w t / vdInt a w b) t := by
  have hh := (hasDerivAt_const t (1 : ℝ)).sub
    ((vdIntDeriv hw a t).div_const (vdInt a w b))
  unfold vdEta
  refine hh.congr_deriv ?_
  ring

/-- Differentiating the cap cancels the two weight terms. -/
lemma vdCapDeriv {w : ℝ → ℝ} (hw : Continuous w) (a b t : ℝ) :
    HasDerivAt (vdCap a b w) (vdEta a b w t) t := by
  have hm : Continuous (fun s : ℝ => s * w s) := continuous_id.mul hw
  have hh := ((hasDerivAt_id' t).mul (vdEtaDeriv hw a b t)).add
    ((vdIntDeriv hm a t).div_const (vdInt a w b))
  unfold vdCap
  refine hh.congr_deriv ?_
  ring

/-- The scalar cap is twice continuously differentiable. -/
lemma vdCapCD {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (a b : ℝ) :
    ContDiff ℝ 2 (vdCap a b w) := by
  have hI := vdIntCD hw a
  have hm : ContDiff ℝ 1 (fun s : ℝ => s * w s) := contDiff_id.mul hw
  have hP := vdIntCD hm a
  have hη : ContDiff ℝ 2 (vdEta a b w) :=
    contDiff_const.sub (hI.div_const (vdInt a w b))
  exact (contDiff_id.mul hη).add (hP.div_const (vdInt a w b))

/-- The cap agrees with its input on the entire left half-line. -/
lemma vdCapLeft {a b t : ℝ} {w : ℝ → ℝ}
    (hl : ∀ s ≤ a, w s = 0) (ht : t ≤ a) : vdCap a b w t = t := by
  have hI := vdIntLeft hl ht
  have hP : vdInt a (fun s => s * w s) t = 0 :=
    vdIntLeft (fun s hs => by rw [hl s hs, mul_zero]) ht
  simp [vdCap, vdEta, hI, hP]

/-- Eta equals one on the left half-line. -/
lemma vdEtaLeft {a b t : ℝ} {w : ℝ → ℝ}
    (hl : ∀ s ≤ a, w s = 0) (ht : t ≤ a) : vdEta a b w t = 1 := by
  simp [vdEta, vdIntLeft hl ht]

/-- The cap is constant after its weight's support ends. -/
lemma vdCapRight {a b t : ℝ} {w : ℝ → ℝ}
    (hw : Continuous w) (hr : ∀ s, b ≤ s → w s = 0)
    (hZ : 0 < vdInt a w b) (ht : b ≤ t) :
    vdCap a b w t = vdInt a (fun s => s * w s) b / vdInt a w b := by
  have hI := vdIntRight (a := a) hw hr ht
  have hm : Continuous (fun s : ℝ => s * w s) := continuous_id.mul hw
  have hP := vdIntRight (a := a) hm (fun s hs => by rw [hr s hs, mul_zero]) ht
  simp [vdCap, vdEta, hI, hP, hZ.ne']

/-- Nonnegativity of eta implies monotonicity of the cap. -/
lemma vdCapMono {a b : ℝ} {w : ℝ → ℝ}
    (hw : Continuous w) (hn : ∀ s, 0 ≤ w s)
    (hl : ∀ s ≤ a, w s = 0) (hr : ∀ s, b ≤ s → w s = 0)
    (hZ : 0 < vdInt a w b) : Monotone (vdCap a b w) := by
  apply monotone_of_deriv_nonneg (fun t => (vdCapDeriv hw a b t).differentiableAt)
  intro t
  rw [(vdCapDeriv hw a b t).deriv, vdEta]
  apply sub_nonneg.mpr
  apply (div_le_iff₀ hZ).2
  simpa using vdIntLeTotal hw hn hl hr hZ t

/-- The polynomial primitive of a shifted natural power. -/
private lemma vdPrimPow (j : ℕ) (a s : ℝ) :
    HasDerivAt (fun t : ℝ => (t - a) ^ (j + 1) / ((j : ℝ) + 1))
      ((s - a) ^ j) s := by
  have hz : HasDerivAt (fun t : ℝ => t - a) 1 s := by
    refine ((hasDerivAt_id' s).sub (hasDerivAt_const s a)).congr_deriv ?_
    norm_num
  have hh := (hz.pow (j + 1)).div_const ((j : ℝ) + 1)
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  refine hh.congr_deriv ?_
  have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by norm_num
  have hexp : j + 1 - 1 = j := by omega
  change (((j + 1 : ℕ) : ℝ) * (s - a) ^ (j + 1 - 1) * 1) /
      ((j : ℝ) + 1) = (s - a) ^ j
  rw [hcast, hexp, mul_one, mul_div_cancel_left₀ _ hj]

/-- The integrated moment has an exact truncated-power factor near the left interface. -/
lemma vdMomentNear {a d b t : ℝ} {J : ℕ}
    (hdb : d < b) (hJ : J ≠ 0)
    (hw : Continuous (vdWeight a d b J)) (ht : t ≤ d) :
    vdInt a (fun s => s * vdWeight a d b J s) t =
      (max (t - a) 0) ^ J *
        (a * (t - a) / ((J : ℝ) + 1) +
          (t - a) ^ (2 : ℕ) / (((J + 1 : ℕ) : ℝ) + 1)) := by
  by_cases hta : t ≤ a
  · have hz : vdInt a (fun s => s * vdWeight a d b J s) t = 0 :=
      vdIntLeft (fun s hs => by rw [vdWeightLeft hJ hs, mul_zero]) hta
    rw [hz, max_eq_right (sub_nonpos.mpr hta), zero_pow hJ, zero_mul]
  · have hat : a ≤ t := le_of_lt (lt_of_not_ge hta)
    let B : ℝ → ℝ := fun s =>
      a * ((s - a) ^ (J + 1) / ((J : ℝ) + 1)) +
        (s - a) ^ ((J + 1) + 1) / (((J + 1 : ℕ) : ℝ) + 1)
    have hd : ∀ s ∈ uIcc a t,
        HasDerivAt B (s * vdWeight a d b J s) s := by
      intro s hs
      rw [uIcc_of_le hat] at hs
      have hh := ((vdPrimPow J a s).const_mul a).add (vdPrimPow (J + 1) a s)
      have he : a * (s - a) ^ J + (s - a) ^ (J + 1) =
          s * vdWeight a d b J s := by
        rw [vdWeightNear hdb (hs.2.trans ht), max_eq_left (sub_nonneg.mpr hs.1),
          pow_succ]
        ring
      rw [← he]
      exact hh
    have hm : Continuous (fun s : ℝ => s * vdWeight a d b J s) :=
      continuous_id.mul hw
    have hBa : B a = 0 := by
      simp [B]
    unfold vdInt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hm.intervalIntegrable (μ := volume) a t),
      hBa, sub_zero, max_eq_left (sub_nonneg.mpr hat)]
    dsimp [B]
    simp only [pow_add, pow_one]
    ring

end

end Chemotaxis.HigherDim
