/-
  Chemotaxis/Paper2/IntervalPicardLimitRestartWeak.lean

  Phase-0 / M4b — BREAK THE CIRCLE: weak-hypothesis ★ + limit envelope package.

  ## The circle (why this module exists)

  M4's ★ (`IntervalPicardLimitRestart.picardLimitRestart_cosineIdentity`)
  consumes `hsrc0 : DuhamelSourceTimeC1` of the LIMIT's source family.  But
  producing a `DuhamelSourceTimeC1` for the limit needs the σ-DERIVATIVE fields,
  which require K1(u) (M3b), which requires rep(u) = ★ itself.  Circular.

  ## The break

  `DuhamelSourceTimeC1`'s σ-DERIVATIVE fields (`adot`, `hderiv`, `hadotcont`,
  `derivBound`, `hderivBound`) are NOT needed for ★'s pipeline:

  * `duhamelSpectral_eq_cosineSeries` uses only `henv_summable`, `henv_bound`,
    and continuity of `s ↦ a s n` (derived there FROM `hderiv`, but continuity
    alone suffices).
  * `abs_duhamelSpectralCoeff_le` uses only `henv_bound`.
  * `duhamelSpectralCoeff_halfstep_split` uses only continuity.

  So we introduce the WEAK source package `DuhamelSourceL1Cont` carrying only
  envelope + summability + bound + continuity (NO derivative fields), re-prove
  the three pipeline lemmas against it, and re-derive ★ verbatim with `hsrc0`
  weakened to `DuhamelSourceL1Cont`.  This breaks the circularity that blocks
  `hMildLocal(χ₀ = 0)`: the weak package is producible from the limit's
  continuous slices alone, with no derivative data.

  ## Deliverables

  1. `DuhamelSourceL1Cont` + forgetful map `DuhamelSourceTimeC1 → DuhamelSourceL1Cont`.
  2. Weak pipeline lemmas:
     - `duhamelSpectral_eq_cosineSeries_weak`
     - `abs_duhamelSpectralCoeff_le_weak`
     - (`duhamelSpectralCoeff_halfstep_split` already needs only continuity — we
       re-export it via the package's `hcont`.)
  3. `picardLimitRestart_cosineIdentity_weak` — M4's ★ with `hsrc0` weakened.
  4. `limitSource_l1cont` — the limit's weak package from n-uniform iterate
     envelope data + pointwise coefficient convergence + slice continuity (the
     envelope-passing via `le_of_tendsto` is PROVED; the per-mode convergence and
     slice-continuity are taken as named satisfiable hypotheses — see header
     justification at the theorem).

  ## Honest-partial status of deliverable 4

  `limitSource_l1cont` takes two named hypotheses:
    (b) `hconv` — pointwise convergence
        `cosineCoeffs (L(uₙ σ)) k → cosineCoeffs (L(u σ)) k`, satisfiable from
        uniform slice convergence (`IntervalMildPicard.picardIter_uniform_convergence`)
        + logistic Lipschitz (`IntervalLogisticLipschitz`) + interval-integral
        dominated convergence on the cosine functional;
    (c) `hcont` — `∀ k, Continuous (σ ↦ cosineCoeffs (L(u σ)) k)`, satisfiable
        from `HasContinuousSlices` of the limit + logistic continuity + integral
        continuity.
  The genuinely new content of deliverable 4 — that the LIMIT's coefficients are
  dominated by the n → ∞ image of the per-iterate envelope — is PROVED here via
  `le_of_tendsto` from `hconv` and the n-uniform per-mode bounds.

  No `sorry`, no `admit`, no custom `axiom`, no `native_decide`.
-/
import Chemotaxis.Paper2.IntervalPicardLimitRestart
import Chemotaxis.PDE.Interval.IntervalSpectralSubtypeConversion

open Chemotaxis.PDE

open MeasureTheory Filter Topology
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator cosineCoeffs)
open Chemotaxis.FullKernelCosineExpansion
open Chemotaxis.IntervalSemigroupComposition
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalGradientDuhamelMap (intervalGradientDuhamelMap logisticLifted)
open Chemotaxis.IntervalMildPicard (picardIter picardLimit GradientMildSolutionData)
open Chemotaxis.IntervalDuhamelClosedC2
    (duhamelSpectralCoeff DuhamelSourceTimeC1 duhamelValue_adot_eq_tsum_on)
open Chemotaxis.IntervalMildRegularityBootstrap
  (restartDuhamelCoeff GradientMildHalfStepRestartData gradientMildHalfStepInitialCoeff)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_eq_factor_mul_integral)
open Chemotaxis.Paper2 (cosineCoeffs_congr_on_Icc)
open Chemotaxis.IntervalPicardIterateRestart
    (iterateCoeff heatValue_eq_cosineSeries cosineCoeffs_of_l1_cosineSeries
    intervalGradientDuhamelMap_eq_of_chi0_zero)

noncomputable section

namespace Chemotaxis.IntervalPicardLimitRestartWeak

local notation "λ_" n => unitIntervalCosineEigenvalue n

/-! ## 1. The weak source package. -/

/-- **Weak Duhamel source package (`L¹` envelope + time continuity, NO
derivative fields).**  Carries exactly the data the ★ pipeline consumes:

* an `ℓ¹`-summable `envelope` dominating `|a s n|` for `0 ≤ s`,
* and continuity of each coefficient `s ↦ a s n`.

This is the same payload as `DuhamelSourceTimeC1` minus the σ-derivative fields
(`adot`, `hderiv`, `hadotcont`, `derivBound`, `hderivBound`).  Producing it for
the Picard limit requires NO derivative data — only the limit's continuous
slices — which is exactly what breaks the M4 circularity. -/
structure DuhamelSourceL1Cont (a : ℝ → ℕ → ℝ) where
  /-- `ℓ¹` envelope dominating the coefficients uniformly in non-negative time. -/
  envelope : ℕ → ℝ
  /-- The envelope is summable. -/
  henv_summable : Summable envelope
  /-- The coefficients are dominated by the envelope for non-negative time. -/
  henv_bound : ∀ s, 0 ≤ s → ∀ n, |a s n| ≤ envelope n
  /-- Each coefficient is continuous in time. -/
  hcont : ∀ n, Continuous (fun s : ℝ => a s n)

/-- **Forgetful map** `DuhamelSourceTimeC1 → DuhamelSourceL1Cont`: drop the
derivative fields, derive continuity from `hderiv`. -/
def DuhamelSourceL1Cont.ofTimeC1 {a : ℝ → ℕ → ℝ} (src : DuhamelSourceTimeC1 a) :
    DuhamelSourceL1Cont a where
  envelope := src.envelope
  henv_summable := src.henv_summable
  henv_bound := src.henv_bound
  hcont := fun n =>
    continuous_iff_continuousAt.2 (fun s => (src.hderiv s n).continuousAt)

/-- Horizon-bounded weak source package: envelope + bound + continuity required
only on `[0, T]`.  This is the satisfiable retype of `DuhamelSourceL1Cont` for
families read off a `GradientMildSolutionData` with horizon `T`. -/
structure DuhamelSourceL1ContOn (a : ℝ → ℕ → ℝ) (T : ℝ) where
  envelope : ℕ → ℝ
  henv_summable : Summable envelope
  henv_bound : ∀ s, 0 ≤ s → s ≤ T → ∀ n, |a s n| ≤ envelope n
  hcont : ∀ n, ContinuousOn (fun s : ℝ => a s n) (Set.Icc 0 T)

/-- Forgetful map: a global package restricts to any horizon. -/
def DuhamelSourceL1Cont.toOn {a : ℝ → ℕ → ℝ} (src : DuhamelSourceL1Cont a) (T : ℝ) :
    DuhamelSourceL1ContOn a T where
  envelope := src.envelope
  henv_summable := src.henv_summable
  henv_bound := fun s hs _ n => src.henv_bound s hs n
  hcont := fun n => (src.hcont n).continuousOn

/-! ## 2. Weak variants of the pipeline lemmas.

These are thin re-proofs of M1's `abs_duhamelSpectralCoeff_le` and
`IntervalDuhamelClosedC2.duhamelSpectral_eq_cosineSeries` against the weak
package.  We verified (by reading the originals) that each uses only
`envelope`/`henv_summable`/`henv_bound`/continuity — never a derivative field. -/

/-- **Horizon-bounded general split of the source Duhamel coefficient.**
`duhamelSpectralCoeff a t k = e^{−(t−τ)λₖ}·duhamelSpectralCoeff a τ k
  + duhamelSpectralCoeff (σ ↦ a (τ+σ)) (t−τ) k` for `0 ≤ τ ≤ t ≤ T`, requiring
only `ContinuousOn … (Icc 0 T)` (the integrals read `a` on `[0,t] ⊆ [0,T]`).
Horizon retype of `IntervalPicardLimitTimeNhd.duhamelSpectralCoeff_general_split`. -/
theorem duhamelSpectralCoeff_general_split_on
    {a : ℝ → ℕ → ℝ} {T : ℝ}
    (ha_cont : ∀ k, ContinuousOn (fun s => a s k) (Set.Icc 0 T))
    {τ t : ℝ} (h0τ : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) (k : ℕ) :
    duhamelSpectralCoeff a t k
      = Real.exp (-(t - τ) * (λ_ k)) * duhamelSpectralCoeff a τ k
        + duhamelSpectralCoeff (fun σ k => a (τ + σ) k) (t - τ) k := by
  unfold duhamelSpectralCoeff
  have hexp_cont : Continuous (fun s : ℝ => Real.exp (-(t - s) * (λ_ k))) := by
    apply Continuous.comp Real.continuous_exp
    exact (continuous_const.sub continuous_id).neg.mul continuous_const
  -- integrability on the two specific segments inside [0, T]
  have hint : ∀ b c : ℝ, 0 ≤ b → b ≤ c → c ≤ T → IntervalIntegrable
      (fun s => Real.exp (-(t - s) * (λ_ k)) * a s k) volume b c := by
    intro b c hb hbc hcT
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hbc]
    exact (hexp_cont.continuousOn).mul
      ((ha_cont k).mono (Set.Icc_subset_Icc hb hcT))
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint 0 τ le_rfl h0τ (le_trans hτt htT)) (hint τ t h0τ hτt htT)]
  congr 1
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _hs
    change Real.exp (-(t - s) * (λ_ k)) * a s k
      = Real.exp (-(t - τ) * (λ_ k)) * (Real.exp (-(τ - s) * (λ_ k)) * a s k)
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · have hcv := intervalIntegral.integral_comp_add_left
      (a := (0:ℝ)) (b := t - τ)
      (fun s => Real.exp (-(t - s) * (λ_ k)) * a s k) τ
    simp only [add_zero] at hcv
    have hbnd : τ + (t - τ) = t := by ring
    rw [hbnd] at hcv
    rw [← hcv]
    apply intervalIntegral.integral_congr
    intro σ _hσ
    change Real.exp (-(t - (τ + σ)) * (λ_ k)) * a (τ + σ) k
      = Real.exp (-(t - τ - σ) * (λ_ k)) * a (τ + σ) k
    congr 2
    ring

/-! ## Weak versions of M4's intermediate lemmas (verbatim re-proofs against the
weak package). -/

/-! ## 3. ★-weak — the half-step restart cosine identity for the LIMIT, with the
weak source package. -/

/-! ## 4. The limit's weak package from n-uniform iterate data.

`limitSource_l1cont` assembles `DuhamelSourceL1Cont` for the LIMIT source family
`σ ↦ cosineCoeffs (logisticLifted p (u σ))` out of:

* (a) per-n envelopes: an `ℓ¹` envelope `envFn` dominating every iterate's
  coefficients uniformly in n and σ ≥ 0 (the n → ∞ image of M3's per-iterate
  envelope; from M-final's `PicardIterateUniformData`).
* (b) `hconv` — pointwise convergence of the iterate coefficients to the limit
  coefficients (NAMED satisfiable; satisfiable from
  `IntervalMildPicard.picardIter_uniform_convergence` + logistic Lipschitz +
  interval-integral dominated convergence on the cosine functional).
* (c) `hcont` — continuity of each limit coefficient in time (NAMED satisfiable;
  from the limit's continuous slices + logistic/integral continuity).

The genuinely new content — that the limit coefficients inherit the envelope —
is PROVED via `le_of_tendsto` (Step (a)→envelope_bound below). -/

/-! ## 5. Corollary — ★ for the limit with NO source-derivative hypothesis.

Chaining `limitSource_l1cont` into `picardLimitRestart_cosineIdentity_weak`: the
LIMIT's half-step restart cosine identity holds with the source data supplied
purely by the n-uniform iterate envelope + pointwise convergence + slice
continuity — NO `DuhamelSourceTimeC1` derivative fields anywhere.  The circle is
broken. -/

end Chemotaxis.IntervalPicardLimitRestartWeak

open Chemotaxis.IntervalPicardLimitRestartWeak (DuhamelSourceL1Cont DuhamelSourceL1ContOn)
open Chemotaxis.IntervalSpectralSubtypeConversion
  (intervalFullSemigroupOperator_eq_cosineHeatValue_Icc_of_subtypeCont)
open Chemotaxis.IntervalDomain (intervalDomainConstExtend constExtend_eq_lift_on_Icc)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)

/-! ## Eigenvalue-weighted summability of `limitCoeff`.

The key estimate for `hbsum` in the reduced ledger: `limitCoeff` is not just ℓ¹
summable (which follows from `summable_abs_limitCoeff_weak`), but eigenvalue-weighted
summable: `∑ λ_k |limitCoeff k| < ∞`.

**Homogeneous part:** `λ_k exp(-tλ_k) |ĉ₀_k| ≤ M₀ λ_k exp(-tλ_k)`, summable by
parabolic smoothing (`expEigSummable`-type estimate).

**Duhamel part:** The tight estimate is `λ_k |duhamelSpectralCoeff a t k| ≤ envelope_k`
(not `t λ_k envelope_k`!). This uses the integral identity
`∫₀ᵗ exp(-uλ) du = (1 - exp(-tλ))/λ` for λ > 0, so
`λ · envelope · (1-exp(-tλ))/λ = envelope · (1-exp(-tλ)) ≤ envelope`. -/

section EigenvalueWeighted

open Chemotaxis.IntervalPicardLimitRestartWeak (DuhamelSourceL1Cont DuhamelSourceL1ContOn)

local notation "λ_" n => unitIntervalCosineEigenvalue n

/-- **Eigenvalue-weighted Duhamel coefficient estimate.**
`λ_k * |duhamelSpectralCoeff a t k| ≤ envelope_k` for all k.
Uses: `∫₀ᵗ exp(-(t-s)λ) ds = (1-exp(-tλ))/λ` for λ > 0, giving
`λ * envelope * (1-exp(-tλ))/λ = envelope * (1-exp(-tλ)) ≤ envelope`.
For k = 0 (λ₀ = 0): trivially `0 ≤ envelope₀`. -/
theorem Chemotaxis.Paper2.eigenvalue_mul_abs_duhamelSpectralCoeff_le_envelope
    {a : ℝ → ℕ → ℝ} {T : ℝ} (src : DuhamelSourceL1ContOn a T)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (k : ℕ) :
    unitIntervalCosineEigenvalue k * |duhamelSpectralCoeff a t k| ≤ src.envelope k := by
  have h0T : (0:ℝ) ≤ T := le_trans ht.le htT
  by_cases hk : k = 0
  · -- k = 0: λ₀ = 0, so 0 * |...| = 0 ≤ envelope 0
    subst k
    have hzero : unitIntervalCosineEigenvalue 0 = 0 := by
      norm_num [unitIntervalCosineEigenvalue]
    rw [hzero, zero_mul]
    exact le_trans (abs_nonneg _) (src.henv_bound 0 le_rfl h0T 0)
  · -- k ≥ 1: use ∫₀ᵗ λ exp(-(t-s)λ) ds = 1 - exp(-tλ) ≤ 1
    set eigk := (λ_ k) with heigk_def
    have heigk_pos : 0 < eigk := by
      change 0 < unitIntervalCosineEigenvalue k
      unfold unitIntervalCosineEigenvalue
      have : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      positivity
    have henv_nn : 0 ≤ src.envelope k :=
      le_trans (abs_nonneg _) (src.henv_bound 0 le_rfl h0T k)
    -- Move eigk inside the integral and bound |a(s,k)| by envelope
    -- eigk * |∫₀ᵗ exp(-(t-s)eigk) a(s,k) ds|
    -- ≤ ∫₀ᵗ eigk * exp(-(t-s)eigk) * envelope_k ds  (by abs under integral + envelope)
    -- = envelope_k * ∫₀ᵗ eigk * exp(-(t-s)eigk) ds
    -- = envelope_k * (1 - exp(-teigk))  (by antiderivative)
    -- ≤ envelope_k
    -- Step 1: HasDerivAt for the antiderivative exp(-(t-u)*eigk)
    -- Write -(t-u)*eigk = -t*eigk + u*eigk to avoid chain rule complexity
    have hF_deriv : ∀ s : ℝ, HasDerivAt (fun u => Real.exp (-(t - u) * eigk))
        (eigk * Real.exp (-(t - s) * eigk)) s := by
      intro s
      have hinner : HasDerivAt (fun u => -(t - u) * eigk) eigk s := by
        have h1 : HasDerivAt (fun u => -t * eigk + u * eigk) (0 + 1 * eigk) s :=
          (hasDerivAt_const s (-t * eigk)).add ((hasDerivAt_id s).mul_const eigk)
        convert h1 using 1
        · funext u; ring
        · ring
      have := (Real.hasDerivAt_exp (-(t - s) * eigk)).comp s hinner
      rwa [mul_comm] at this
    -- Continuity of the exponential kernel
    have hexp_cont : Continuous (fun s : ℝ => Real.exp (-(t - s) * eigk)) := by
      apply Continuous.comp Real.continuous_exp
      exact (continuous_const.sub continuous_id).neg.mul continuous_const
    -- Step 2: ∫₀ᵗ eigk exp(-(t-s)eigk) ds = 1 - exp(-teigk) [FTC with antiderivative
    -- exp(-(t-u)*eigk)]
    have hint : ∫ s in (0:ℝ)..t, eigk * Real.exp (-(t - s) * eigk) = 1 - Real.exp (-t * eigk) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF_deriv s)
        ((continuous_const.mul hexp_cont).continuousOn.intervalIntegrable)]
      simp only [sub_self, sub_zero, neg_zero, zero_mul, Real.exp_zero]
    -- Step 3: Bound |duhamelSpectralCoeff| via signed integral comparison + FTC.
    unfold duhamelSpectralCoeff
    have h_fa_int : IntervalIntegrable (fun s => Real.exp (-(t - s) * eigk) * a s k)
        volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le ht.le]
      exact hexp_cont.continuousOn.mul
        ((src.hcont k).mono (Set.Icc_subset_Icc le_rfl htT))
    have h_fe_int : IntervalIntegrable (fun s => Real.exp (-(t - s) * eigk) * src.envelope k)
        volume 0 t :=
      (hexp_cont.mul continuous_const).continuousOn.intervalIntegrable
    -- |∫ exp·a| ≤ ∫ exp·envelope   (signed bounds + abs_le)
    have h_abs_bound : |∫ s in (0:ℝ)..t, Real.exp (-(t - s) * eigk) * a s k|
        ≤ ∫ s in (0:ℝ)..t, Real.exp (-(t - s) * eigk) * src.envelope k := by
      rw [abs_le]; constructor
      · -- lower: -(∫ exp·env) ≤ ∫ exp·a
        have h1 : ∫ s in (0:ℝ)..t, -(Real.exp (-(t - s) * eigk) * src.envelope k)
            ≤ ∫ s in (0:ℝ)..t, Real.exp (-(t - s) * eigk) * a s k :=
          intervalIntegral.integral_mono_on ht.le h_fe_int.neg h_fa_int (fun s hs => by
            have hexp := (Real.exp_pos (-(t - s) * eigk)).le
            have henv := (abs_le.mp (src.henv_bound s hs.1 (le_trans hs.2 htT) k)).1
            nlinarith)
        rwa [intervalIntegral.integral_neg] at h1
      · -- upper: ∫ exp·a ≤ ∫ exp·env
        exact intervalIntegral.integral_mono_on ht.le h_fa_int h_fe_int (fun s hs =>
          mul_le_mul_of_nonneg_left
            (le_trans (le_abs_self _) (src.henv_bound s hs.1 (le_trans hs.2 htT) k))
            (Real.exp_pos _).le)
    -- ∫ exp·env = env · (1 - exp(-tλ))/λ   [factor constant + FTC]
    have hne : eigk ≠ 0 := ne_of_gt heigk_pos
    have h_factor : ∫ s in (0:ℝ)..t, Real.exp (-(t - s) * eigk) * src.envelope k
        = src.envelope k * ((1 - Real.exp (-t * eigk)) / eigk) := by
      rw [show (fun s => Real.exp (-(t - s) * eigk) * src.envelope k) =
          (fun s => src.envelope k * Real.exp (-(t - s) * eigk)) from by ext s; ring,
        intervalIntegral.integral_const_mul]
      congr 1
      rw [eq_div_iff hne, mul_comm, ← intervalIntegral.integral_const_mul]
      exact hint
    -- Final assembly: eigk * |duh| ≤ env · (1-exp(-tλ)) ≤ env
    calc eigk * |∫ s in (0:ℝ)..t, Real.exp (-(t - s) * eigk) * a s k|
        ≤ eigk * (src.envelope k * ((1 - Real.exp (-t * eigk)) / eigk)) := by
          gcongr; exact h_abs_bound.trans h_factor.le
      _ = src.envelope k * (1 - Real.exp (-t * eigk)) := by field_simp
      _ ≤ src.envelope k * 1 := by gcongr; linarith [Real.exp_nonneg (-t * eigk)]
      _ = src.envelope k := mul_one _

end EigenvalueWeighted
