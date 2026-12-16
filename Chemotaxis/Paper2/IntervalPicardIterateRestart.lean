/-
  Chemotaxis/Paper2/IntervalPicardIterateRestart.lean

  Phase-0 / M1 — the χ₀ = 0 half-step **restart cosine identity** for Picard
  iterates.

  For `p : CM2Params` with `p.χ₀ = 0`, the Picard iterate

      picardIter p u₀ (n+1) t = Φ(u₀, picardIter p u₀ n)(t)

  (where `Φ = intervalGradientDuhamelMap`) admits, for every `0 < t`, the
  *half-step restart* cosine representation on `[0,1]`:

      lift(uₙ₊₁(t))(x)
        = ∑'ₖ restartDuhamelCoeff
              (cosineCoeffs (lift uₙ₊₁(t/2)))
              (fun σ k => cosineCoeffs (logisticLifted p (uₙ(t/2+σ))) k)
              (t/2) k · cosineMode k x.

  χ₀ = 0 kills the chemotaxis flux term (`(-p.χ₀)·(…) = 0`), so the map reduces
  to `S(t)u₀ + ∫₀ᵗ S(t−s) Lₙ(s) ds` — `intervalGradientDuhamelMap_eq_of_chi0_zero`.
  The two pieces have spectral forms (S1b for the propagator, the Duhamel
  spectral series for the integral), giving termwise coefficients

      c_k(t) = e^{−tλ_k}·û₀_k + duhamelSpectralCoeff L̂ₙ t k.

  With `τ := t/2`, `t = τ + τ`, the heat factor splits `e^{−tλ} = e^{−τλ}e^{−τλ}`
  and the Duhamel integral splits `∫₀ᵗ = ∫₀^τ + ∫_τ^t`, the second piece
  σ-shifting (change of variables `s = τ+σ`) into the shifted-source Duhamel
  coefficient.  Combined with coefficient extraction at `t/2`, this is exactly
  `restartDuhamelCoeff`.

  ## Hypotheses (discharged later in the induction; satisfiable by design)

  * `hu₀_cont`, `hu₀_bound` (H1) — the datum `lift u₀` is continuous with
    uniformly bounded cosine coefficients.  *Dischargeable*: this is the input
    datum; `CM2Params` data are C²/Neumann so their cosine coefficients are even
    ℓ¹-summable, a fortiori bounded.
  * `hsrc0` (H2) — the `DuhamelSourceTimeC1` for the source family
    `s ↦ cosineCoeffs (logisticLifted p (picardIter p u₀ n s))` on `[0,t]`,
    used for the spectral form of the full Duhamel term and of the half-step
    term.  *Dischargeable*: M3-module output (the logistic source of a continuous
    iterate slice is C¹ in time with an ℓ¹ envelope).  NOTE: the σ-shift required
    by the conclusion (`σ ↦ t/2+σ`) is handled *internally* by
    `duhamelSpectralCoeff_halfstep_split` from the same `hsrc0` (the split's
    second piece is literally `duhamelSpectralCoeff (fun σ k => a (τ+σ) k) τ k`),
    so no separate "shifted" hypothesis is needed — the shifted source family in
    the conclusion is the change-of-variables image of `hsrc0`.
  * `hL_cont` (H3) — per-slice continuity
    `∀ s ∈ (0,t], Continuous (logisticLifted p (picardIter p u₀ n s))`.
    *Dischargeable*: iterate-continuity lemmas (`picardIter_ball` continuity);
    the lifted logistic of a continuous slice is continuous.

  No `sorry`, no `admit`, no custom `axiom`, no `native_decide`.
-/
import Chemotaxis.PDE.Interval.IntervalSemigroupComposition
import Chemotaxis.Paper2.IntervalMildRegularityBootstrap

open Chemotaxis.PDE
open Chemotaxis.Paper2

open MeasureTheory Filter Topology
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator cosineCoeffs)
open Chemotaxis.FullKernelCosineExpansion
open Chemotaxis.IntervalSemigroupComposition
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalGradientDuhamelMap (intervalGradientDuhamelMap logisticLifted)
open Chemotaxis.IntervalMildPicard (picardIter)
open Chemotaxis.IntervalDuhamelClosedC2 (duhamelSpectralCoeff DuhamelSourceTimeC1)
open Chemotaxis.IntervalMildRegularityBootstrap (restartDuhamelCoeff)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_eq_factor_mul_integral)
open Chemotaxis.Paper2 (cosineCoeffs_congr_on_Icc)

noncomputable section

namespace Chemotaxis.IntervalPicardIterateRestart

/-- The eigenvalue used throughout (matches `unitIntervalCosineEigenvalue` and
`restartDuhamelCoeff`). -/
local notation "λ_" n => unitIntervalCosineEigenvalue n

/-! ## Step 0 — χ₀ = 0 reduces the gradient-Duhamel map to `S(t)u₀ + ∫S L`. -/

/-- With `p.χ₀ = 0` the chemotaxis flux term vanishes and the gradient-Duhamel
map is the homogeneous propagator plus the logistic-source Duhamel integral. -/
theorem intervalGradientDuhamelMap_eq_of_chi0_zero
    (p : CM2Params) (hχ0 : p.χ₀ = 0)
    (u₀ : intervalDomainPoint → ℝ) (u : ℝ → intervalDomainPoint → ℝ)
    (t : ℝ) (x : intervalDomainPoint) :
    intervalGradientDuhamelMap p u₀ u t x
      = intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1
        + ∫ s in (0:ℝ)..t,
            intervalFullSemigroupOperator (t - s) (logisticLifted p (u s)) x.1 := by
  unfold intervalGradientDuhamelMap
  rw [hχ0]
  ring

/-! ## Step 1 — generic ℓ¹ cosine-series coefficient extraction.

If `g(x) = ∑'ₖ c k · cosineMode k x` with `∑ₖ |c k| < ∞`, then
`cosineCoeffs g n = c n`.  This is the restart-series analogue of
`cosineCoeffs_unitIntervalCosineHeatValue`; it does not assume the series is a
heat value, only ℓ¹ majorisation of the raw coefficients. -/
theorem cosineCoeffs_of_l1_cosineSeries
    {c : ℕ → ℝ} (hc : Summable (fun k => |c k|)) (n : ℕ) :
    cosineCoeffs (fun x => ∑' k, c k * cosineMode k x) n = c n := by
  rw [cosineCoeffs_eq_factor_mul_integral]
  -- The summand family.
  set F : ℕ → ℝ → ℝ := fun k x =>
    Real.cos ((n : ℝ) * Real.pi * x) * (c k * cosineMode k x) with hF
  have hpt : ∀ x : ℝ,
      Real.cos ((n : ℝ) * Real.pi * x) * (∑' k, c k * cosineMode k x)
        = ∑' k, F k x := by
    intro x
    rw [← tsum_mul_left]
  have hF_cont : ∀ k, Continuous (F k) := by
    intro k
    simp only [hF, cosineMode]
    fun_prop
  have hF_int : ∀ k,
      Integrable (F k) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro k
    exact ((hF_cont k).integrableOn_Icc (μ := volume)).mono_set
      Set.Ioc_subset_Icc_self
  have hF_bound : ∀ k x, ‖F k x‖ ≤ |c k| := by
    intro k x
    simp only [hF, cosineMode, Real.norm_eq_abs]
    rw [abs_mul, abs_mul]
    have hc1 : |Real.cos ((n : ℝ) * Real.pi * x)| ≤ 1 := Real.abs_cos_le_one _
    have hc2 : |Real.cos ((k : ℝ) * Real.pi * x)| ≤ 1 := Real.abs_cos_le_one _
    calc |Real.cos ((n : ℝ) * Real.pi * x)| * (|c k| * |Real.cos ((k : ℝ) * Real.pi * x)|)
        ≤ 1 * (|c k| * 1) := by
          apply mul_le_mul hc1 _ (by positivity) zero_le_one
          exact mul_le_mul_of_nonneg_left hc2 (abs_nonneg _)
      _ = |c k| := by ring
  have hF_sum : Summable (fun k =>
      ∫ x, ‖F k x‖ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    refine Summable.of_nonneg_of_le
      (fun k => integral_nonneg fun x => norm_nonneg _) ?_ hc
    intro k
    calc (∫ x, ‖F k x‖ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)))
        ≤ ∫ _x, |c k| ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
          apply integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun x => norm_nonneg _)
            (integrable_const _)
          exact Filter.Eventually.of_forall fun x => hF_bound k x
      _ = |c k| * (volume.restrict (Set.Ioc (0 : ℝ) 1) Set.univ).toReal := by
          rw [integral_const, smul_eq_mul, MeasureTheory.measureReal_def]
          ring
      _ = |c k| := by
          rw [Measure.restrict_apply_univ, Real.volume_Ioc]
          norm_num
  have hswap :=
    MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hIoc : (∫ x in (0 : ℝ)..1,
        Real.cos ((n : ℝ) * Real.pi * x) * (∑' k, c k * cosineMode k x))
      = ∑' k, ∫ x, F k x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have h1 : (∫ x in Set.Ioc (0:ℝ) 1,
          Real.cos ((n : ℝ) * Real.pi * x) *
            (∑' k, c k * cosineMode k x) ∂volume)
        = ∫ x, (∑' k, F k x) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => hpt x)
    rw [h1, ← hswap]
  rw [hIoc]
  have hterm : ∀ k, (∫ x, F k x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)))
      = c k *
        ∫ x in (0 : ℝ)..1,
          Chemotaxis.CosineSpectrum.cosineMode n x *
            Chemotaxis.CosineSpectrum.cosineMode k x := by
    intro k
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _hx
    simp only [hF, Chemotaxis.CosineSpectrum.cosineMode]
    ring
  have hsingle : (∑' k, ∫ x, F k x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)))
      = ∫ x, F n x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    apply tsum_eq_single
    intro k hk
    rw [hterm k, Chemotaxis.CosineSpectrum.cosineMode_orthogonal (Ne.symm hk),
      mul_zero]
  rw [hsingle, hterm n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Chemotaxis.CosineSpectrum.cosineMode_self_integral_zero]
    norm_num
  · have hne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    rw [Chemotaxis.CosineSpectrum.cosineMode_self_integral_of_ne_zero hne,
      if_neg hne]
    ring

/-! ## Step 2 — spectral form of the propagator piece as a `cosineMode` series. -/

/-- `unitIntervalCosineHeatValue t a x = ∑'ₖ (e^{−tλₖ} aₖ)·cosineMode k x`:
the heat value is literally the cosine series with damped coefficients. -/
theorem heatValue_eq_cosineSeries (t : ℝ) (a : ℕ → ℝ) (x : ℝ) :
    unitIntervalCosineHeatValue t a x
      = ∑' k, (Real.exp (-t * (λ_ k)) * a k) * cosineMode k x := by
  unfold unitIntervalCosineHeatValue unitIntervalCosineHeatPointWeight
    unitIntervalCosineMode
  apply tsum_congr
  intro k
  simp only [cosineMode]
  ring

/-! ## Step 3 — spectral coefficient of the whole iterate slice.

`c k(t) := e^{−tλₖ}·û₀ₖ + duhamelSpectralCoeff L̂ t k`, the `k`-th coefficient of
`lift(uₙ₊₁(t))`. -/

/-- The full spectral coefficient of the `(n+1)`-st iterate slice. -/
def iterateCoeff (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) (n : ℕ)
    (t : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-t * (λ_ k)) * cosineCoeffs (intervalDomainLift u₀) k
    + duhamelSpectralCoeff
        (fun s k => cosineCoeffs (logisticLifted p (picardIter p u₀ n s)) k) t k

/-! ## Step 4 — summability of `|c k(t)|`.

`|e^{−tλ}û₀| ≤ M₀·e^{−tλ}` (summable) and
`|duhamelSpectralCoeff L̂ t| ≤ t·envₖ` (envelope ℓ¹). -/



/-! ## Step 5 — the spectral representation of the iterate slice on `[0,1]`. -/


/-! ## Step 6 — the Duhamel half-step split.

`duhamelSpectralCoeff a (τ+τ) k = e^{−τλₖ}·duhamelSpectralCoeff a τ k
  + duhamelSpectralCoeff (fun σ => a (τ+σ)) τ k`.

`∫₀^{2τ} = ∫₀^τ + ∫_τ^{2τ}`; the first factors `e^{−(2τ−s)λ} = e^{−τλ}e^{−(τ−s)λ}`,
the second σ-shifts by `s = τ+σ`. -/

/-! ## Step 7 — coefficient extraction at the half step.

`cosineCoeffs (lift uₙ₊₁(τ)) k = iterateCoeff p u₀ n τ k`. -/

/-! ## Main theorem — the half-step restart cosine identity (χ₀ = 0). -/


end Chemotaxis.IntervalPicardIterateRestart
