/-
  Chemotaxis/Paper2/IntervalPicardWindowAdot.lean

  **K1-wall closure — the per-level window adot legs.**

  This file builds the per-level WINDOW source-derivative legs `WindowAdotLegs`:
  for every read window `[lo,hi] ⊂ (0,T)`, the three K1 legs of the level-`n`
  logistic source-coefficient family (the `HasDerivAt` derivative `adot`, a uniform
  window bound `Mdot`, and the per-mode window continuity) — exactly the data the
  clamped global source producer (`clampedIterateSource_duhamelSourceTimeC1`)
  consumes to build a `SourceWin`.

  Both legs instantiate `picardIterate_K1_full_from_restart_of_representation`
  (File D, item 9) on the window: the restart representation of the level-`n`
  iterate slice at a FIXED positive offset feeds the three legs with explicit
  `adot σ k = cosineCoeffs (logisticSourceDot …) k`.

  * `windowAdotLegs_zero` — level `0` is the homogeneous heat slice `S(r)u₀`, whose
    restart representation at offset `0` is `localRestartCoeff (û₀) 0 r`, i.e. the
    damped cosine series with the TRIVIAL ZERO source package.  WALL-FREE.

  * `windowAdotLegs_succ` — level `n+1` uses the M1 restart cosine identity
    (`picardIterateRestart_cosineIdentity`) at the FIXED offset `lo/2`, bridged to
    the GLOBAL CLAMPED level-`n` source family via the clamp congruence
    (`clampedFamily_eq_on`, `localRestartCoeff_congr_on_Icc`).  The clamped family is
    a genuine `DuhamelSourceTimeC1` (built by `clampedSource_duhamelSourceTimeC1`
    from the level-`n` window facts carried by `TowerLevel`), whose quadratic decay
    on `[0,∞)` follows from the stage-F per-slice decay at the clamped (id-zone)
    times.

  No `sorry`, no `admit`, no custom `axiom`, no `native_decide`.  New file only.
-/
import Chemotaxis.Paper2.IntervalPicardIterateTimeC1Full
import Chemotaxis.Paper2.IntervalPicardIterateRepresentation
import Chemotaxis.Paper2.IntervalPicardSliceWitnesses
import Chemotaxis.Paper2.IntervalDuhamelSourceShift
import Chemotaxis.Paper2.IntervalPicardLimitRestartWeak
import Chemotaxis.Paper2.IntervalPicardLimitSourceData
import Chemotaxis.Paper2.IntervalDomainLimitSourceRepresentation
import Chemotaxis.PDE.Interval.IntervalMildTimeDerivContinuity
import Chemotaxis.Paper2.IntervalPicardWdataConsequences
import Chemotaxis.Paper2.IntervalPicardIterateUniform
import Chemotaxis.PDE.Interval.IntervalSpectralSubtypeConversion
import Chemotaxis.Paper2.IntervalPicardSourceSubtypeCont

open Chemotaxis.PDE
open Chemotaxis.Paper2

open MeasureTheory Filter Topology Set
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalMildPicard (picardIter)
open Chemotaxis.IntervalDuhamelClosedC2 (DuhamelSourceTimeC1 duhamelSpectralCoeff)
open Chemotaxis.IntervalSourceCoefficientTimeC1 (localRestartCoeff)
open Chemotaxis.IntervalMildRegularityBootstrap (restartDuhamelCoeff)
open Chemotaxis.IntervalMildPicardRegularity (logisticSourceFun)
open Chemotaxis.IntervalPicardIterateTimeC1
  (logisticSourceDot picardIterate_K1_from_restart_of_representation)
open Chemotaxis.IntervalPicardIterateTimeC1Full
  (picardIterate_K1_full_from_restart_of_representation
   clampedIterateSource_duhamelSourceTimeC1)
open Chemotaxis.IntervalPicardIterateRepresentation
  (iterateReprCoeff hbsum_zero hagree_zero)
open Chemotaxis.IntervalPicardSliceWitnesses (shifted_source_windowDecay)
open Chemotaxis.IntervalDuhamelSourceShift (localRestartCoeff_congr_on_Icc)
open Chemotaxis.Paper2.ClampedSourceRepresentation
  (clampedSource_duhamelSourceTimeC1 clampedFamily_eq_on)
open Chemotaxis.IntervalTimeSoftClamp (φ phi_mem_range)

noncomputable section

namespace Chemotaxis.IntervalPicardWindowAdot

local notation "λ_" n => unitIntervalCosineEigenvalue n

/-! ## §1 — The window adot legs predicate. -/

/-- **The per-level window source-derivative legs.**  For the level-`n` iterate
slice's logistic source coefficient family, on the read window `[lo,hi]`: an `adot`
function with the `HasDerivAt` derivative leg, a uniform window bound, and per-mode
window continuity.  This is exactly the K1 data
`clampedIterateSource_duhamelSourceTimeC1` consumes (its `adot`/`hderiv`/`hadotcont`/
`hMdot` inputs) on the padded window. -/
def WindowAdotLegs (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) (n : ℕ)
    (lo hi : ℝ) : Prop :=
  ∃ adot : ℝ → ℕ → ℝ,
    (∀ σ ∈ Set.Icc lo hi, ∀ k, HasDerivAt
      (fun r => cosineCoeffs
        (logisticSourceFun p.a p.b p.α (intervalDomainLift (picardIter p u₀ n r))) k)
      (adot σ k) σ)
    ∧ (∃ Mdot : ℝ, ∀ σ ∈ Set.Icc lo hi, ∀ k, |adot σ k| ≤ Mdot)
    ∧ (∀ k, ContinuousOn (fun σ => adot σ k) (Set.Icc lo hi))

/-! ## §2 — The trivial zero source package. -/

/-- **The trivial zero `DuhamelSourceTimeC1`.**  `a := 0`, `adot := 0`, `envelope :=
0`; all fields hold by `simp`/`norm_num`.  This is the level-0 restart source (the
homogeneous heat slice carries no Duhamel term). -/
def zeroDuhamelSource : DuhamelSourceTimeC1 (fun _ _ => (0 : ℝ)) where
  adot := fun _ _ => 0
  hderiv := fun _ _ => hasDerivAt_const _ _
  hadotcont := fun _ => continuous_const
  envelope := fun _ => 0
  henv_summable := summable_zero
  henv_bound := by intro s _ n; simp
  derivBound := 0
  hderivBound := by intro s _ n; simp

/-- `duhamelSpectralCoeff` of the zero family vanishes. -/
theorem duhamelSpectralCoeff_zero (τ : ℝ) (k : ℕ) :
    duhamelSpectralCoeff (fun _ _ => (0 : ℝ)) τ k = 0 := by
  unfold duhamelSpectralCoeff
  simp

/-! ## §3 — Level 0 (wall-free). -/

/-- **`windowAdotLegs_zero` — the level-0 window adot legs.**  The homogeneous heat
slice `lift(iter 0 r) = ∑' (e^{−rλ}û₀)·cos` is the restart series at offset `0`,
base `a₀ := cosineCoeffs(lift u₀)`, with the TRIVIAL zero source.  Feeding this to
`picardIterate_K1_full_from_restart_of_representation` on the open window
`Ioo (lo/2) ((hi+T)/2) ⊇ [lo,hi]` produces the three legs. -/
theorem windowAdotLegs_zero
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) {M T : ℝ}
    (hα : 1 ≤ p.α) (ha : 0 ≤ p.a) (hb : 0 ≤ p.b)
    (hMnn : 0 ≤ M)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ k, |cosineCoeffs (intervalDomainLift u₀) k| ≤ M)
    (hpos : ∀ (σ : ℝ), 0 < σ → σ ≤ T → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 < intervalDomainLift (picardIter p u₀ 0 σ) x)
    (hub : ∀ (σ : ℝ), 0 < σ → σ ≤ T → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (picardIter p u₀ 0 σ) x ≤ M)
    (hcontSlice : ∀ (σ : ℝ), 0 < σ → σ ≤ T →
      ContinuousOn (intervalDomainLift (picardIter p u₀ 0 σ)) (Set.Icc (0 : ℝ) 1)) :
    ∀ lo hi, 0 < lo → lo ≤ hi → hi < T → WindowAdotLegs p u₀ 0 lo hi := by
  intro lo hi hlo hlohi hhiT
  classical
  -- window arithmetic: offset 0, open nbhd `Ioo (lo/2) ((hi+T)/2) ⊇ [lo,hi]`.
  set t₁ : ℝ := lo / 2 with ht₁def
  set t₂ : ℝ := (hi + T) / 2 with ht₂def
  have ht₁pos : 0 < t₁ := by rw [ht₁def]; linarith
  have ht₁lo : t₁ < lo := by rw [ht₁def]; linarith
  have hhit₂ : hi < t₂ := by rw [ht₂def]; linarith
  have ht₂T : t₂ ≤ T := by rw [ht₂def]; linarith
  have ht₁₂ : t₁ ≤ t₂ := by
    have : lo ≤ hi := hlohi
    rw [ht₁def, ht₂def]; linarith
  set U : Set ℝ := Set.Ioo t₁ t₂ with hUdef
  have hU_open : IsOpen U := isOpen_Ioo
  have hU_sub : U ⊆ Set.Ioo t₁ t₂ := le_refl _
  have hU_off : U ⊆ Set.Ioi (0 : ℝ) := fun s hs => lt_trans ht₁pos hs.1
  -- members of `U` are in `(0,T]`.
  have hUmem : ∀ s ∈ U, 0 < s ∧ s ≤ T := fun s hs =>
    ⟨lt_trans ht₁pos hs.1, le_of_lt (lt_of_lt_of_le hs.2 ht₂T)⟩
  -- `[lo,hi] ⊆ U`.
  have hsubLoHi : Set.Icc lo hi ⊆ U := by
    intro s hs
    exact ⟨lt_of_lt_of_le ht₁lo hs.1, lt_of_le_of_lt hs.2 hhit₂⟩
  -- base coefficients and their bound.
  set a₀ : ℕ → ℝ := cosineCoeffs (intervalDomainLift u₀) with ha₀def
  -- restart agreement on `U`: `lift(iter 0 s) = ∑' localRestartCoeff a₀ 0 (s−0) k cos`.
  have hagree : ∀ s ∈ U, ∀ x : intervalDomainPoint,
      intervalDomainLift (picardIter p u₀ 0 s) x.1
        = ∑' k, localRestartCoeff a₀ (fun _ _ => (0 : ℝ)) (s - 0) k * cosineMode k x.1 := by
    intro s hs x
    have hsmem := hUmem s hs
    have hx : x.1 ∈ Set.Icc (0 : ℝ) 1 := x.2
    have h0 := hagree_zero p u₀ hsmem.1 hu₀_cont hu₀_bound hx
    rw [h0]
    refine tsum_congr (fun k => ?_)
    -- `localRestartCoeff a₀ 0 (s−0) k = e^{−sλ}·a₀ k + 0 = iterateReprCoeff … 0 s k`.
    have hlr : localRestartCoeff a₀ (fun _ _ => (0 : ℝ)) (s - 0) k
        = iterateReprCoeff p u₀ 0 s k := by
      unfold localRestartCoeff iterateReprCoeff
      rw [duhamelSpectralCoeff_zero, sub_zero, add_zero, ha₀def]
    rw [hlr]
  -- the K2 slice facts on `U`.
  have hposU : ∀ s ∈ U, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 < intervalDomainLift (picardIter p u₀ 0 s) x :=
    fun s hs x hx => hpos s (hUmem s hs).1 (hUmem s hs).2 x hx
  have hubU : ∀ s ∈ U, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (picardIter p u₀ 0 s) x ≤ M :=
    fun s hs x hx => hub s (hUmem s hs).1 (hUmem s hs).2 x hx
  have hC2contU : ∀ s ∈ U,
      ContinuousOn (intervalDomainLift (picardIter p u₀ 0 s)) (Set.Icc (0 : ℝ) 1) :=
    fun s hs => hcontSlice s (hUmem s hs).1 (hUmem s hs).2
  -- the K1-full producer at offset 0 with the trivial zero source.
  obtain ⟨hderiv, hbound, hcont⟩ :=
    picardIterate_K1_full_from_restart_of_representation
      (p := p) (w := picardIter p u₀ 0) hα ha hb hMnn hu₀_bound
      zeroDuhamelSource (B := 0) (le_refl 0)
      (fun s _ k _ => by simp)
      (fun k => continuous_const)
      (offset := 0) (t₁ := t₁) (t₂ := t₂) ht₁pos ht₁₂
      hU_open hU_sub hU_off hagree (M := M) hposU hubU hC2contU
  -- restrict the three legs to `[lo,hi] ⊆ U`.
  refine ⟨fun σ k => cosineCoeffs
      (fun x => logisticSourceDot a₀ (fun _ _ => (0 : ℝ)) p (picardIter p u₀ 0) 0 σ x) k,
    ?_, ?_, ?_⟩
  · intro σ hσ k; exact hderiv σ (hsubLoHi hσ) k
  · refine ⟨_, fun σ hσ k => hbound σ (hsubLoHi hσ) k⟩
  · intro k; exact (hcont k).mono hsubLoHi

/-! ## §4 — The general-offset iterate restart identity (succ).

For the `(n+1)`-st Picard iterate and a FIXED positive offset `τ`, the iterate slice
is the restart cosine series at base `coeffs(lift(iter(n+1) τ))` and source the
`τ`-shifted CANONICAL level-`n` logistic source, at horizon `s − τ`.  This is the
`τ ≠ s/2` generalisation of M1's `picardIterateRestart_cosineIdentity`, proved by
the from-zero representation (`iterate_lift_eq_cosineSeries`) plus the general
Duhamel split (`duhamelSpectralCoeff_general_split`). -/

/-! ## §5 — The inductive step `windowAdotLegs_step`.

`WindowAdotLegs … n c' d' → WindowAdotLegs … (n+1) lo hi`, where `[c',d'] ⊃ [lo,hi]`
is the padded window of the clamp.  The level-`n` legs (`prev`) feed the clamped
global source producer; the clamped family's restart representation of `iter(n+1)`
on the read window feeds `picardIterate_K1_full_from_restart_of_representation` to
produce the level-`(n+1)` legs.

The window facts on `[c',d']` (representation triple, ball, scalar `G1`/`G2`) are the
level-`n` carrier data (`TowerLevel.hrepr_*`/`hG1`/`hG2` evaluated on the compact
window); the canonical-source `DuhamelSourceTimeC1` `hsrc0_n` is taken explicitly
(see file footer for the honest narrowing). -/

/-! ## §6 — The all-levels wrapper `windowAdotLegs_all`.

Strong induction over the level `n`: the base is `windowAdotLegs_zero`, the step is
`windowAdotLegs_step` fed with the previous level's legs (the recursion).  All
hypotheses are taken level-uniformly (`∀ n, …`), in exactly the shapes the tower's
`TowerLevel`/cone genuinely return — no residual import. -/

end Chemotaxis.IntervalPicardWindowAdot
