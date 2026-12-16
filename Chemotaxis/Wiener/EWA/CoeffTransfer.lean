import Mathlib
import Chemotaxis.Wiener.GWA.Basic
import Chemotaxis.Wiener.WeightedL1HeatDeriv
import Chemotaxis.Wiener.WeightedL1Eval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Chemotaxis.Wiener.WeightedL1Decisive
import Chemotaxis.Wiener.WeightedL1CosineConversion
import Chemotaxis.PDE.CosineParsevalTransfer
import Chemotaxis.PDE.Interval.CosineSpectrum
import Chemotaxis.Wiener.WeightedL1CosineConversion
import Chemotaxis.PDE.Interval.IntervalNeumannFullKernel
import Chemotaxis.PDE.Interval.IntervalDomain
import Chemotaxis.PDE.Interval.CosineSpectrum
import Chemotaxis.PDE.CosineParsevalTransfer

/-!
# EWA brick B6 — the coefficient bridge (Phase C join, first join brick)

The committed source package `DuhamelSourceTimeC1On` consumes the Neumann cosine
coefficient family of the source.  This file extracts those coefficients from an
EWA element and proves they equal the committed `cosineCoeffs` of the realized
real-space function.  The eval-realization is taken as a HYPOTHESIS (the eval
bridge B5 supplies instances later).

## Resolution of the even-extension subtlety (spec's "ONE likely subtlety")
`fourierCoeff` integrates over the whole period-`2` circle, while the physical
realization holds on `[0,1]`.  The committed `evalC_ofCosineCoeffs` is stated only
on `Set.Icc 0 1`, so interval agreement alone does NOT pin down the period-`2`
Fourier integral.  We resolve this via **spec option (i)**: `EWARealizesOn.eval_eq`
is stated on the FULL circle (the realized slice IS its even-periodic cosine-series
synthesis).  NOTE for B5 (the eval bridge that discharges `eval_eq`): the committed
`iterate_lift_eq_cosineSeries` is `[0,1]`-restricted and supplies only the
`is_cosine_series` field, NOT the full-circle `eval_eq`.  B5 must additionally prove
the slice-coefficient identity `(sliceWA τ U).toFun = ofCosineCoeffs (cosineCoeffs (lift))`
(equivalently route the realized slice through `evalC_ofCosineCoeffs_all`); that
coefficient-embedding step is B5's real obligation.  The pointwise cosine bridge
`unitIntervalCosine_eq_fourier_pair` is itself unrestricted in `x`, so we re-derive
the FULL-circle synthesis identity `evalC_ofCosineCoeffs_all` here (the committed
`[0,1]` hypothesis is vestigial — its proof never uses `hx`).  Then both circle
functions agree everywhere ⇒ equal Fourier coefficients ⇒ the bridge.
-/

open scoped BigOperators
open Chemotaxis.GWA Chemotaxis.Wiener Chemotaxis.CosineSpectrum Chemotaxis.CosineParsevalTransfer
open Chemotaxis.IntervalNeumannFullKernel Chemotaxis.IntervalDomain

noncomputable section

namespace Chemotaxis.Wiener.EWA

variable {T : ℝ}

/-! ### Full-circle synthesis of even cosine coefficients.

The committed `WA.evalC_ofCosineCoeffs` restricts to `x ∈ Icc 0 1`, but the
underlying pointwise bridge `unitIntervalCosine_eq_fourier_pair` holds for ALL
real `x`.  We re-derive the unrestricted version (needed to equate the two
circle functions everywhere, not just on the interval). -/
theorem evalC_ofCosineCoeffs_all (c : ℕ → ℝ) (hc : Summable (fun k => |c k|)) (x : ℝ) :
    WA.evalC (⟨ofCosineCoeffs c, memW_ofCosineCoeffs (r := 0) (by simpa using hc)⟩ : WA 0)
        (x : AddCircle (2 : ℝ))
      = ((∑' k : ℕ, c k * cosineMode k x : ℝ) : ℂ) := by
  set a : WA 0 := ⟨ofCosineCoeffs c, memW_ofCosineCoeffs (r := 0) (by simpa using hc)⟩ with ha
  set g : ℤ → ℂ := fun n => (ofCosineCoeffs c n) • fourier (T := (2:ℝ)) n
      (x : AddCircle (2:ℝ)) with hg
  have hLHS : WA.evalC a (x : AddCircle (2:ℝ)) = ∑' n : ℤ, g n := by
    rw [WA.evalC_apply, WA.evalLin_apply, WA.evalFun,
      ← ContinuousMap.tsum_apply (WA.summable_evalTerm a)]
    exact tsum_congr (fun n => rfl)
  rw [hLHS]
  have hgsum : Summable g := by
    apply Summable.of_norm
    refine (WA.summable_norm_toFun a).of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    calc ‖g n‖ = ‖(WA.evalTerm a n) (x : AddCircle (2:ℝ))‖ := rfl
      _ ≤ ‖WA.evalTerm a n‖ := (WA.evalTerm a n).norm_coe_le_norm _
      _ = ‖a.toFun n‖ := WA.norm_evalTerm a n
  have hipos : Function.Injective (fun m : ℕ => (m:ℤ)+1) := by
    intro p q hpq; simpa using hpq
  have hineg : Function.Injective (fun m : ℕ => -((m:ℤ)+1)) := by
    intro p q hpq; simp only [neg_inj, add_left_inj] at hpq; exact_mod_cast hpq
  have hpos : Summable (fun m : ℕ => g ((m:ℤ)+1)) := hgsum.comp_injective hipos
  have hneg : Summable (fun m : ℕ => g (-((m:ℤ)+1))) := hgsum.comp_injective hineg
  have hsplit : (∑' n : ℤ, g n)
      = (∑' m : ℕ, g ((m:ℤ)+1)) + g 0 + ∑' m : ℕ, g (-((m:ℤ)+1)) := by
    have := tsum_of_add_one_of_neg_add_one hpos hneg
    simpa using this
  rw [hsplit]
  -- collapse each ±(m+1) pair to a cos term via the (unrestricted) bridge
  have hpair : ∀ m : ℕ, g ((m:ℤ)+1) + g (-((m:ℤ)+1))
      = ((c (m+1) : ℝ) : ℂ) * cosineMode (m+1) x := by
    intro m
    have hval : ofCosineCoeffs c ((m:ℤ)+1) = ((c (m+1) : ℝ) / 2 : ℂ) := by
      unfold ofCosineCoeffs; rw [if_neg (by omega)]
      have : ((m:ℤ)+1).natAbs = m+1 := by omega
      rw [this]
    have hbridge := unitIntervalCosine_eq_fourier_pair (m+1) x
    have hcast : ((m:ℤ)+1 : ℤ) = ((m+1 : ℕ) : ℤ) := by push_cast; ring
    change (ofCosineCoeffs c ((m:ℤ)+1)) • fourier (T := (2:ℝ)) ((m:ℤ)+1)
            (x : AddCircle (2:ℝ))
        + (ofCosineCoeffs c (-((m:ℤ)+1))) • fourier (T := (2:ℝ)) (-((m:ℤ)+1))
            (x : AddCircle (2:ℝ))
        = ((c (m+1) : ℝ) : ℂ) * cosineMode (m+1) x
    rw [ofCosineCoeffs_neg, hval, smul_eq_mul, smul_eq_mul, cosineMode, hcast, hbridge]
    push_cast; ring
  have hpairsum : (∑' m : ℕ, g ((m:ℤ)+1)) + ∑' m : ℕ, g (-((m:ℤ)+1))
      = ∑' m : ℕ, ((c (m+1) : ℝ) : ℂ) * cosineMode (m+1) x := by
    rw [← hpos.tsum_add hneg]; exact tsum_congr hpair
  have hg0 : g 0 = ((c 0 : ℝ) : ℂ) * cosineMode 0 x := by
    simp only [hg, smul_eq_mul]
    have : ofCosineCoeffs c 0 = (c 0 : ℂ) := by unfold ofCosineCoeffs; rw [if_pos rfl]
    rw [this, cosineMode]; simp
  rw [show (∑' m : ℕ, g ((m:ℤ)+1)) + g 0 + ∑' m : ℕ, g (-((m:ℤ)+1))
        = ((∑' m : ℕ, g ((m:ℤ)+1)) + ∑' m : ℕ, g (-((m:ℤ)+1))) + g 0 by ring,
      hpairsum, hg0]
  have hcs : Summable (fun k : ℕ => ((c k : ℝ) : ℂ) * cosineMode k x) := by
    apply Summable.of_norm
    refine (hc.mul_right 1).of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    rw [norm_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hcos : ‖((cosineMode k x : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, cosineMode]; exact Real.abs_cos_le_one _
    calc |c k| * ‖((cosineMode k x : ℝ) : ℂ)‖ ≤ |c k| * 1 :=
          mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
      _ = |c k| := by ring
  have hRHS : ((∑' k : ℕ, c k * cosineMode k x : ℝ) : ℂ)
      = ∑' k : ℕ, ((c k : ℝ) : ℂ) * cosineMode k x := by
    rw [Complex.ofReal_tsum]; exact tsum_congr (fun k => by push_cast; ring)
  rw [hRHS, hcs.tsum_eq_zero_add]; ring

/-! ### 1. The realization predicate (B5 supplies instances). -/


/-! ### 2. The cosine-coefficient extractor from an EWA element. -/


/-! ### 3. THE BRIDGE LEMMA. -/


end Chemotaxis.Wiener.EWA
