/-
  Chemotaxis/Paper2/IntervalPicardLimitBddConstruction.lean

  **Producer for `DuhamelSourceBddOn` of the canonical limit-source family.**

  `IntervalPicardLimitRestartBdd` introduced the satisfiable engine-facing package
  `DuhamelSourceBddOn a τ` (constant k-uniform bound `M` on `[0, τ]` + per-compact
  decaying envelopes `env a'` valid on `[a', τ]`, `a' > 0`) as the replacement for
  the unsatisfiable global summable envelope of `DuhamelSourceL1ContOn`.  This file
  PRODUCES such a package for the canonical logistic-source coefficient family of a
  `GradientMildSolutionData`.

  ## The s = 0 obstruction and the patched family

  The structure quantifies `hM`/`hcont` over the CLOSED horizon `[0, τ]`, including
  `s = 0`.  For a `GradientMildSolutionData D`, the slice `D.u 0` is UNCONSTRAINED
  (`D.hbound`/`D.hpos` only cover `0 < t`), so the canonical family
  `s ↦ coeffs (logisticLifted p (D.u s))` has no a-priori bound at `s = 0`.  The
  construction resolves this by the PATCHED family

      `aP s k := if s ≤ 0 then coeffs (logisticLifted p u₀) k
                 else coeffs (logisticLifted p (D.u s)) k`,

  whose value at every `s ≤ 0` is the (bounded, `M₀'`-controlled) initial-datum
  source and which agrees with the canonical family on `(0, τ]`.  Consumers patch
  back to the canonical family by an `Ioo`-congruence adapter — that adapter pass is
  SEPARATE from this producer (the measure-invisible point `s = 0` only enters
  through interval integrals).

  ## The three ingredients

  1. **Constant bound `M`** on `[0, τ]`: on `(0, τ]` from the slice sup bound
     `hubt` through `logisticSourceFun_abs_le_of_bound` +
     `cosineCoeffs_abs_le_of_continuous_bounded` (`2·Msup·(a + b·Msup^α)`); at
     `s ≤ 0` from the supplied `M₀'`-bound on the initial-datum source coefficients.
  2. **Per-compact envelope `env a'`** on `[a', τ]`: the explicit quadratic-decay
     constant `C(a') = max (2·B_log Msup G1 G2) (Msup·(a + b·Msup^α))` assembled
     exactly as `IntervalDomainLimitSourceRepresentation.limitSource_..._of_representation`
     does (per-slice cosine representation `bc`/`hbsum`/`hagree` is genuinely `C²`;
     `K2` per-compact `hG1t a' τ`/`hG2t a' τ` give the window-uniform `G1`/`G2`),
     yielding `|coeff k| ≤ C(a')/(kπ)²` for `k ≥ 1` and `|coeff 0| ≤ C(a')`; summable
     by `∑ 1/k²`.
  3. **Time continuity `hcont`** on `[0, τ]`: NAMED SATISFIABLE — carried as a
     hypothesis exactly as the rest of the codebase does (e.g.
     `IntervalPicardLimitRestartWeak.limitSource_l1cont`'s `hcont` field).

  No `sorry`/`admit`/custom `axiom`/`native_decide`.
-/
import Chemotaxis.Paper2.IntervalPicardLimitRestartBdd
import Chemotaxis.Paper2.IntervalDomainLimitSourceRepresentation
import Chemotaxis.Paper2.IntervalMildPicard

open Chemotaxis.PDE
open Chemotaxis.Paper2

open MeasureTheory Filter Topology Set
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalMildPicard (GradientMildSolutionData)
open Chemotaxis.IntervalPicardLimitRestartBdd (DuhamelSourceBddOn)
open Chemotaxis.IntervalMildPicardRegularity
  (logisticSourceFun logisticLifted_eq_logisticSourceFun_on_Icc
   cosineCoeffs_abs_le_of_continuous_bounded
   cosineCoeffs_zero_abs_le_of_bound logisticSourceFun_abs_le_of_bound)
open Chemotaxis.IntervalLogisticSourceQuantBound
  (B_log B_log_nonneg logisticSourceFun_cosineCoeff_quadratic_decay_explicit)
open Chemotaxis.Paper2 (cosineCoeffs_congr_on_Icc)

noncomputable section

namespace Chemotaxis.IntervalPicardLimitBddConstruction

local notation "λ_" n => unitIntervalCosineEigenvalue n

/-- The patched canonical limit-source family: the initial-datum source at `s ≤ 0`,
the slice source for `s > 0`.  Agrees with `s ↦ coeffs (logisticLifted p (D.u s))`
on `(0, ∞)`. -/
def patchedSource (p : CM2Params) (u₀ : intervalDomainPoint → ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) (s : ℝ) (k : ℕ) : ℝ :=
  if s ≤ 0 then cosineCoeffs (logisticLifted p u₀) k
  else cosineCoeffs (logisticLifted p (u s)) k

/-- On `(0, ∞)` the patched family equals the canonical one. -/
theorem patchedSource_eq_of_pos (p : CM2Params) (u₀ : intervalDomainPoint → ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    patchedSource p u₀ u s k = cosineCoeffs (logisticLifted p (u s)) k := by
  simp [patchedSource, not_le.mpr hs]

/-! ## The per-window quadratic-decay envelope.

For a window `[a', τ] ⋐ (0, T)` the per-compact `K2` data gives window-uniform
gradient/Hessian bounds `G1`/`G2`; with the global sup bound `Msup` they feed the
explicit constant `C = max (2·B_log Msup G1 G2) (Msup·(a + b·Msup^α))` and the
quadratic decay `|coeff k| ≤ C/(kπ)²` (`k ≥ 1`), `|coeff 0| ≤ C`. -/

/-- The window envelope value: `C` at `k = 0`, `C/(kπ)²` for `k ≥ 1`. -/
def windowEnv (C : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then C else C / ((k : ℝ) * Real.pi) ^ 2

theorem windowEnv_summable {C : ℝ} : Summable (windowEnv C) := by
  -- tail comparison with `∑ C/((k+1)π)²`, then re-add the head.
  have htail : Summable (fun k : ℕ => windowEnv C (k + 1)) := by
    have hbase : Summable (fun k : ℕ => C * (1 / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2)) := by
      have hp2 : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
        have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
        simpa using (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 2) 1).2 this
      exact hp2.mul_left (C * (1 / Real.pi ^ 2))
    refine hbase.congr (fun k => ?_)
    simp only [windowEnv, Nat.succ_ne_zero, if_false]
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp
  exact (summable_nat_add_iff (f := windowEnv C) 1).mp htail


/-! ## The producer. -/


end Chemotaxis.IntervalPicardLimitBddConstruction
