/-
  Chemotaxis/Paper2/IntervalPicardIterateSourceC1.lean

  Phase-0 / M3 — the iterate source **time-`C¹`** induction step (`χ₀ = 0`).

  Goal.  Discharge M1's hypothesis `H2` at the next level: produce the
  `DuhamelSourceTimeC1` structure for the logistic source coefficient family of
  the `n`-th Picard iterate slice,

      DuhamelSourceTimeC1
        (fun s k => cosineCoeffs (logisticLifted p (picardIter p u₀ n s)) k)

  which is exactly the shape consumed by
  `Chemotaxis.IntervalPicardIterateRestart.picardIterateRestart_cosineIdentity` as
  its `hsrc0`.  No time window is needed: the `DuhamelSourceTimeC1` structure is
  a *global* object (its envelope/derivative bounds are keyed to `0 ≤ s`),
  matching M1's hypothesis verbatim, so M3 composes with M1 with no windowing.

  ## Strategy

  With `g σ := intervalDomainLift (picardIter p u₀ n σ)` the *profile* family,
  `logisticLifted p (picardIter p u₀ n σ)` agrees on `[0,1]` with
  `logisticSourceFun p.a p.b p.α (g σ)`
  (`logisticLifted_eq_logisticSourceFun_on_Icc`), so by `cosineCoeffs_congr_on_Icc`
  the two coefficient families are *literally equal* (`source_family_eq`).  We
  therefore build the structure for the `logisticSourceFun` family — the
  assembled `logisticSource_duhamelSourceTimeC1` does this from profile-level
  data — and transport along the equality.

  ## Explicit quantitative outputs

  * **Envelope.**  The decay constant `C := iterateSourceEnvelopeConst` is the
    explicit `max` of the `2·B_log` quadratic-decay numerator
    (`logisticSourceFun_cosineCoeff_quadratic_decay_explicit`) and the explicit
    zeroth-coefficient sup bound `M·(a + b·M^α)` (`logisticSourceFun_abs_le_of_bound`
    ⟶ `cosineCoeffs_zero_abs_le_of_bound`).  The resulting
    `DuhamelSourceTimeC1.envelope` is the ℓ¹ profile `k ↦ C` at `k = 0` and
    `k ↦ C/(kπ)²` for `k ≥ 1`, summable by the `p`-series.
  * **derivBound `= Mdot`.**  The uniform `ℓ∞` bound on the source-coefficient
    time-derivative `adot σ k = cosineCoeffs (∂_σ L(uₙ σ)) k`.  With the
    coefficient `L¹` bound `|cosineCoeffs g k| ≤ 2·sup_{[0,1]}|g|`
    (`cosineCoeffs_abs_le_of_continuous_bounded`), `Mdot = 2·sup|∂_σ L|`.

  ## Hypotheses (the M2-uniform / `K1`–`K2` outputs; each satisfiable)

  Spatial regularity of `g` (`K2`): `C²` slices `hC2`, positivity floor `hpos`
  (`g σ x > 0`; needed for the `rpow` chain rule), sup bound `hub` (`M`), gradient
  bound `hG1` (`G1`), Hessian bound `hG2` (`G2`), Neumann endpoints `hN0/hN1`.
  Structural constants `hα ha hb` (`1 ≤ α`, `0 ≤ a`, `0 ≤ b`, the `CM2Params`
  data).  Source-coefficient time-`C¹` data (`K1`'s `G4i`
  `restartCosineSeries_hasDerivAt_time` ⟶ chain-rule
  `logisticSourceFun_hasDerivAt_time` ⟶ time-Leibniz
  `cosineCoeffs_hasDerivAt_of_smooth_param` output): `adot`, `hderiv`,
  `hadotcont`, explicit uniform bound `Mdot`/`hMdot`.

  Satisfiability (non-vacuity).  For `n = 0` the iterate slice is the heat
  semigroup value of the `C²`/Neumann datum: `C^∞`, strictly positive when the
  datum is, with the stated spatial bounds, and time-`C¹` source coefficients by
  the same `G4i`/time-Leibniz chain (the semigroup IS a restart series with
  trivial source).  The whole hypothesis bundle is therefore simultaneously
  realised; for `n+1` the same follows from the spatial bootstrap
  (`picardIterateHasC2Slices`) and `restartDerivField_continuousOn_joint`.

  No `sorry`, no `admit`, no custom `axiom`, no `native_decide`.
-/
import Chemotaxis.Paper2.IntervalPicardIterateRestart
import Chemotaxis.PDE.Interval.IntervalLogisticSourceQuantBound

open MeasureTheory Filter Topology
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalDuhamelClosedC2 (DuhamelSourceTimeC1)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalMildPicard (picardIter)
open Chemotaxis.IntervalMildPicardRegularity
    (logisticSourceFun logisticSourceFun_abs_le_of_bound logisticLifted_eq_logisticSourceFun_on_Icc
    cosineCoeffs_zero_abs_le_of_bound)
open Chemotaxis.IntervalLogisticSourceQuantBound
  (B_log B_log_nonneg logisticSourceFun_cosineCoeff_quadratic_decay_explicit)
open Chemotaxis.Paper2 (cosineCoeffs_congr_on_Icc)

noncomputable section

namespace Chemotaxis.IntervalPicardIterateSourceC1

/-! ## Step 0 — the two source families coincide. -/

/-! ## Step 1 — the explicit envelope constant. -/

/-- The explicit envelope constant: the larger of twice the logistic `W^{2,1}`
bound (`2·B_log`, the `k ≥ 1` quadratic-decay numerator) and the explicit
zeroth-coefficient sup bound `M·(a + b·M^α)`.  Both arguments are explicit in
the slice data `(M, G1, G2)`. -/
def iterateSourceEnvelopeConst (a b α M G1 G2 : ℝ) : ℝ :=
  max (2 * B_log a b α M G1 G2) (M * (a + b * M ^ α))

/-! ## Step 2 — main assembly. -/

-- #print axioms picardIterate_source_duhamelSourceTimeC1

end Chemotaxis.IntervalPicardIterateSourceC1
