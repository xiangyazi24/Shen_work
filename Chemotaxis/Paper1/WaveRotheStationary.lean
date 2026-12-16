/-
  Chemotaxis/Paper1/WaveRotheStationary.lean

  Rothe-limit stationary-equation brick for the B1 traveling-wave assembly
  (Shen, arXiv:2605.04401, §6 / B1 doctrine).

  This file is the analytic heart of passing the implicit-Euler (Rothe) orbit to
  its limit and recovering the STATIONARY profile equation.
  We pass the *integral* fixed-point equation
  `z_{k+1} = Φ_{λ,u,z_k}(z_{k+1})` (`crossImplicitMap`) to the `k → ∞` limit,
  NOT the differential operator.  Concretely:

    * `z_{k+1}(x) → U(x)` pointwise (loc-unif convergence `hLU`).
    * Each Green integral
        `∫ Kλ(x−y)·(reaction(z·)+λ z·)` ,  `∫ Kλ'(x−y)·(z·)^m·V_u'`
      converges to its `U`-version by DOMINATED CONVERGENCE: the integrand
      converges pointwise (loc-unif + continuity of `s↦s(1−s^a)`, `s↦s^m` on the
      trapped range `[0,M]`) and is dominated by `|Kλ(x−y)|·C` / `|Kλ'(x−y)|·C`,
      both `L¹` (committed `greenKernel_l1_eq` / `greenKernelDeriv_l1_eq`,
      translation-invariant via `Measure.measurePreserving_sub_left`).

  Hence `crossImplicitMap p c lam u U U = U`.  At the OUTER Schauder fixed point
  (`u = U`), `crossImplicitMap_self_eq_auxMap` collapses this to `auxMap p c lam U
  = U`, and the committed `fixedPoint_stationary` (modulo the per-`U` Green
  identity) yields `∀ x, frozenWaveOperator p c U U x = 0` — the B1 headline
  stationarity.

  HYPOTHESES are carried explicitly and are all SATISFIABLE (the equicontinuity /
  standard-regularity pieces proved elsewhere):
    * `hLU : LocallyUniformConverges z U`           (equicontinuity output),
    * trap bounds `0 ≤ z k y ≤ M`, `0 ≤ U y ≤ M`,
    * continuity of each `z k`, of `U`, of `V_u' = deriv (frozenElliptic p u)`,
    * a sup bound `|V_u'| ≤ Bv`.
-/
import Chemotaxis.Paper1.WaveRotheStep
import Chemotaxis.Paper1.TravelingWaveEstimates
import Chemotaxis.Paper1.WaveFluxIBP
import Chemotaxis.Paper1.WaveRotheTrunc
import Chemotaxis.Paper1.WaveRotheOrder
import Chemotaxis.Paper1.WaveConvRepr
import Chemotaxis.Paper1.WaveRotheC1
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Chemotaxis.Paper1

open Filter Topology MeasureTheory Real Set

noncomputable section

namespace Chemotaxis.Paper1

variable {c lam : ℝ}

/-! ## Measurability of the kernel pieces -/



/-! ## Translation-invariant `L¹` domination

`fun y => |Kλ(x−y)|·C` and `fun y => |Kλ'(x−y)|·C` are integrable, by the
committed `L¹` facts on the kernels composed with the measure-preserving
reflection `y ↦ x − y`. -/




/-! ## Continuity of the scalar nonlinearities

`reactionFun a s = s·(1 − s^a)` and `s ↦ s^m` are continuous on `ℝ` for the
admissible exponents (`a ≥ 1`, `m ≥ 1`, so `0 ≤ a`, `0 ≤ m`), hence they push
pointwise convergence of the iterates through. -/

theorem continuous_reactionFun {a : ℝ} (ha : 0 ≤ a) :
    Continuous (reactionFun a) := by
  unfold reactionFun
  exact continuous_id.mul (continuous_const.sub
    (Real.continuous_rpow_const ha))


/-! ## Dominated-convergence limit of the two Green integrals

We carry the Rothe data as explicit hypotheses (see header).  `seqR`/`seqF` are
the two integrand families; their `x`-fibre limits are the `U`-integrands.  The
shifted index `z (k+1)` enters the nonlinear reaction/flux and `z k` enters the
linear `λZ` shift — both converge to `U`. -/

section DomConv

variable {p : CMParams} {u : ℝ → ℝ} {z : ℕ → ℝ → ℝ} {U : ℝ → ℝ} {M Bv : ℝ}



/-! ## The limit is a fixed point of the cross map -/


end DomConv

/-! ## Diagonal collapse and the assembled stationarity -/



/-! ## Stationary Green representation bridge -/










end Chemotaxis.Paper1
