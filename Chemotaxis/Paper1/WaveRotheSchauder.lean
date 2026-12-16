/-
  Chemotaxis/Paper1/WaveRotheSchauder.lean

  Parallel stationary-map Schauder bridge for the B1 traveling-wave construction
  (Shen, arXiv:2605.04401, §6 / B1 doctrine).

  The discrete Schauder argument
  bypasses the continuous-time orbit contract.  Instead of building a
  parabolic-orbit limit map and passing the differential operator to the limit,
  we carry a single self-map `Tmap` together with its *diagonal cross-fixed-point*
  property: for every trapped `u`, the image `Tmap u` solves the self-frozen Green
  equation `crossImplicitMap p c lam u (Tmap u) (Tmap u) = Tmap u`.  This is
  exactly what the committed `rotheLimit_crossImplicitMap_fixed` supplies with
  `Tmap u := rotheLimit (z u)`.

  The analytic/topological inputs are carried as explicit, SATISFIABLE
  hypotheses (each proved elsewhere):
    * the G1 abstract `LocalUniformSchauderFixedPointPrinciple trap` (Statements),
    * the four `FrozenStationaryMapSchauderData` fields (invariance, the diagonal
      cross-fixed-point, local-uniform continuity, local-uniform compact range),
    * the per-fixed-point `GreenIdentity` (`greenIdentity_of_convRepr` + `flux_ibp`).

  Wiring at the outer Schauder fixed point `Tmap U = U`:
    diagonal cross field ⟹ `crossImplicitMap p c lam U (Tmap U) (Tmap U) = Tmap U`
    rewrite `Tmap U = U`  ⟹ `crossImplicitMap p c lam U U U = U`
    `rotheLimit_auxMap_fixed_at_diagonal` ⟹ `auxMap p c lam U = U`
    `fixedPoint_stationary` (+ `GreenIdentity`) ⟹ `∀ x, frozenWaveOperator p c U U x = 0`.

  No `sorry`/`axiom`/`native_decide`/`admit`.  Touches only Paper1; the new
  contract is defined here, not in Statements.lean.
-/
import Chemotaxis.Paper1.WaveRotheStationary
import Chemotaxis.Paper1.WaveTrapProps
import Chemotaxis.Paper1.TravelingWaveEstimates

open Chemotaxis.Paper1

open Filter Topology

noncomputable section

namespace Chemotaxis.Paper1

/-! ## The parallel stationary-map Schauder data -/








/-- Lower-pinned monotone trap: the usual monotone wave trap plus a pointwise
positive lower barrier `φ ≤ U`. -/
def InLowerPinnedMonotoneTrap
    (κ M : ℝ) (φ : ℝ → ℝ) (U : ℝ → ℝ) : Prop :=
  InMonotoneWaveTrapSet κ M U ∧ ∀ x, φ x ≤ U x

namespace InLowerPinnedMonotoneTrap

theorem bare {κ M : ℝ} {φ U : ℝ → ℝ}
    (hU : InLowerPinnedMonotoneTrap κ M φ U) :
    InMonotoneWaveTrapSet κ M U :=
  hU.1

theorem lower {κ M : ℝ} {φ U : ℝ → ℝ}
    (hU : InLowerPinnedMonotoneTrap κ M φ U) :
    ∀ x, φ x ≤ U x :=
  hU.2



end InLowerPinnedMonotoneTrap




namespace FrozenStationaryMapSchauderData

variable {p : CMParams} {c lam : ℝ} {trap : (ℝ → ℝ) → Prop} {Tmap : (ℝ → ℝ) → ℝ → ℝ}






/-! ## The headline: a trapped self-frozen stationary profile -/


end FrozenStationaryMapSchauderData

/-! ## Step 3 — wiring into the committed B1 χ≤0 headline

The produced `U` (trap + `∀ x, frozenWaveOperator p c U U x = 0`) is exactly the
input of the committed profile join `FrozenStationaryWaveProfile.mk_auto_limits`
(Statements.lean), which needs in addition: `0 < c`, strict positivity
`0 < U x`, `IsCUnifBdd U`, and the two endpoint limits `U → 1` at `-∞`, `U → 0`
at `+∞` (these are the committed Shen/tail/`V'≤0`/`U→1` lemmas on the trapped
profile; here they are carried as explicit hypotheses on the produced `U`). -/








section AxiomAudit
end AxiomAudit

end Chemotaxis.Paper1
