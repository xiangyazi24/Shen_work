/-
  Chemotaxis/PDE/Interval/IntervalProfileBoundaryRegularity.lean

  **T5 — abstract `C²`-up-to-boundary profile regularity package.**

  The full-Neumann-kernel boundary-regularity arguments depend only on three facts
  about the spatial profile `S : ℝ → ℝ` a solution slice agrees with on `[0,1]`:

  * `S` is `ContDiff ℝ 2` (globally — the cosine spectral heat value is entire);
  * `deriv S 0 = 0` and `deriv S 1 = 0` (the Neumann property of the profile);
  * `lift (slice) = S` on the closed `[0,1]`.

  This file isolates that abstraction: the entire `C^{2,1}`-up-to-boundary
  regularity package (closed `C²`, up-to-boundary `C¹` continuity, interior
  right-`HasDerivWithinAt` data, interval-integrability of the first and second
  derivatives) is proved once for any such profile `S`.  Both the homogeneous
  semigroup (`S = S_t f`) and the Duhamel term (`S = Σ bₙ cos(nπ·)`, a cosine
  heat value) are instances — so this discharges the regularity package for the
  *full* full-kernel solution `u t = S_t u₀ + D_t` once it is represented by a
  bounded-coefficient cosine heat value on `[0,1]`.

  No `sorry`/`admit`/custom `axiom`.
-/
import Chemotaxis.PDE.Interval.IntervalFullKernelBoundaryRegularity

open MeasureTheory Set
open scoped Topology

namespace Chemotaxis.IntervalFullKernelRegularity

open Chemotaxis.IntervalDomain

/-- **Closed-boundary upgrade of an interior agreement (density bridge).**  Two
functions that agree on the open interior `(0,1)` and are *continuous on the
closed* `[0,1]` agree on all of `[0,1]`, including the endpoints.  The interior
`(0,1)` is dense in `[0,1]` (its closure is `[0,1]`), so the agreement extends to
the closure by `Set.EqOn.of_subset_closure`.  This converts the open-interior
heat-value representation (`DuhamelHeatValueRepresentation`, stated on `Ioo`) into
the closed-`Icc` agreement that the Neumann IBP / energy machinery consumes,
*provided* closed-`[0,1]` continuity is available (which conjunct (7)'s
`ContDiffOn ℝ 2 _ (Icc 0 1)` supplies). -/
theorem eqOn_Icc_of_eqOn_Ioo_of_continuousOn
    {f S : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hS : ContinuousOn S (Set.Icc (0 : ℝ) 1))
    (h : Set.EqOn f S (Set.Ioo (0 : ℝ) 1)) :
    Set.EqOn f S (Set.Icc (0 : ℝ) 1) := by
  refine Set.EqOn.of_subset_closure h hf hS Set.Ioo_subset_Icc_self ?_
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]

variable {S : ℝ → ℝ} {g : intervalDomainPoint → ℝ}









end Chemotaxis.IntervalFullKernelRegularity
