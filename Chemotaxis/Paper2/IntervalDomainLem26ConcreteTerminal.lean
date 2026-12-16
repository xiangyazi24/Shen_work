import Chemotaxis.PDE.Interval.MoserAgmonInequality
import Chemotaxis.Paper2.IntervalDomainTheorem11
import Chemotaxis.PDE.Interval.IntervalAgmonInterpolation
import Chemotaxis.Paper2.IntervalDomainL2UEnergyUniform
import Chemotaxis.Paper2.IntervalDomainL2UEnergyCombine
import Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
import Chemotaxis.Paper2.IntervalDomainCrossDiffusionBootstrap
import Chemotaxis.Paper2.IntervalDomainLpMonotonicity
import Chemotaxis.Paper2.IntervalDomainMass
import Chemotaxis.PDE.Interval.IntervalDomainAPrioriGlobal
import Chemotaxis.Paper2.IntervalDomainEnergyStep
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Chemotaxis.Paper2.IntervalDomainLemma21
import Chemotaxis.Paper2.IntervalDomainMoserClosure
import Chemotaxis.PDE.Interval.MoserEnergyContinuity
import Chemotaxis.Paper2.GlobalExistenceCriteria
import Chemotaxis.Paper2.IntervalDomainVSliceBounds

open Chemotaxis.Paper2

/-!
# Lemma 2.6 for concrete interval-domain solutions, without `hdiss`

`Lemma_2_6` (Paper2/GlobalExistenceCriteria.lean:2276) is stated abstractly, over an
arbitrary `BoundedDomainData` and an arbitrary `u` satisfying only the two
bootstrap hypotheses.  Two statement-level defects were identified while
auditing the committed route:

1. The pointwise dissipation-drop interface `MoserDissipationDropBefore`
   (consumed by `moser_step_of_energy_dissipation_relative_interpolation`) is
   over-quantified: it asks that EVERY quadruple `(A,B,K,L)` making the energy
   inequality true also forces `0 ≤ (1/p)Y_p' + B Y_p`.  Taking a spatially
   constant decaying profile with `A = B = K = L = 0` makes the antecedent
   true and the conclusion false, so no PDE can supply it.  Restricting to the
   physical constants does not repair it: extracting the pointwise gradient
   bound from the energy inequality needs a lower bound on `Y_p'`, which needs
   an upper bound on the dissipation — the estimate being derived.
2. Even with a sound dissipation interface, the abstract conclusion
   `LpPowerBoundedBefore` demands control uniform down to `t = 0` at EVERY
   exponent, while the hypotheses supply an initial `L^{p0}` bound only.  The
   honest conclusion of a Moser/Agmon bootstrap is control on every terminal
   window `[s, T)` with `s > 0`.

Both are avoided by the repository's Agmon absorption route, which is already
`hdiss`-free.  This file records that the practical content of Lemma 2.6 — the
statement the paper actually uses on solutions — is discharged unconditionally
for interval-domain classical solutions.
-/

open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality

noncomputable section

namespace Chemotaxis.Paper2

/-- Lemma 2.6 for concrete interval-domain classical solutions: every finite
exponent is bounded on every terminal window, from the bootstrap and energy
hypotheses ALONE — no dissipation-drop frontier. -/
theorem Lemma_2_6_intervalDomain_concrete_terminal
    {params : CM2Params} {T rho p0 : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (hboot : AbstractLpBootstrapHypothesis intervalDomain u
      (params.N : ℝ) T rho p0)
    (henergy : LpBootstrapEnergyInequality intervalDomain u T rho p0) :
    ∀ pExp > 1, LpPowerBoundedOnTerminalWindow intervalDomain pExp T u :=
  intervalDomain_abstractLpBootstrap_terminal hsol hboot henergy


section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper2
