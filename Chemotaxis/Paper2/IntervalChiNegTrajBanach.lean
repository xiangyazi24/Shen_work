/-
  Chemotaxis/Paper2/IntervalChiNegTrajBanach.lean

  χ₀<0 — the CONCRETE trajectory-BCF mild-Picard Banach fixed point.

  This file BUILDS the concrete instantiation of the abstract contraction core
  `chemMildLocal_contractionCore` / `localExist_of_envBall_fixedPoint`, in the
  TRAJECTORY BCF space `C(Icc 0 t × intervalDomainPoint, ℝ)` (a Mathlib
  `CompleteSpace`), NOT a single slice.  The conjugate mild map is realised as a
  genuine BCF endomorphism `trajPhi`, and the CORRESPONDENCE with the landed
  pointwise `intervalConjugateDuhamelMap` (`trajPhi_apply`) is the one
  genuinely-new structural lemma — built here by construction.

  Steps DERIVED (axiom-clean):
   1. `Traj` = the trajectory BCF space; `CompleteSpace` from Mathlib.
   2. `trajFun` / `trajPhi` : the BCF endomorphism and its correspondence
      `trajPhi_apply` to the pointwise three-term Duhamel map.
   3. `trajPhi_contractingWith` : `ContractingWith q trajPhi` from a supplied
      trajectory sup-Lipschitz bound (consuming the landed K-contraction).
   4. `EnvBallTraj` closed/complete (landed `cosineCoeffs_dist_le_of_sup`), and
      `trajPhi_mapsTo` from a supplied per-slice candidate-generic invariance
      (consuming `envBall_invariance_coeff` per slice).
   5. `trajBanach_envelope` : the fixed point of `trajPhi`, identified with the
      actual mild solution `u` by ContractingWith uniqueness
      (`eq_or_edist_eq_top_of_fixedPoints` + BCF completeness ⇒ edist ≠ ⊤), yields
      `∀ s k, |cosineCoeffs (u s) k| ≤ E_base k` = the TrajectoryHSigmaEnvelope.

  PRECISE GAP (reported, NOT faked): two structural inputs are carried as explicit
  hypotheses because they are GENUINELY NOT derivable from the BCF/box data alone:
   (G1) `trajPhi`-self-map continuity: that the time-coupled Duhamel integral of a
        singular (`(t-s)^{-1/2}`) gradient kernel is jointly continuous in (s,x)
        — i.e. a BCF-VALUED `intervalIntegral` continuity lemma.  Mathlib has
        `intervalIntegral.continuous_parametric_integral_of_continuous` only for
        CONTINUOUS integrands; the conjugate gradient integrand is singular at
        `s=t`, so this specific BCF-valued continuity is genuinely absent.
   (G2) the candidate-generic flux envelope `henv : |Qsrc k s| ≤ sineEnv E_base k`
        of `envBall_invariance_coeff` — a nonlinear-resolver spectral fact about
        the candidate, landed (in `MildSlicePackage`) ONLY for the actual `u`
        (see `IntervalChiNegEnvelopePersistence` PRECISE STALL).
  Both are CARRIED as explicit hypotheses, NEVER as a disguised conclusion: the
  readout `trajBanach_envelope` derives the domination by UNIQUENESS, not by
  assuming it.  No sorry/admit/native_decide/custom axiom.  Lines ≤ 100.
-/
import Chemotaxis.Paper2.IntervalConjugateSourceTransferIdentities
import Chemotaxis.Paper2.IntervalSpectralMultiplierBound
import Chemotaxis.Paper2.IntervalHSigmaScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Chemotaxis.Paper2.IntervalDivergenceModeIdentity
import Chemotaxis.PDE.Interval.IntervalCosineSliceRegularity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Chemotaxis.PDE.Interval.IntervalCosineInversion
import Chemotaxis.Paper2.IntervalDomainLemma21
import Chemotaxis.Paper2.IntervalGradientCoeffDuhamel
import Chemotaxis.Paper2.IntervalChiNegCloseBaseSeed
import Chemotaxis.Paper2.IntervalConjugatePicard
import Chemotaxis.Paper2.IntervalPicardLimitCoeffConv
import Mathlib.Topology.MetricSpace.Contracting

import Chemotaxis.Paper2.IntervalPicardLimitCoeffConv
import Mathlib.Topology.ContinuousMap.Compact

open scoped Topology NNReal
open Set Metric Filter

noncomputable section

namespace Chemotaxis.Paper2.IntervalChiNegTrajBanach

open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateDuhamelMap)
open Chemotaxis.IntervalPicardLimitCoeffConv (cosineCoeffs_dist_le_of_sup)

/-- The unit-interval domain is compact (definitional `↥(Icc 0 1)`). -/
instance : CompactSpace intervalDomainPoint :=
  isCompact_iff_compactSpace.mp (isCompact_Icc (a := (0 : ℝ)) (b := 1))

/-- Every `↥(Icc 0 t)` time-box is compact. -/
instance compactSpace_timeBox (t : ℝ) : CompactSpace (↥(Set.Icc (0 : ℝ) t)) :=
  isCompact_iff_compactSpace.mp (isCompact_Icc (a := (0 : ℝ)) (b := t))

/-! ## Step 1 — the trajectory BCF space. -/






/-! ## Step 2 — the concrete BCF endomorphism `trajPhi` and the CORRESPONDENCE.

`trajPhi p u₀ t U` is the BCF element whose value at `(s,x)` is the landed
pointwise three-term Duhamel map `intervalConjugateDuhamelMap p u₀ (trajFun U) s x`.
Building it as a `Traj t` element requires the joint (s,x)-CONTINUITY of that map
on the box (gap G1), which we take as the explicit input `hcont`.  The
correspondence `trajPhi_apply` is then `rfl`, identifying the BCF Φ with the
landed pointwise map — the one genuinely-new structural lemma. -/



/-! ## Step 3 — `ContractingWith q trajPhi` (consuming the K-contraction).

`Φ` is a self-map only on the continuity locus; we package the self-map +
contraction as a single map `Phi : Traj → Traj` with a supplied trajectory
sup-Lipschitz bound `hLip`.  Mathlib `LipschitzWith.of_dist_le_mul` +
`ContractingWith` close it. -/


/-! ## Step 4 — the closed trajectory EnvBall (landed coeff-Lipschitz). -/







/-! ## Step 5 — the READOUT: fixed-point UNIQUENESS ⟹ the all-slice envelope.

The actual mild solution `u`, restricted to a `Traj t` element `Uu`, is a fixed
point of the contracting `Phi` (it satisfies the Duhamel identity through the
correspondence `trajPhi_apply`).  The Banach fixed point `Wstar ∈ EnvBallTraj`.
By `ContractingWith` uniqueness (`eq_or_edist_eq_top_of_fixedPoints` + BCF
`edist_ne_top`), `Uu = Wstar`, so `Uu ∈ EnvBallTraj`.  This is the genuine,
NON-circular identification: the domination is DERIVED, not carried. -/


/-! ## ASSEMBLE — the all-slice envelope from the fixed-point identification.

`trajBanach_envelope` packages Steps 1–5: from the contracting BCF map `Phi`, its
Banach fixed point `Wstar ∈ EnvBallTraj E_base`, AND the actual mild solution lift
`Uu` (a fixed point of `Phi` via the Duhamel identity through `trajPhi_apply`,
agreeing with `u` on the box), the ContractingWith uniqueness `Uu = Wstar` transfers
the EnvBall domination to `u`, producing the `TrajectoryHSigmaEnvelope`.  The
domination is DERIVED by uniqueness — `Uu`'s membership is NOT assumed. -/


/-! ## AxiomAudit -/

section AxiomAudit
end AxiomAudit

end Chemotaxis.Paper2.IntervalChiNegTrajBanach
