import Chemotaxis.Paper1.WavePaperAdaptiveSourceCompactness
import Chemotaxis.Paper1.WaveNegativePinnedOrbit
import Chemotaxis.Paper1.WaveUniformModulusTrap
import Chemotaxis.Paper1.WaveLemma42Paper
import Chemotaxis.Paper1.WavePaperWaveDerivative
import Chemotaxis.Paper1.WaveLemma42LowerBarrierBounds
import Chemotaxis.Paper1.WaveLocalUniformClosedGraph
import Chemotaxis.Paper1.WaveLocalStepConstruction
import Chemotaxis.Paper1.CompactConvexProfileSchauder
import Chemotaxis.Paper1.WaveLowerRawApproxOperator
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Chemotaxis.Paper1.WavePaperSingleOrbitClosedGraph
import Chemotaxis.Paper1.WaveLocalUniformClosedGraph

open Chemotaxis.Paper1

open Filter Set Topology

noncomputable section

namespace Chemotaxis.Paper1

/-- Common spatial modulus of the kinked initial barrier and every smooth
successor in the genuine negative-branch Rothe orbit. -/
def paperNegativePinnedOrbitModulus
    {p : CMParams} {c D : ℝ}
    (s : Paper1NegativeLocalStepScalarData p c D) : ℝ :=
  max 1 s.Λ

theorem paperNegativePinnedOrbitModulus_nonneg
    {p : CMParams} {c D : ℝ}
    (s : Paper1NegativeLocalStepScalarData p c D) :
    0 ≤ paperNegativePinnedOrbitModulus s :=
  le_trans zero_le_one (le_max_left 1 s.Λ)

theorem one_le_paperNegativePinnedOrbitModulus
    {p : CMParams} {c D : ℝ}
    (s : Paper1NegativeLocalStepScalarData p c D) :
    1 ≤ paperNegativePinnedOrbitModulus s :=
  le_max_left 1 s.Λ

theorem lambda_le_paperNegativePinnedOrbitModulus
    {p : CMParams} {c D : ℝ}
    (s : Paper1NegativeLocalStepScalarData p c D) :
    s.Λ ≤ paperNegativePinnedOrbitModulus s :=
  le_max_right 1 s.Λ






/-- Forget only the uniform modulus, retaining the lower-pinned bare trap. -/
theorem InLowerPinnedUniformModulusMonotoneTrap.toLowerPinned
    {κ M L : ℝ} {φ u : ℝ → ℝ}
    (hu : InLowerPinnedUniformModulusMonotoneTrap κ M L φ u) :
    InLowerPinnedMonotoneTrap κ M φ u :=
  ⟨hu.uniformTrap.bare, hu.lower⟩




/-- The compact lower-pinned uniform-modulus trap is inhabited.  We use the
upper barrier as its member; the raw floor lies below the plateau, and the
plateau already lies below the upper barrier. -/
theorem paperNegativePinnedUniformModulusTrap_nonempty
    {p : CMParams} {c D : ℝ}
    (hcond : PaperLemma42ExactConditions
      p c (kappa c) (negativeBranchTailCap p c) 1)
    (hD : paperDMin p.χ 1 (kappa c) (negativeBranchTailCap p c)
      p.m p.γ c < D)
    (hD1 : 1 ≤ D)
    (s : Paper1NegativeLocalStepScalarData p c D) :
    ∃ u, InLowerPinnedUniformModulusMonotoneTrap (kappa c) 1
      (paperNegativePinnedOrbitModulus s)
      (lowerBarrierRaw (kappa c) (negativeBranchTailCap p c) D) u := by
  have hgap : 0 < negativeBranchTailCap p c - kappa c :=
    sub_pos.mpr hcond.hgap
  have hDpos : 0 < D := D_pos_of_paperDMin_lt hcond hD
  have hExp : Real.exp
      (-kappa c * lowerBarrierXPlus (kappa c)
        (negativeBranchTailCap p c) D) ≤ 1 :=
    lowerBarrierExpXPlus_le_one_of_one_le_D
      hcond.hκ0 hgap hD1 hcond.hM
  have hplat : InMonotoneWaveTrapSet (kappa c) 1
      (lowerBarrierPlateau (kappa c) (negativeBranchTailCap p c) D) :=
    lowerBarrierPlateau_mem_InMonotoneWaveTrapSet_of_exp_xplus_le
      hcond.hκ0 hgap hDpos hExp
  refine ⟨upperBarrier (kappa c) 1, ?_⟩
  refine
    { uniformTrap :=
        { bare := upperBarrier_mem_InMonotoneWaveTrapSet
            hcond.hκ0.le zero_le_one
          modulus := ?_ }
      lower := ?_ }
  · intro x y
    exact (hcond.upperBarrier_barLip x y).trans
      (mul_le_mul_of_nonneg_right
        (one_le_paperNegativePinnedOrbitModulus s) (abs_nonneg _))
  · intro x
    exact (lowerBarrierRaw_le_plateau hcond.hκ0 hgap hDpos x).trans
      (hplat.le_upperBarrier x)

















section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
