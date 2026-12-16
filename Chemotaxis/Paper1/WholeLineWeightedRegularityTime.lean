/-
  Chemotaxis/Paper1/WholeLineWeightedRegularityTime.lean

  Dominated-convergence-free time differentiation of whole-line quadratic
  energies.  The analytic input is differentiability in the Hilbert space
  `L²(ℝ)`; the scalar energy identity is then the norm-square chain rule.
-/
import Chemotaxis.Paper1.Theorem12WeightedEnergy
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space

open Filter MeasureTheory Topology
open scoped RealInnerProductSpace Topology

noncomputable section

namespace Chemotaxis.Paper1


/-- The concrete real `L²` space on the whole line. -/
abbrev WholeLineRealL2 := MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)

/-- A pointwise representative realizes the whole-line half energy as half
the squared norm of its `L²` class. -/
theorem wholeLineHalfEnergy_eq_halfNormSq_of_aeEq
    {phi : ℝ → ℝ → ℝ} {t : ℝ} (Z : WholeLineRealL2)
    (hrep : (Z : ℝ → ℝ) =ᵐ[volume] phi t) :
    Chemotaxis.Paper1.wholeLineHalfEnergy phi t =
      (1 / 2 : ℝ) * ‖Z‖ ^ 2 := by
  rw [Chemotaxis.Paper1.wholeLineHalfEnergy,
    MeasureTheory.integral_const_mul]
  rw [← real_inner_self_eq_norm_sq Z, MeasureTheory.L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hrep] with x hx
  simp [hx, pow_two]

/-- The real `L²` inner product is the integral of the product of any two
chosen pointwise representatives. -/
theorem wholeLineIntegral_mul_eq_inner_of_aeEq
    {phi psi : ℝ → ℝ} (Z Zt : WholeLineRealL2)
    (hrep : (Z : ℝ → ℝ) =ᵐ[volume] phi)
    (htrep : (Zt : ℝ → ℝ) =ᵐ[volume] psi) :
    (∫ x : ℝ, phi x * psi x) = ⟪Z, Zt⟫ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hrep, htrep] with x hx htx
  rw [hx, htx]
  symm
  calc
    ⟪phi x, psi x⟫ =
        ⟪phi x • (1 : ℝ), psi x • (1 : ℝ)⟫ := by simp
    _ = phi x * psi x * ⟪(1 : ℝ), (1 : ℝ)⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    _ = phi x * psi x := by
      rw [real_inner_self_eq_norm_sq]
      norm_num



section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
