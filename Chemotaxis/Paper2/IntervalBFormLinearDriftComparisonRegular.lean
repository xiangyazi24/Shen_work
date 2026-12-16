import Chemotaxis.Paper2.IntervalBFormSquareHeatSubsolution
import Chemotaxis.PDE.ParabolicMaxPrinciple

open Set

noncomputable section

namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart

/-- Boundedness on the finite Neumann strip `[0,T] × [0,1]`. -/
def BoundedOnIntervalStrip (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Icc (0 : ℝ) 1, |u t x| ≤ M

/-- Coefficient assumptions for the interval linear drift-reaction operator.

The reaction entry is the uniform Lipschitz bound for
`z ↦ C t x * z` on the strip. -/
structure NeumannLinearDriftCoefficientsRegular
    (T : ℝ) (B C : ℝ → ℝ → ℝ) : Prop where
  drift_bounded : BoundedOnIntervalStrip T B
  reaction_bounded : BoundedOnIntervalStrip T C
  reaction_lipschitz :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ ⦃t x a b : ℝ⦄,
        t ∈ Set.Icc (0 : ℝ) T →
          x ∈ Set.Icc (0 : ℝ) 1 →
            |C t x * a - C t x * b| ≤ L * |a - b|

/-- Regularity fields shared by classical interval subsolutions. -/
structure NeumannLinearDriftSubSolutionRegularity
    (T : ℝ) (_B _C : ℝ → ℝ → ℝ) (w : ℝ → ℝ → ℝ) : Prop where
  continuousOn_rect :
    ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1)
  time_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      0 < t → t < T → x ∈ Set.Icc (0 : ℝ) 1 →
        HasDerivAt (fun τ : ℝ => w τ x)
          (Chemotaxis.PDE.ParabolicMaxPrinciple.dt w t x) t
  space_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      0 < t → t < T → x ∈ Set.Icc (0 : ℝ) 1 →
        HasDerivAt (fun y : ℝ => w t y)
          (Chemotaxis.PDE.ParabolicMaxPrinciple.dx w t x) x
  space_second_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      0 < t → t < T → x ∈ Set.Ioo (0 : ℝ) 1 →
        HasDerivAt
          (fun y : ℝ => Chemotaxis.PDE.ParabolicMaxPrinciple.dx w t y)
          (Chemotaxis.PDE.ParabolicMaxPrinciple.dxx w t x) x
  neumann :
    ∀ t, 0 < t → t < T →
      Chemotaxis.PDE.ParabolicMaxPrinciple.dx w t 0 = 0 ∧
        Chemotaxis.PDE.ParabolicMaxPrinciple.dx w t 1 = 0
  bounded : BoundedOnIntervalStrip T w

/-- Classical interval subsolution of
`w_t = w_xx + B w_x + C w` with homogeneous Neumann data. -/
structure IsClassicalNeumannLinearDriftSubSolution
    (T : ℝ) (B C : ℝ → ℝ → ℝ) (w : ℝ → ℝ → ℝ) : Prop
    extends NeumannLinearDriftSubSolutionRegularity T B C w where
  pde_le :
    ∀ ⦃t x : ℝ⦄,
      0 < t → t < T → x ∈ Set.Ioo (0 : ℝ) 1 →
        neumannLinearDriftResidual B C w t x ≤ 0

/-- Classical interval supersolution of
`u_t = u_xx + B u_x + C u` with homogeneous Neumann data. -/
structure IsClassicalNeumannLinearDriftSuperSolution
    (T : ℝ) (B C : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  continuousOn_rect :
    ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1)
  time_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      0 < t → t < T → x ∈ Set.Icc (0 : ℝ) 1 →
        HasDerivAt (fun τ : ℝ => u τ x)
          (Chemotaxis.PDE.ParabolicMaxPrinciple.dt u t x) t
  space_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      0 < t → t < T → x ∈ Set.Icc (0 : ℝ) 1 →
        HasDerivAt (fun y : ℝ => u t y)
          (Chemotaxis.PDE.ParabolicMaxPrinciple.dx u t x) x
  space_second_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      0 < t → t < T → x ∈ Set.Ioo (0 : ℝ) 1 →
        HasDerivAt
          (fun y : ℝ => Chemotaxis.PDE.ParabolicMaxPrinciple.dx u t y)
          (Chemotaxis.PDE.ParabolicMaxPrinciple.dxx u t x) x
  pde_ge :
    ∀ ⦃t x : ℝ⦄,
      0 < t → t < T → x ∈ Set.Ioo (0 : ℝ) 1 →
        0 ≤ neumannLinearDriftResidual B C u t x
  neumann :
    ∀ t, 0 < t → t < T →
      Chemotaxis.PDE.ParabolicMaxPrinciple.dx u t 0 = 0 ∧
        Chemotaxis.PDE.ParabolicMaxPrinciple.dx u t 1 = 0
  bounded : BoundedOnIntervalStrip T u

/-- Build the subsolution package once the analytic regularity and residual
inequality have both been supplied. -/
theorem NeumannLinearDriftSubSolutionRegularity.toSubSolution
    {T : ℝ} {B C w : ℝ → ℝ → ℝ}
    (hreg : NeumannLinearDriftSubSolutionRegularity T B C w)
    (hpde :
      ∀ ⦃t x : ℝ⦄,
        0 < t → t < T → x ∈ Set.Ioo (0 : ℝ) 1 →
          neumannLinearDriftResidual B C w t x ≤ 0) :
    IsClassicalNeumannLinearDriftSubSolution T B C w where
  continuousOn_rect := hreg.continuousOn_rect
  time_hasDerivAt := hreg.time_hasDerivAt
  space_hasDerivAt := hreg.space_hasDerivAt
  space_second_hasDerivAt := hreg.space_second_hasDerivAt
  neumann := hreg.neumann
  bounded := hreg.bounded
  pde_le := hpde

/-- Regular, non-bare Neumann comparison interface for the interval
drift-reaction equation. -/
def NeumannLinearDriftComparisonRegular
    (T : ℝ) (B C : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ w : ℝ → ℝ → ℝ,
    0 < T →
    NeumannLinearDriftCoefficientsRegular T B C →
    IsClassicalNeumannLinearDriftSuperSolution T B C u →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, u 0 x = u₀ x) →
    IsClassicalNeumannLinearDriftSubSolution T B C w →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, w 0 x ≤ u₀ x) →
    ∀ t x, 0 < t → t < T → x ∈ Set.Icc (0 : ℝ) 1 →
      w t x ≤ u t x






end Chemotaxis.Paper2.BFormPositiveDatumNegPart
