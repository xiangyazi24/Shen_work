import Chemotaxis.Paper1.Theorem12RootObstruction

open Chemotaxis.Paper1

noncomputable section

namespace Chemotaxis.Paper1

/-!
# The explicit coefficient budgets in Paper 1 (5.20)--(5.33)

This file transcribes the scalar constants used by the exact mean-value
difference equation in Section 5.  The estimates applying these constants to
a Cauchy solution are kept separate from this algebraic layer.
-/

def waveSigma : ℝ := 1 / 6

/-- The `b₁` bound displayed in (5.20). -/
def fluxB1Cap (p : CMParams) (M : ℝ) : ℝ :=
  p.m * M ^ (p.m + p.γ - 1)











theorem fluxB1Cap_nonneg (p : CMParams) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ fluxB1Cap p M := by
  unfold fluxB1Cap
  exact mul_nonneg (le_trans zero_le_one p.hm) (Real.rpow_nonneg hM _)










section Theorem12Section5BudgetsAxiomAudit
end Theorem12Section5BudgetsAxiomAudit

end Chemotaxis.Paper1
