/-
  Whole-line Green closed graph for the adaptive Rothe diagonal.

  The compactness input below asks only for a locally-uniform cluster of the
  actual Green sources, with their common global bound.  All passage from that
  source cluster to the self implicit step is proved here.
-/
import Chemotaxis.Paper1.WavePaperRotheCompactness
import Chemotaxis.Paper1.WavePaperTermConvergence
import Chemotaxis.Paper1.WaveFrozenEllipticValueDep
import Chemotaxis.Paper1.WavePaperStationaryFloor

open Filter Topology Set MeasureTheory

noncomputable section

namespace Chemotaxis.Paper1



/-- Derivative data and global first/second derivative bounds inherited by a
bounded whole-line Green limit.  This is shared by the parameterized and the
single-orbit closed-graph specializations. -/
theorem greenLimit_derivative_data
    {c lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    {U R : ℝ → ℝ} {B : ℝ}
    (hUgreen : U = fun x => greenConv c lam R x)
    (hRcont : Continuous R) (hRbound : ∀ x, |R x| ≤ B)
    (hUabs : ∀ x, |U x| ≤ M) :
    (∀ x, HasDerivAt U (deriv U x) x) ∧
      (∀ x, HasDerivAt (fun y => deriv U y) (iteratedDeriv 2 U x) x) ∧
      ∃ C1 C2, 0 ≤ C1 ∧ 0 ≤ C2 ∧
        (∀ x, |deriv U x| ≤ C1) ∧
        ∀ x, |iteratedDeriv 2 U x| ≤ C2 := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg (R 0)) (hRbound 0)
  have hRhi : ∀ x,
      IntegrableOn (gWeight (greenRootPlus c lam) R) (Set.Ioi x) :=
    fun x => gWeight_integrableOn_Ioi_of_bounded
      (greenRootPlus_pos (c := c) hlam) hRcont hRbound x
  have hRlo : ∀ x,
      IntegrableOn (gWeight (greenRootMinus c lam) R) (Set.Iic x) :=
    fun x => gWeight_integrableOn_Iic_of_bounded
      (greenRootMinus_neg (c := c) hlam) hRcont hRbound x
  have hUhas : ∀ x, HasDerivAt U (deriv U x) x := by
    intro x
    have hgc := greenConv_hasDerivAt
      (c := c) (lam := lam) hRcont hRhi hRlo x
    rw [hUgreen]
    simpa [hgc.deriv] using hgc
  have hUderivEq :
      (fun x => deriv U x) = fun x => greenConvDeriv c lam R x := by
    funext x
    have hgc := greenConv_hasDerivAt
      (c := c) (lam := lam) hRcont hRhi hRlo x
    have heq := congrArg (fun f : ℝ → ℝ => deriv f x) hUgreen
    exact heq.trans hgc.deriv
  have hUiterEq : ∀ x,
      iteratedDeriv 2 U x = greenConvDeriv2 c lam R x := by
    intro x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
    change deriv (fun y => deriv U y) x = greenConvDeriv2 c lam R x
    rw [hUderivEq]
    exact (greenConvDeriv_hasDerivAt
      (c := c) (lam := lam) hRcont hRhi hRlo x).deriv
  have hUhas2 : ∀ x,
      HasDerivAt (fun y => deriv U y) (iteratedDeriv 2 U x) x := by
    intro x
    rw [hUderivEq, hUiterEq]
    exact greenConvDeriv_hasDerivAt
      (c := c) (lam := lam) hRcont hRhi hRlo x
  let C1 : ℝ := 2 * (greenDelta c lam)⁻¹ * B
  have hC10 : 0 ≤ C1 := by
    dsimp [C1]
    exact mul_nonneg
      (mul_nonneg (by norm_num)
        (inv_pos.mpr (greenDelta_pos (c := c) hlam)).le)
      hB0
  have hC1 : ∀ x, |deriv U x| ≤ C1 := by
    intro x
    have hbd := greenConvDeriv_abs_le
      (c := c) (lam := lam) hlam hRbound hRhi hRlo x
    simpa [C1, hUderivEq] using hbd
  have hUsecond : ∀ x,
      iteratedDeriv 2 U x = -R x - c * deriv U x + lam * U x := by
    intro x
    have hsolve :
        iteratedDeriv 2 U x + c * deriv U x - lam * U x = -R x := by
      rw [hUiterEq x, congrFun hUderivEq x, congrFun hUgreen x]
      exact greenConv_solves (c := c) (lam := lam) hlam (H := R) x
    linarith
  let C2 : ℝ := B + |c| * C1 + |lam| * M
  have hC20 : 0 ≤ C2 := by
    dsimp [C2]
    positivity
  have hC2 : ∀ x, |iteratedDeriv 2 U x| ≤ C2 := by
    intro x
    rw [hUsecond x]
    calc
      |-R x - c * deriv U x + lam * U x|
          ≤ |-R x - c * deriv U x| + |lam * U x| := abs_add_le _ _
      _ ≤ (|-R x| + |-(c * deriv U x)|) + |lam * U x| := by
        exact add_le_add (abs_add_le _ _) le_rfl
      _ = |R x| + |c| * |deriv U x| + |lam| * |U x| := by
        rw [abs_neg, abs_neg, abs_mul, abs_mul]
      _ ≤ C2 := by
        dsimp [C2]
        have hc := mul_le_mul_of_nonneg_left (hC1 x) (abs_nonneg c)
        have hl := mul_le_mul_of_nonneg_left (hUabs x) (abs_nonneg lam)
        linarith [hRbound x]
  exact ⟨hUhas, hUhas2, C1, C2, hC10, hC20, hC1, hC2⟩


section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
