import Chemotaxis.Paper1.WaveLocalUniformCubeApproximation
import Chemotaxis.Paper1.WaveLemma42Paper

namespace Chemotaxis.Paper1

open Filter Topology

noncomputable section



/-! ## Concrete order-cube mesh for the lower-pinned wave map -/



















lemma lowerBarrierRaw_le_plateau
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hD : 0 < D) (x : ℝ) :
    lowerBarrierRaw κ κtilde D x ≤ lowerBarrierPlateau κ κtilde D x := by
  by_cases hx : x ≤ lowerBarrierXPlus κ κtilde D
  · rw [lowerBarrierPlateau_eq_const_of_le hx]
    have hmono : MonotoneOn (lowerBarrierRaw κ κtilde D)
        (Set.Iic (lowerBarrierXPlus κ κtilde D)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic _)
      · exact (lowerBarrierRaw_continuous κ κtilde D).continuousOn
      · intro y _hy
        exact (lowerBarrierRaw_hasDerivAt κ κtilde D y).differentiableAt
          |>.differentiableWithinAt
      · intro y hy
        have hyle : y ≤ lowerBarrierXPlus κ κtilde D := by
          exact le_of_lt (by simpa using hy)
        exact lowerBarrierRaw_deriv_nonneg_of_le_xplus hκ hgap hD hyle
    exact hmono hx (by simp) hx
  · have hxlt : lowerBarrierXPlus κ κtilde D < x := lt_of_not_ge hx
    rw [lowerBarrierPlateau_eq_raw_of_xplus_lt hxlt]










lemma plateau_le_of_lowerPinnedRaw
    {κ M κtilde D : ℝ} {u : ℝ → ℝ}
    (hu : InLowerPinnedMonotoneTrap κ M (lowerBarrierRaw κ κtilde D) u)
    (x : ℝ) :
    lowerBarrierPlateau κ κtilde D x ≤ u x := by
  by_cases hx : x ≤ lowerBarrierXPlus κ κtilde D
  · rw [lowerBarrierPlateau_eq_const_of_le hx]
    exact le_trans (hu.lower (lowerBarrierXPlus κ κtilde D))
      (hu.bare.antitone hx)
  · have hxlt : lowerBarrierXPlus κ κtilde D < x := lt_of_not_ge hx
    rw [lowerBarrierPlateau_eq_raw_of_xplus_lt hxlt]
    exact hu.lower x










lemma lowerBarrierExpXPlus_le_one_of_one_le_D
    {κ κtilde D M : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hD1 : 1 ≤ D) (hM1 : 1 ≤ M) :
    Real.exp (-κ * lowerBarrierXPlus κ κtilde D) ≤ M := by
  have hκtilde_pos : 0 < κtilde := by linarith
  have hargpos : 0 < κtilde * D / κ := by positivity
  have hκ_le : κ ≤ κtilde * D := by
    have hκ_le_κtilde : κ ≤ κtilde := by linarith
    calc
      κ ≤ κtilde := hκ_le_κtilde
      _ = κtilde * 1 := by ring
      _ ≤ κtilde * D := mul_le_mul_of_nonneg_left hD1 hκtilde_pos.le
  have harg_ge_one : 1 ≤ κtilde * D / κ := by
    rw [le_div_iff₀ hκ]
    simpa [one_mul] using hκ_le
  have hlog_nonneg : 0 ≤ Real.log (κtilde * D / κ) :=
    Real.log_nonneg harg_ge_one
  have hxplus_nonneg : 0 ≤ lowerBarrierXPlus κ κtilde D := by
    unfold lowerBarrierXPlus
    exact div_nonneg hlog_nonneg hgap.le
  have hexp_le_one :
      Real.exp (-κ * lowerBarrierXPlus κ κtilde D) ≤ 1 := by
    have hle0 : -κ * lowerBarrierXPlus κ κtilde D ≤ 0 := by
      nlinarith [mul_nonneg hκ.le hxplus_nonneg]
    exact Real.exp_le_one_iff.mpr hle0
  exact le_trans hexp_le_one hM1



























end

end Chemotaxis.Paper1
