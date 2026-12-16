import Chemotaxis.Paper1.WavePositivePlateauComparison

open Filter Topology Set Real

noncomputable section

namespace Chemotaxis.Paper1

/-- The height of the two-exponential lower barrier at its critical point is
the second scalar entry in `constantSubsolutionThreshold`. -/
theorem lowerBarrierRaw_xplus_eq_constantSubsolutionTail
    {κ κtilde D : ℝ}
    (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    lowerBarrierRaw κ κtilde D (lowerBarrierXPlus κ κtilde D) =
      (κ / (κtilde * D)) ^ (κ / (κtilde - κ)) *
        (1 - κ / κtilde) := by
  have hκtilde : 0 < κtilde := by linarith
  have hbase : 0 < κ / (κtilde * D) := by positivity
  have harg : 0 < κtilde * D / κ := by positivity
  have hinv : κtilde * D / κ = (κ / (κtilde * D))⁻¹ := by
    field_simp [ne_of_gt hκ, ne_of_gt hκtilde, ne_of_gt hD]
  have hX :
      lowerBarrierXPlus κ κtilde D =
        Real.log (κtilde * D / κ) / (κtilde - κ) := rfl
  have hgapX :
      Real.exp (-(κtilde - κ) * lowerBarrierXPlus κ κtilde D) =
        κ / (κtilde * D) := by
    rw [hX]
    have hexponent :
        -(κtilde - κ) *
            (Real.log (κtilde * D / κ) / (κtilde - κ)) =
          Real.log (κ / (κtilde * D)) := by
      rw [hinv, Real.log_inv]
      field_simp [ne_of_gt hgap]
    rw [hexponent, Real.exp_log hbase]
  have hκX :
      Real.exp (-κ * lowerBarrierXPlus κ κtilde D) =
        (κ / (κtilde * D)) ^ (κ / (κtilde - κ)) := by
    rw [Real.rpow_def_of_pos hbase]
    rw [hX, hinv, Real.log_inv]
    congr 1
    field_simp [ne_of_gt hgap]
  rw [lowerBarrierRaw_eq_exp_mul, hκX]
  rw [hgapX]
  field_simp [ne_of_gt hκtilde, ne_of_gt hD]

/-- The patched barrier never exceeds its constant left-hand height. -/
theorem lowerBarrierPlateau_le_value_at_xplus
    {κ κtilde D x : ℝ}
    (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    lowerBarrierPlateau κ κtilde D x ≤
      lowerBarrierRaw κ κtilde D (lowerBarrierXPlus κ κtilde D) := by
  by_cases hx : x ≤ lowerBarrierXPlus κ κtilde D
  · rw [lowerBarrierPlateau_eq_const_of_le hx]
  · have hxgt : lowerBarrierXPlus κ κtilde D < x := lt_of_not_ge hx
    rw [lowerBarrierPlateau_eq_raw_of_xplus_lt hxgt]
    exact lowerBarrierRaw_antitoneOn_Ici_xplus hκ hgap hD
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hxgt.le) hxgt.le



section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
