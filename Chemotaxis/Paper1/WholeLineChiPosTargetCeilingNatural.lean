import Chemotaxis.Paper1.WholeLineWeightedRegularityChiZeroKPPFloorNatural

open Filter Topology Real

noncomputable section

namespace Chemotaxis.Paper1

/-!
# A target-capped scalar KPP ceiling

The ceiling relaxes exponentially from an initial height `D` toward a target
`Ahat > 1`.  Its rate can reserve a fixed positive-sensitivity defect while
remaining a supersolution of the scalar logistic reaction.
-/

/-- Exponentially relaxing ceiling from `D` toward the prescribed target
`Ahat`. -/
def chiPosTargetCeiling (Ahat D lam t : ℝ) : ℝ :=
  Ahat + (D - Ahat) * Real.exp (-lam * t)

@[simp] theorem chiPosTargetCeiling_zero (Ahat D lam : ℝ) :
    chiPosTargetCeiling Ahat D lam 0 = D := by
  simp [chiPosTargetCeiling]

theorem chiPosTargetCeiling_hasDerivAt (Ahat D lam t : ℝ) :
    HasDerivAt (chiPosTargetCeiling Ahat D lam)
      (-lam * (chiPosTargetCeiling Ahat D lam t - Ahat)) t := by
  have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) t := by
    simpa using (hasDerivAt_id t).const_mul (-lam)
  have hexp := hlin.exp
  convert (hasDerivAt_const t Ahat).add (hexp.const_mul (D - Ahat)) using 1 <;> (try rfl)
  simp [chiPosTargetCeiling]; ring

theorem chiPosTargetCeiling_ge_target
    {Ahat D lam t : ℝ} (hAD : Ahat ≤ D) :
    Ahat ≤ chiPosTargetCeiling Ahat D lam t := by
  unfold chiPosTargetCeiling
  exact le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hAD) (Real.exp_nonneg _))

theorem chiPosTargetCeiling_le_start
    {Ahat D lam t : ℝ} (hAD : Ahat ≤ D)
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    chiPosTargetCeiling Ahat D lam t ≤ D := by
  have hexp : Real.exp (-lam * t) ≤ 1 := by
    simpa using Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hlam ht))
  unfold chiPosTargetCeiling
  have hgap : 0 ≤ D - Ahat := sub_nonneg.mpr hAD
  nlinarith [mul_le_mul_of_nonneg_left hexp hgap]


theorem chiPosTargetCeiling_tendsto_target
    {Ahat D lam : ℝ} (hlam : 0 < lam) :
    Tendsto (chiPosTargetCeiling Ahat D lam) atTop (nhds Ahat) := by
  have hlin : Tendsto (fun t : ℝ => -lam * t) atTop atBot := by
    have hmul : Tendsto (fun t : ℝ => lam * t) atTop atTop :=
      tendsto_id.const_mul_atTop hlam
    have hsimpa := tendsto_neg_atTop_atBot.comp hmul
    simp only [neg_mul] at hsimpa ⊢; exact hsimpa
  have hexp : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hconstA : Tendsto (fun _t : ℝ => Ahat) atTop (nhds Ahat) :=
    tendsto_const_nhds
  have hconstGap : Tendsto (fun _t : ℝ => D - Ahat) atTop (nhds (D - Ahat)) :=
    tendsto_const_nhds
  change Tendsto
    (fun t : ℝ => Ahat + (D - Ahat) * Real.exp (-lam * t)) atTop (nhds Ahat)
  simpa using hconstA.add (hconstGap.mul hexp)






section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
