import Chemotaxis.Paper1.WavePaperAdaptiveClosedGraph

open Chemotaxis.Paper1

open Filter Topology Set

noncomputable section

namespace Chemotaxis.Paper1

/-- Non-diagonal local-uniform continuity of the actual paper Green source.
The frozen profile, old iterate, and new iterate may vary independently; the
only first-order input is convergence of the new-iterate derivatives. -/
theorem paperStepSource_locallyUniform_nonDiagonal
    (p : CMParams) {c lam M κ : ℝ}
    {us Zs Ws : ℕ → ℝ → ℝ} {u Z W : ℝ → ℝ}
    (hM : 0 < M)
    (husTrap : ∀ n, InMonotoneWaveTrapSet κ M (us n))
    (huTrap : InMonotoneWaveTrapSet κ M u)
    (hWs0 : ∀ n x, 0 ≤ Ws n x) (hWsM : ∀ n x, Ws n x ≤ M)
    (hW0 : ∀ x, 0 ≤ W x) (hWM : ∀ x, W x ≤ M)
    (hus : LocallyUniformConverges us u)
    (hZs : LocallyUniformConverges Zs Z)
    (hWs : LocallyUniformConverges Ws W)
    (hWds : LocallyUniformConverges
      (fun n x => deriv (Ws n) x) (fun x => deriv W x))
    (hbddDerivW : LocallyBoundedOnCompacts (fun x => deriv W x)) :
    LocallyUniformConverges
      (fun n => paperStepSource p c lam (us n) (Zs n) (Ws n))
      (paperStepSource p c lam u Z W) := by
  have hM0 : 0 ≤ M := hM.le
  have hV : LocallyUniformConverges
      (fun n => frozenElliptic p (us n)) (frozenElliptic p u) :=
    frozenEllipticDependence p hM0 us u husTrap huTrap hus
  have hVd : LocallyUniformConverges
      (fun n x => deriv (frozenElliptic p (us n)) x)
      (fun x => deriv (frozenElliptic p u) x) :=
    frozenEllipticDerivDependence p hM0 us u husTrap huTrap hus
  have hpowM1 : LocallyUniformConverges
      (fun n x => (Ws n x) ^ (p.m - 1))
      (fun x => (W x) ^ (p.m - 1)) :=
    hWs.rpow_of_nonneg_le (by linarith [p.hm]) hM0 hWs0 hWsM hW0 hWM
  have hpowA : LocallyUniformConverges
      (fun n x => (Ws n x) ^ p.α) (fun x => (W x) ^ p.α) :=
    hWs.rpow_of_nonneg_le (by linarith [p.hα]) hM0 hWs0 hWsM hW0 hWM
  have hpowMG : LocallyUniformConverges
      (fun n x => (Ws n x) ^ (p.m + p.γ - 1))
      (fun x => (W x) ^ (p.m + p.γ - 1)) :=
    hWs.rpow_of_nonneg_le (by linarith [p.hm, p.hγ]) hM0
      hWs0 hWsM hW0 hWM
  have hbddW : LocallyBoundedOnCompacts W :=
    LocallyBoundedOnCompacts.of_global_bound hM0 (fun x => by
      rw [abs_of_nonneg (hW0 x)]
      exact hWM x)
  have hMγ0 : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM0 p.γ
  have hbddV : LocallyBoundedOnCompacts (frozenElliptic p u) :=
    LocallyBoundedOnCompacts.of_global_bound hMγ0 (fun x => by
      rw [abs_of_nonneg (frozenElliptic_nonneg p huTrap.nonneg x)]
      exact frozenElliptic_le_rpow_of_inWaveTrapSet p hM huTrap.trap x)
  have hbddVd : LocallyBoundedOnCompacts
      (fun x => deriv (frozenElliptic p u) x) :=
    LocallyBoundedOnCompacts.of_global_bound hMγ0 (fun x =>
      le_trans
        (frozenElliptic_deriv_abs_le p huTrap.trap.cunif_bdd huTrap.nonneg x)
        (frozenElliptic_le_rpow_of_inWaveTrapSet p hM huTrap.trap x))
  have hMm10 : 0 ≤ M ^ (p.m - 1) := Real.rpow_nonneg hM0 _
  have hbddPowM1 : LocallyBoundedOnCompacts
      (fun x => (W x) ^ (p.m - 1)) :=
    LocallyBoundedOnCompacts.of_global_bound hMm10 (fun x => by
      rw [abs_of_nonneg (Real.rpow_nonneg (hW0 x) _)]
      exact Real.rpow_le_rpow (hW0 x) (hWM x) (by linarith [p.hm]))
  have hMα0 : 0 ≤ M ^ p.α := Real.rpow_nonneg hM0 _
  have hbddPowA : LocallyBoundedOnCompacts (fun x => (W x) ^ p.α) :=
    LocallyBoundedOnCompacts.of_global_bound hMα0 (fun x => by
      rw [abs_of_nonneg (Real.rpow_nonneg (hW0 x) _)]
      exact Real.rpow_le_rpow (hW0 x) (hWM x) (by linarith [p.hα]))
  have hMmg0 : 0 ≤ M ^ (p.m + p.γ - 1) := Real.rpow_nonneg hM0 _
  have hbddPowMG : LocallyBoundedOnCompacts
      (fun x => (W x) ^ (p.m + p.γ - 1)) :=
    LocallyBoundedOnCompacts.of_global_bound hMmg0 (fun x => by
      rw [abs_of_nonneg (Real.rpow_nonneg (hW0 x) _)]
      exact Real.rpow_le_rpow (hW0 x) (hWM x)
        (by linarith [p.hm, p.hγ]))
  have hVdWd : LocallyUniformConverges
      (fun n x => deriv (frozenElliptic p (us n)) x * deriv (Ws n) x)
      (fun x => deriv (frozenElliptic p u) x * deriv W x) :=
    hVd.mul hWds hbddVd hbddDerivW
  have hbddVdWd : LocallyBoundedOnCompacts
      (fun x => deriv (frozenElliptic p u) x * deriv W x) :=
    hbddVd.mul hbddDerivW
  have hchemCore : LocallyUniformConverges
      (fun n => paperWaveChemCore p (us n) (Ws n))
      (paperWaveChemCore p u W) := by
    have hmul := hpowM1.mul hVdWd hbddPowM1 hbddVdWd
    have hsimpa := hmul
    exact hsimpa
  have hchem : LocallyUniformConverges
      (fun n => paperWaveChemTerm p (us n) (Ws n))
      (paperWaveChemTerm p u W) := by
    have hsimpa := hchemCore.const_mul (-(p.χ * p.m))
    simp only [neg_mul] at hsimpa ⊢; exact hsimpa
  have hpowM1V : LocallyUniformConverges
      (fun n x => (Ws n x) ^ (p.m - 1) * frozenElliptic p (us n) x)
      (fun x => (W x) ^ (p.m - 1) * frozenElliptic p u x) :=
    hpowM1.mul hV hbddPowM1 hbddV
  have hleft : LocallyUniformConverges
      (fun n x => 1 - p.χ *
        ((Ws n x) ^ (p.m - 1) * frozenElliptic p (us n) x))
      (fun x => 1 - p.χ * ((W x) ^ (p.m - 1) * frozenElliptic p u x)) :=
    hpowM1V.const_mul p.χ |>.const_sub 1
  have hright : LocallyUniformConverges
      (fun n x => (Ws n x) ^ p.α - p.χ * (Ws n x) ^ (p.m + p.γ - 1))
      (fun x => (W x) ^ p.α - p.χ * (W x) ^ (p.m + p.γ - 1)) :=
    hpowA.sub (hpowMG.const_mul p.χ)
  have hbracket : LocallyUniformConverges
      (fun n => paperWaveReactionBracket p (us n) (Ws n))
      (paperWaveReactionBracket p u W) := by
    have hsimpa := hleft.sub hright
    exact hsimpa
  have hbddM1V : LocallyBoundedOnCompacts
      (fun x => (W x) ^ (p.m - 1) * frozenElliptic p u x) :=
    hbddPowM1.mul hbddV
  have hbddLeft : LocallyBoundedOnCompacts
      (fun x => 1 - p.χ * ((W x) ^ (p.m - 1) * frozenElliptic p u x)) :=
    (hbddM1V.const_mul p.χ).const_sub 1
  have hbddRight : LocallyBoundedOnCompacts
      (fun x => (W x) ^ p.α - p.χ * (W x) ^ (p.m + p.γ - 1)) :=
    hbddPowA.sub (hbddPowMG.const_mul p.χ)
  have hbddBracket : LocallyBoundedOnCompacts
      (paperWaveReactionBracket p u W) := by
    have hsimpa := hbddLeft.sub hbddRight
    exact hsimpa
  have hreaction : LocallyUniformConverges
      (fun n => paperWaveReactionTerm p (us n) (Ws n))
      (paperWaveReactionTerm p u W) := by
    have hmul := hWs.mul hbracket hbddW hbddBracket
    have hsimpa := hmul
    exact hsimpa
  have hnonlinear : LocallyUniformConverges
      (fun n x => paperWaveChemTerm p (us n) (Ws n) x +
        paperWaveReactionTerm p (us n) (Ws n) x)
      (fun x => paperWaveChemTerm p u W x + paperWaveReactionTerm p u W x) :=
    hchem.add hreaction
  have hlinear : LocallyUniformConverges
      (fun n x => lam * Zs n x) (fun x => lam * Z x) :=
    hZs.const_mul lam
  have hsum := hnonlinear.add hlinear
  have hseqEq :
      (fun n => paperStepSource p c lam (us n) (Zs n) (Ws n)) =
        fun n x => paperWaveChemTerm p (us n) (Ws n) x +
          paperWaveReactionTerm p (us n) (Ws n) x + lam * Zs n x := by
    funext n x
    unfold paperStepSource paperStepNonlinearity paperWaveChemTerm
      paperWaveChemCore paperWaveReactionTerm paperWaveReactionBracket
    ring
  have hlimitEq : paperStepSource p c lam u Z W =
      fun x => paperWaveChemTerm p u W x +
        paperWaveReactionTerm p u W x + lam * Z x := by
    funext x
    unfold paperStepSource paperStepNonlinearity paperWaveChemTerm
      paperWaveChemCore paperWaveReactionTerm paperWaveReactionBracket
    ring
  rw [hseqEq, hlimitEq]
  exact hsum






section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
