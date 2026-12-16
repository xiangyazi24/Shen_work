/-
  Paper1 positive upper-barrier contact refinements.

  This file keeps the statement assembly lean: it imports the existing
  kink-avoidance lemma only here, then exposes a narrower no-contact frontier for
  the two smooth branches of the positive upper barrier.
-/
import Chemotaxis.Paper1.WaveBarrierEstimates
import Chemotaxis.Paper1.WaveRotheMaxPrincipleClosers
import Chemotaxis.Paper1.WaveRotheSuperBarrier

open Chemotaxis.Paper1

open Filter Topology

namespace Chemotaxis.Paper1

noncomputable section

/-- The remaining analytic atom for the positive branch after the interface kink
is discharged by differentiability. -/
def PositiveUpperBarrierSmoothBranchNoContact
    (p : CMParams) (c : ℝ) (U : ℝ → ℝ) : Prop :=
  (∀ x, MChi p < Real.exp (-(kappa c) * x) →
      U x = MChi p → False) ∧
  (∀ x, Real.exp (-(kappa c) * x) < MChi p →
      U x = Real.exp (-(kappa c) * x) → False)

/-- Assemble the full contact-contradiction record from smooth-branch
no-contact plus an interface no-contact proof. -/
theorem PositiveUpperBarrierContactContradictions.of_smoothBranchNoContact
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (hsmooth : PositiveUpperBarrierSmoothBranchNoContact p c U)
    (hinterface :
      ∀ x, Real.exp (-(kappa c) * x) = MChi p →
        U x = MChi p → False) :
    PositiveUpperBarrierContactContradictions p c U :=
  { const_branch := hsmooth.1
    exp_branch := hsmooth.2
    interface := hinterface }

/-- A differentiable trapped profile cannot touch a `min(M, exp(-κx))` upper
barrier at its nonsmooth interface. -/
theorem upperBarrier_interfaceNoContact_of_profile_differentiable
    {κ M : ℝ} {U : ℝ → ℝ}
    (hκ : 0 < κ) (hM : 0 < M)
    (htrap : InMonotoneWaveTrapSet κ M U)
    (hUdiff : Differentiable ℝ U) :
    ∀ x, Real.exp (-κ * x) = M → U x = M → False := by
  intro x hx hUx
  have hbarrier_x : upperBarrier κ M x = M :=
    upperBarrier_eq_M_of_le_exp hx.ge
  have hmax : IsLocalMax (fun y => U y - upperBarrier κ M y) x := by
    dsimp [IsLocalMax, IsMaxFilter]
    refine Filter.Eventually.of_forall fun y => ?_
    have hy : U y - upperBarrier κ M y ≤ 0 :=
      sub_nonpos.mpr (htrap.le_upperBarrier y)
    have hx0 : U x - upperBarrier κ M x = 0 := by
      rw [hUx, hbarrier_x, sub_self]
    simpa [hx0] using hy
  exact maxSub_upperBarrier_ne_interface
    hκ hM (hUdiff x) hmax hx

/-- A differentiable trapped profile cannot touch the positive upper barrier at
the nonsmooth interface.  This reuses the existing kink-avoidance lemma for
local maxima of `U - upperBarrier`. -/
theorem positiveUpperBarrier_interfaceNoContact_of_profile_differentiable
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (hκ : 0 < kappa c) (hM : 0 < MChi p)
    (htrap : InMonotoneWaveTrapSet (kappa c) (MChi p) U)
    (hUdiff : Differentiable ℝ U) :
    ∀ x, Real.exp (-(kappa c) * x) = MChi p →
      U x = MChi p → False := by
  intro x hx hUx
  have hbarrier_x :
      upperBarrier (kappa c) (MChi p) x = MChi p :=
    upperBarrier_eq_M_of_le_exp hx.ge
  have hmax :
      IsLocalMax
        (fun y => U y - upperBarrier (kappa c) (MChi p) y) x := by
    dsimp [IsLocalMax, IsMaxFilter]
    refine Filter.Eventually.of_forall fun y => ?_
    have hy : U y - upperBarrier (kappa c) (MChi p) y ≤ 0 :=
      sub_nonpos.mpr (htrap.le_upperBarrier y)
    have hx0 :
        U x - upperBarrier (kappa c) (MChi p) x = 0 := by
      rw [hUx, hbarrier_x, sub_self]
    simpa [hx0] using hy
  exact
    maxSub_upperBarrier_ne_interface
      (κ := kappa c) (M := MChi p) (W := U) (x := x)
      hκ hM (hUdiff x) hmax hx



/-- Construction-site interface closure using regularity of the selected
profile only. -/
theorem PositiveUpperBarrierContactContradictions.of_smoothBranchNoContact_profile
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (hsmooth : PositiveUpperBarrierSmoothBranchNoContact p c U)
    (hκ : 0 < kappa c) (hM : 0 < MChi p)
    (htrap : InMonotoneWaveTrapSet (kappa c) (MChi p) U)
    (hUdiff : Differentiable ℝ U) :
    PositiveUpperBarrierContactContradictions p c U :=
  PositiveUpperBarrierContactContradictions.of_smoothBranchNoContact hsmooth
    (positiveUpperBarrier_interfaceNoContact_of_profile_differentiable
      hκ hM htrap hUdiff)

/-- Constant-branch contact with the upper trap level forces a full left
plateau by monotonicity. -/
theorem constBranch_contact_forces_left_plateau
    {κ M : ℝ} {U : ℝ → ℝ}
    (htrap : InMonotoneWaveTrapSet κ M U)
    {x : ℝ} (hUx : U x = M) :
    ∀ y, y ≤ x → U y = M := by
  intro y hy
  exact le_antisymm
    (htrap.le_M y)
    (by
      have hmono : U x ≤ U y := htrap.antitone hy
      simpa [hUx] using hmono)


/-- Strictly positive sensitivity pushes the positive-branch normalization above
`1`. -/
theorem one_lt_MChi_of_chi_pos_lt_one
    (p : CMParams) (hχ_pos : 0 < p.χ) (hχ_lt : p.χ < 1) :
    1 < MChi p := by
  have hden_pos : 0 < 1 - p.χ := by linarith
  have hbase_gt : 1 < 1 / (1 - p.χ) := by
    rw [lt_div_iff₀ hden_pos]
    linarith
  have hα_pos : 0 < p.α := lt_of_lt_of_le zero_lt_one p.hα
  have hexp_pos : 0 < 1 / p.α := div_pos one_pos hα_pos
  rw [MChi_eq_rpow_of_chi_pos p hχ_pos]
  exact Real.one_lt_rpow hbase_gt hexp_pos




/-- Pointwise second-derivative comparison against the exponential branch from
a local maximum of `U - expDecay κ`.

The regularity frontier supplies differentiability of `U` and of `deriv U`, but
not a `ContDiffAt ℝ 2 U x` package.  This bridge proves only the derivative
linearity needed at the point. -/
theorem iteratedDeriv2_le_expDecay_of_isLocalMax_sub
    {U : ℝ → ℝ} {κ x : ℝ}
    (hUdiff : Differentiable ℝ U)
    (hUd_diff : Differentiable ℝ (deriv U))
    (hmax : IsLocalMax (fun y => U y - expDecay κ y) x) :
    iteratedDeriv 2 U x ≤ iteratedDeriv 2 (expDecay κ) x := by
  have hUcont : ContinuousAt U x := (hUdiff x).continuousAt
  have hBcont : ContinuousAt (expDecay κ) x :=
    (expDecay_hasDerivAt κ x).continuousAt
  have hc : ContinuousAt (fun y => U y - expDecay κ y) x :=
    hUcont.sub hBcont
  have hnonpos :=
    iteratedDeriv2_nonpos_of_isLocalMax hmax hc
  have hderiv_sub_fun :
      deriv (fun y => U y - expDecay κ y) =
        fun y => deriv U y - deriv (expDecay κ) y := by
    funext y
    exact deriv_sub (hUdiff y)
      ((expDecay_hasDerivAt κ y).differentiableAt)
  have hExpDerivEq :
      deriv (expDecay κ) = fun y => -κ * expDecay κ y := by
    funext y
    exact expDecay_deriv κ y
  have hExpDerivDiff :
      DifferentiableAt ℝ (deriv (expDecay κ)) x := by
    rw [hExpDerivEq]
    exact ((expDecay_hasDerivAt κ x).const_mul (-κ)).differentiableAt
  have hsecond :
      deriv (fun y => deriv U y - deriv (expDecay κ) y) x =
        deriv (deriv U) x - deriv (deriv (expDecay κ)) x :=
    deriv_sub (hUd_diff x) hExpDerivDiff
  have hlin :
      iteratedDeriv 2 (fun y => U y - expDecay κ y) x =
        iteratedDeriv 2 U x - iteratedDeriv 2 (expDecay κ) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hderiv_sub_fun]
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hsecond
  rw [hlin] at hnonpos
  linarith

/-- At an exponential-branch contact, the stationary trapped profile is below
the frozen operator applied to the upper barrier.  This closes the
`exp_operator_compare_at_contact` field from trap membership, stationarity, and
the C² regularity frontier; no Route-A lower-pin data is used. -/
theorem positiveUpperBarrier_expOperatorCompareAtContact_of_profile_regularity
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (hM0 : 0 ≤ MChi p)
    (htrap : InMonotoneWaveTrapSet (kappa c) (MChi p) U)
    (hUdiff : Differentiable ℝ U)
    (hUd_diff : Differentiable ℝ (deriv U)) :
    ∀ x, Real.exp (-(kappa c) * x) < MChi p →
      U x = Real.exp (-(kappa c) * x) →
        frozenWaveOperator p c U U x ≤
          frozenWaveOperator p c U
            (upperBarrier (kappa c) (MChi p)) x := by
  intro x hx hUx
  let κ := kappa c
  have hxExp : expDecay κ x < MChi p := by
    simpa [κ, expDecay] using hx
  have hUx_exp : U x = expDecay κ x := by
    simpa [κ, expDecay] using hUx
  have hEqExp :
      upperBarrier κ (MChi p) =ᶠ[𝓝 x] expDecay κ :=
    upperBarrier_eventuallyEq_exp_of_lt (κ := κ) (M := MChi p) hx
  have hmax : IsLocalMax (fun y => U y - expDecay κ y) x := by
    dsimp [IsLocalMax, IsMaxFilter]
    have hx0 : U x - expDecay κ x = 0 := by
      rw [hUx_exp, sub_self]
    filter_upwards [hEqExp] with y hy
    have hy_le : U y - upperBarrier κ (MChi p) y ≤ 0 :=
      sub_nonpos.mpr (htrap.le_upperBarrier y)
    have hy_le_exp : U y - expDecay κ y ≤ 0 := by
      simpa [hy] using hy_le
    simpa [hx0] using hy_le_exp
  have hφderiv :
      deriv (fun y => U y - expDecay κ y) x = 0 :=
    hmax.deriv_eq_zero
  have hderiv_sub :
      deriv (fun y => U y - expDecay κ y) x =
        deriv U x - deriv (expDecay κ) x :=
    deriv_sub (hUdiff x)
      ((expDecay_hasDerivAt κ x).differentiableAt)
  have hderiv1 : deriv U x = deriv (expDecay κ) x := by
    rw [hderiv_sub] at hφderiv
    linarith
  have hderiv2 :
      iteratedDeriv 2 U x ≤ iteratedDeriv 2 (expDecay κ) x :=
    iteratedDeriv2_le_expDecay_of_isLocalMax_sub
      hUdiff hUd_diff hmax
  have hWmem : U x ∈ Set.Icc (0 : ℝ) (MChi p) :=
    ⟨htrap.nonneg x, htrap.le_M x⟩
  have hBmem : expDecay κ x ∈ Set.Icc (0 : ℝ) (MChi p) :=
    ⟨(expDecay_pos κ x).le, le_of_lt hxExp⟩
  have hBW : expDecay κ x ≤ U x := by
    exact le_of_eq hUx_exp.symm
  have hchem_zero :
      deriv (chemFlux p U U) x - deriv (chemFlux p U (expDecay κ)) x = 0 := by
    have hsplit :=
      chemFlux_increment_split (p := p) (u := U) (W := U)
        (B := expDecay κ) (x₀ := x)
        htrap.trap.cunif_bdd htrap.nonneg
        (hUdiff x) ((expDecay_hasDerivAt κ x).differentiableAt)
        hderiv1
    have hpow_m1 :
        (U x) ^ (p.m - 1) - (expDecay κ x) ^ (p.m - 1) = 0 := by
      rw [hUx_exp]
      ring
    have hpow_m :
        (U x) ^ p.m - (expDecay κ x) ^ p.m = 0 := by
      rw [hUx_exp]
      ring
    rw [hsplit, hpow_m1, hpow_m]
    ring
  have hchem :
      -p.χ *
          (deriv (chemFlux p U U) x -
            deriv (chemFlux p U (expDecay κ)) x)
        ≤ (0 : ℝ) * (U x - expDecay κ x) := by
    rw [hchem_zero]
    ring_nf
    exact le_rfl
  have hstep :=
    implicitStep_oneSided_max_estimate (p := p) (c := c)
      (M := MChi p) (C_chem := 0) (u := U)
      (W := U) (B := expDecay κ) (x₀ := x)
      hM0 hWmem hBmem hBW hderiv1 hderiv2 hchem
  have hdiff_le0 :
      frozenWaveOperator p c U U x -
        frozenWaveOperator p c U (expDecay κ) x ≤ 0 := by
    simpa [hUx_exp] using hstep
  have hle_exp :
      frozenWaveOperator p c U U x ≤
        frozenWaveOperator p c U (expDecay κ) x := by
    linarith
  rw [frozenWaveOperator_upperBarrier_exp_region_eq
    (p := p) (c := c) (κ := κ) (M := MChi p) (u := U) (x := x) hxExp]
  exact hle_exp


/-- Finer smooth-branch frontier for the positive upper barrier.

The constant branch is reduced to a no-left-plateau statement.  The exponential
branch is now reduced only to strict upper super-barrier residual at contact:
the operator comparison is closed above from regular stationary data. -/
structure PositiveUpperBarrierRemainingContactCondition
    (p : CMParams) (c : ℝ) (U : ℝ → ℝ) : Prop where
  no_const_left_plateau :
    ∀ x, MChi p < Real.exp (-(kappa c) * x) →
      (∀ y, y ≤ x → U y = MChi p) → False
  exp_strict_super_at_contact :
    ∀ x, Real.exp (-(kappa c) * x) < MChi p →
      U x = Real.exp (-(kappa c) * x) →
        frozenWaveOperator p c U
          (upperBarrier (kappa c) (MChi p)) x < 0


/-- Under `0 < χ`, the constant-branch residual is discharged from the profile
limit, so only strict exponential contact remains. -/
structure PositiveUpperBarrierExpStrictContactCondition
    (p : CMParams) (c : ℝ) (U : ℝ → ℝ) : Prop where
  exp_strict_super_at_contact :
    ∀ x, Real.exp (-(kappa c) * x) < MChi p →
      U x = Real.exp (-(kappa c) * x) →
        frozenWaveOperator p c U
          (upperBarrier (kappa c) (MChi p)) x < 0










/-- Profile-wise regularity version used at the Route-A construction site. -/
theorem positiveUpperBarrierSmoothBranchNoContact_of_remainingCondition_profile
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (hM0 : 0 ≤ MChi p)
    (htrap : InMonotoneWaveTrapSet (kappa c) (MChi p) U)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0)
    (hUdiff : Differentiable ℝ U)
    (hUd_diff : Differentiable ℝ (deriv U))
    (hres : PositiveUpperBarrierRemainingContactCondition p c U) :
    PositiveUpperBarrierSmoothBranchNoContact p c U := by
  constructor
  · intro x hx hUx
    exact hres.no_const_left_plateau x hx
      (constBranch_contact_forces_left_plateau htrap hUx)
  · intro x hx hUx
    have hcmp :=
      positiveUpperBarrier_expOperatorCompareAtContact_of_profile_regularity
        hM0 htrap hUdiff hUd_diff x hx hUx
    have hstrict := hres.exp_strict_super_at_contact x hx hUx
    have hnonneg :
        0 ≤ frozenWaveOperator p c U
          (upperBarrier (kappa c) (MChi p)) x := by
      simpa [hstat x] using hcmp
    exact (not_lt_of_ge hnonneg) hstrict



























section AxiomAudit
end AxiomAudit

end

end Chemotaxis.Paper1
