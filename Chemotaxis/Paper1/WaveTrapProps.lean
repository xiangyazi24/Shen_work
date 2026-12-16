/-
  Trap-property lemmas for the monotone wave trap set.

  These discharge the `mk_auto_limits` hypotheses for the B1 traveling-wave
  existence assembly that are pure trap-membership facts (independent of the
  Schauder fixed-point construction):

  * uniform boundedness of a trap profile, and
  * the right limit U → 0 at +∞.

  Both follow directly from `InMonotoneWaveTrapSet κ M U` membership.
  (Strict positivity 0 < U is NOT a trap-membership fact — see the module
  comment at the end.)
-/
import Chemotaxis.Paper1.TravelingWaveEstimates
import Chemotaxis.Paper1.WaveRotheStep
import Chemotaxis.Paper1.WaveRotheStationary
import Mathlib
import Chemotaxis.Paper1.TravelingWaveDefinitions

open Chemotaxis.Paper1

open Filter Topology Set MeasureTheory

namespace Chemotaxis.Paper1







/-- Non-triviality of a nonnegative wave profile: positive somewhere.

This is the non-vacuous pin needed before applying the strong maximum
principle.  The zero profile does not satisfy it, while a positive decaying
traveling wave does. -/
def ProfileNontrivial (U : ℝ → ℝ) : Prop :=
  ∃ x : ℝ, 0 < U x

theorem not_profileNontrivial_zero :
    ¬ ProfileNontrivial (fun _ : ℝ => (0 : ℝ)) := by
  rintro ⟨x, hx⟩
  exact (lt_irrefl (0 : ℝ)) hx



/-- The two-dimensional Cauchy jet `(U,U')` used for the direct
strong-maximum-principle route. -/
abbrev StationaryJet : Type := Fin 2 → ℝ

noncomputable def stationaryJet (U : ℝ → ℝ) (x : ℝ) : StationaryJet :=
  ![U x, deriv U x]

noncomputable def stationaryJetDeriv (U : ℝ → ℝ) (x : ℝ) : StationaryJet :=
  ![deriv U x, deriv (deriv U) x]

private theorem stationaryJet_hasDerivWithinAt
    {U : ℝ → ℝ} (hU_diff : Differentiable ℝ U)
    (hUd_diff : Differentiable ℝ (deriv U)) (x : ℝ) :
    HasDerivWithinAt (stationaryJet U) (stationaryJetDeriv U x) (Ici x) x := by
  rw [hasDerivWithinAt_pi]
  intro i
  fin_cases i
  · simpa [stationaryJet, stationaryJetDeriv] using
      (hU_diff x).hasDerivAt.hasDerivWithinAt
  · simpa [stationaryJet, stationaryJetDeriv] using
      (hUd_diff x).hasDerivAt.hasDerivWithinAt

private theorem stationaryJet_continuous
    {U : ℝ → ℝ} (hU_diff : Differentiable ℝ U)
    (hUd_diff : Differentiable ℝ (deriv U)) :
    Continuous (stationaryJet U) := by
  refine continuous_pi ?_
  intro i
  fin_cases i
  · simpa [stationaryJet] using hU_diff.continuous
  · simpa [stationaryJet] using hUd_diff.continuous

/-- Grönwall zero-Cauchy uniqueness for a second-order scalar profile written
as the first-order jet `(U,U')`.

This is the direct linear-ODE uniqueness step used below.  The hypothesis
`hbound` is exactly the bounded-coefficient estimate
`‖(U',U'')‖ ≤ K ‖(U,U')‖` on the compact interval. -/
theorem stationaryJet_zero_of_gronwall_right
    {U : ℝ → ℝ} {a b K : ℝ}
    (_hab : a ≤ b)
    (hU_diff : Differentiable ℝ U)
    (hUd_diff : Differentiable ℝ (deriv U))
    (hbound : ∀ x ∈ Ico a b,
      ‖stationaryJetDeriv U x‖ ≤ K * ‖stationaryJet U x‖)
    (hUa : U a = 0) (hDa : deriv U a = 0) :
    ∀ x ∈ Icc a b, U x = 0 ∧ deriv U x = 0 := by
  have hjet0 : stationaryJet U a = 0 := by
    ext i
    fin_cases i <;> simp [stationaryJet, hUa, hDa]
  have hzero :
      ∀ x ∈ Icc a b, stationaryJet U x = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := stationaryJet U) (f' := stationaryJetDeriv U)
      (K := K) (a := a) (b := b)
      (stationaryJet_continuous hU_diff hUd_diff).continuousOn
      (fun x _hx => stationaryJet_hasDerivWithinAt hU_diff hUd_diff x)
      hjet0 hbound
  intro x hx
  have hxzero := hzero x hx
  constructor
  · have hcomp := congrFun hxzero 0
    simpa [stationaryJet] using hcomp
  · have hcomp := congrFun hxzero 1
    simpa [stationaryJet] using hcomp


/-- Profile-wise version of the linear Grönwall payload. -/
def StationaryLinearGronwallProfileData (U : ℝ → ℝ) : Prop :=
  ∀ x₀, U x₀ = 0 → deriv U x₀ = 0 →
    (∀ y, x₀ ≤ y →
      ∃ K : ℝ, ∀ x ∈ Ico x₀ y,
        ‖stationaryJetDeriv U x‖ ≤ K * ‖stationaryJet U x‖) ∧
    (∀ y, y ≤ x₀ →
      ∃ K : ℝ, ∀ x ∈ Ico (-x₀) (-y),
        ‖stationaryJetDeriv (fun t => U (-t)) x‖ ≤
          K * ‖stationaryJet (fun t => U (-t)) x‖)

/-- The strong maximum principle for one profile once its regularity and
linear Grönwall data are available. -/
theorem stationaryProfile_strictlyPositive_of_linearGronwall
    {U : ℝ → ℝ}
    (hU_nonneg : ∀ x, 0 ≤ U x)
    (hU_diff : Differentiable ℝ U)
    (hUd_diff : Differentiable ℝ (deriv U))
    (hlin : StationaryLinearGronwallProfileData U)
    (hnontriv : ProfileNontrivial U) :
    ∀ x, 0 < U x := by
  intro x₀
  by_contra hnot
  have hx₀_zero : U x₀ = 0 :=
    le_antisymm (not_lt.mp hnot) (hU_nonneg x₀)
  have hmin : IsLocalMin U x₀ := by
    dsimp [IsLocalMin, IsMinFilter]
    exact Eventually.of_forall fun x => by
      simpa [hx₀_zero] using hU_nonneg x
  have hx₀_deriv : deriv U x₀ = 0 :=
    hmin.hasDerivAt_eq_zero (hU_diff x₀).hasDerivAt
  rcases hlin x₀ hx₀_zero hx₀_deriv with ⟨hright, hleft⟩
  have hzero_all : ∀ y, U y = 0 := by
    intro y
    by_cases hxy : x₀ ≤ y
    · rcases hright y hxy with ⟨K, hK⟩
      exact (stationaryJet_zero_of_gronwall_right hxy
        hU_diff hUd_diff hK hx₀_zero hx₀_deriv y ⟨hxy, le_rfl⟩).1
    · have hyx : y ≤ x₀ := le_of_not_ge hxy
      rcases hleft y hyx with ⟨K, hK⟩
      let Urev : ℝ → ℝ := fun t => U (-t)
      have hneg_diff : Differentiable ℝ (fun t : ℝ => -t) :=
        differentiable_id.neg
      have hUrev_diff : Differentiable ℝ Urev := by
        intro t
        exact (hU_diff (-t)).comp t (hneg_diff t)
      have hUrev_deriv_eq :
          deriv Urev = fun t => -deriv U (-t) := by
        funext t
        simpa [Urev] using deriv_comp_neg (f := U) (x := t)
      have hUrev_deriv_diff : Differentiable ℝ (deriv Urev) := by
        rw [hUrev_deriv_eq]
        intro t
        exact ((hUd_diff (-t)).comp t (hneg_diff t)).neg
      have hrev0 : Urev (-x₀) = 0 := by
        simp [Urev, hx₀_zero]
      have hrevD : deriv Urev (-x₀) = 0 := by
        rw [hUrev_deriv_eq]
        simp [hx₀_deriv]
      have hle_rev : -x₀ ≤ -y := neg_le_neg hyx
      have hrez := stationaryJet_zero_of_gronwall_right hle_rev
        hUrev_diff hUrev_deriv_diff hK hrev0 hrevD (-y)
        ⟨hle_rev, le_rfl⟩
      simpa [Urev] using hrez.1
  have hUzero : U = fun _ : ℝ => (0 : ℝ) := funext hzero_all
  exact not_profileNontrivial_zero (by simpa [hUzero] using hnontriv)


private theorem rpow_le_mul_rpow_sub_one_of_mem_band
    {u M a : ℝ} (ha : 1 ≤ a)
    (hu0 : 0 ≤ u) (huM : u ≤ M) :
    u ^ a ≤ M ^ (a - 1) * u := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  by_cases hu : u = 0
  · subst u
    have hane : a ≠ 0 := ne_of_gt ha0
    simp [Real.zero_rpow hane]
  · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
    have hpow : u ^ a = u ^ (a - 1) * u := by
      calc
        u ^ a = u ^ ((a - 1) + 1) := by ring_nf
        _ = u ^ (a - 1) * u ^ (1 : ℝ) := by
          rw [Real.rpow_add hupos]
        _ = u ^ (a - 1) * u := by rw [Real.rpow_one]
    have hm1 : 0 ≤ a - 1 := by linarith
    have hle : u ^ (a - 1) ≤ M ^ (a - 1) :=
      Real.rpow_le_rpow hupos.le huM hm1
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hle hupos.le

private theorem stationary_flux_deriv_eq
    {p : CMParams} {κ M : ℝ} {U : ℝ → ℝ}
    (hU : InMonotoneWaveTrapSet κ M U)
    (hU_diff : Differentiable ℝ U) (x : ℝ) :
    deriv (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x =
      deriv U x * p.m * (U x) ^ (p.m - 1) *
          deriv (frozenElliptic p U) x +
        (U x) ^ p.m * (frozenElliptic p U x - (U x) ^ p.γ) := by
  have hU_pow_deriv : HasDerivAt (fun y => (U y) ^ p.m)
      (deriv U x * p.m * (U x) ^ (p.m - 1)) x :=
    (hU_diff x).hasDerivAt.rpow_const (Or.inr p.hm)
  have hV'' := frozenElliptic_deriv_deriv_eq p
    hU.trap.cunif_bdd hU.nonneg x
  have hV_deriv : HasDerivAt (deriv (frozenElliptic p U))
      (frozenElliptic p U x - (U x) ^ p.γ) x := by
    exact (frozenElliptic_deriv_differentiableAt p
      hU.trap.cunif_bdd hU.nonneg x).hasDerivAt.congr_deriv hV''
  have hprod := hU_pow_deriv.mul hV_deriv
  have hfun_eq :
      (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) =
        (fun y => (U y) ^ p.m) * deriv (frozenElliptic p U) := by
    ext y
    simp [Pi.mul_apply]
  rw [hfun_eq, hprod.deriv]




private theorem stationary_second_deriv_abs_le_of_trap
    {p : CMParams} {c κ M : ℝ} {U : ℝ → ℝ}
    (hM : 0 < M)
    (hU : InMonotoneWaveTrapSet κ M U)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0)
    (hU_diff : Differentiable ℝ U) :
    ∀ x,
      |deriv (deriv U) x| ≤
        (|c| + |p.χ| * |p.m| * M ^ (p.m - 1) * M ^ p.γ) *
            |deriv U x| +
          (|p.χ| * M ^ (p.m - 1) * (M ^ p.γ + M ^ p.γ) +
              (1 + M ^ p.α)) *
            |U x| := by
  intro x
  have hM0 : 0 ≤ M := hM.le
  have hUx0 : 0 ≤ U x := hU.nonneg x
  have hUxM : U x ≤ M := hU.le_M x
  have hm0 : 0 ≤ p.m := le_trans zero_le_one p.hm
  have hm1 : 0 ≤ p.m - 1 := by linarith [p.hm]
  have hα0 : 0 ≤ p.α := le_trans zero_le_one p.hα
  have hγ0 : 0 ≤ p.γ := le_trans zero_le_one p.hγ
  have hMm1_nonneg : 0 ≤ M ^ (p.m - 1) := Real.rpow_nonneg hM0 _
  have hMγ_nonneg : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM0 _
  have hMα_nonneg : 0 ≤ M ^ p.α := Real.rpow_nonneg hM0 _
  have hUm1_abs : |(U x) ^ (p.m - 1)| ≤ M ^ (p.m - 1) := by
    rw [abs_of_nonneg (Real.rpow_nonneg hUx0 _)]
    exact Real.rpow_le_rpow hUx0 hUxM hm1
  have hUm_abs : |(U x) ^ p.m| ≤ M ^ (p.m - 1) * |U x| := by
    rw [abs_of_nonneg (Real.rpow_nonneg hUx0 _), abs_of_nonneg hUx0]
    exact rpow_le_mul_rpow_sub_one_of_mem_band p.hm hUx0 hUxM
  have hUα_abs : |(U x) ^ p.α| ≤ M ^ p.α := by
    rw [abs_of_nonneg (Real.rpow_nonneg hUx0 _)]
    exact Real.rpow_le_rpow hUx0 hUxM hα0
  have hUγ_abs : |(U x) ^ p.γ| ≤ M ^ p.γ := by
    rw [abs_of_nonneg (Real.rpow_nonneg hUx0 _)]
    exact Real.rpow_le_rpow hUx0 hUxM hγ0
  have hV'_abs : |deriv (frozenElliptic p U) x| ≤ M ^ p.γ := by
    calc
      |deriv (frozenElliptic p U) x| ≤ frozenElliptic p U x :=
        frozenElliptic_deriv_abs_le p hU.trap.cunif_bdd hU.nonneg x
      _ ≤ M ^ p.γ :=
        frozenElliptic_le_rpow_of_inWaveTrapSet p hM hU.trap x
  have hV_abs : |frozenElliptic p U x| ≤ M ^ p.γ := by
    rw [abs_of_nonneg (frozenElliptic_nonneg p hU.nonneg x)]
    exact frozenElliptic_le_rpow_of_inWaveTrapSet p hM hU.trap x
  have hflux_eq := stationary_flux_deriv_eq (p := p) hU hU_diff x
  have hflux_bound :
      |deriv (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x| ≤
        |p.m| * M ^ (p.m - 1) * M ^ p.γ * |deriv U x| +
          M ^ (p.m - 1) * (M ^ p.γ + M ^ p.γ) * |U x| := by
    rw [hflux_eq]
    have hterm1 :
        |deriv U x * p.m * (U x) ^ (p.m - 1) *
            deriv (frozenElliptic p U) x| ≤
          |p.m| * M ^ (p.m - 1) * M ^ p.γ * |deriv U x| := by
      rw [abs_mul, abs_mul, abs_mul]
      have hA :
          |deriv U x| * |p.m| * |(U x) ^ (p.m - 1)|
            ≤ |deriv U x| * |p.m| * M ^ (p.m - 1) := by
        exact mul_le_mul_of_nonneg_left hUm1_abs
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have hB :
          |deriv U x| * |p.m| * |(U x) ^ (p.m - 1)| *
              |deriv (frozenElliptic p U) x|
            ≤ |deriv U x| * |p.m| * M ^ (p.m - 1) * M ^ p.γ := by
        exact mul_le_mul hA hV'_abs (abs_nonneg _)
          (mul_nonneg
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hMm1_nonneg)
      calc
        |deriv U x| * |p.m| * |(U x) ^ (p.m - 1)| *
            |deriv (frozenElliptic p U) x|
            ≤ |deriv U x| * |p.m| * M ^ (p.m - 1) * M ^ p.γ := hB
        _ = |p.m| * M ^ (p.m - 1) * M ^ p.γ * |deriv U x| := by ring
    have hterm2 :
        |(U x) ^ p.m *
            (frozenElliptic p U x - (U x) ^ p.γ)| ≤
          M ^ (p.m - 1) * (M ^ p.γ + M ^ p.γ) * |U x| := by
      rw [abs_mul]
      have hdiff :
          |frozenElliptic p U x - (U x) ^ p.γ| ≤
            M ^ p.γ + M ^ p.γ := by
        calc
          |frozenElliptic p U x - (U x) ^ p.γ|
              ≤ |frozenElliptic p U x| + |(U x) ^ p.γ| := abs_sub _ _
          _ ≤ M ^ p.γ + M ^ p.γ := add_le_add hV_abs hUγ_abs
      calc
        |(U x) ^ p.m| * |frozenElliptic p U x - (U x) ^ p.γ|
            ≤ (M ^ (p.m - 1) * |U x|) * (M ^ p.γ + M ^ p.γ) :=
          mul_le_mul hUm_abs hdiff (abs_nonneg _)
            (mul_nonneg hMm1_nonneg (abs_nonneg _))
        _ = M ^ (p.m - 1) * (M ^ p.γ + M ^ p.γ) * |U x| := by ring
    calc
      |deriv U x * p.m * (U x) ^ (p.m - 1) *
            deriv (frozenElliptic p U) x +
          (U x) ^ p.m *
            (frozenElliptic p U x - (U x) ^ p.γ)|
          ≤ |deriv U x * p.m * (U x) ^ (p.m - 1) *
                deriv (frozenElliptic p U) x| +
              |(U x) ^ p.m *
                (frozenElliptic p U x - (U x) ^ p.γ)| := abs_add_le _ _
      _ ≤ |p.m| * M ^ (p.m - 1) * M ^ p.γ * |deriv U x| +
            M ^ (p.m - 1) * (M ^ p.γ + M ^ p.γ) * |U x| :=
          add_le_add hterm1 hterm2
  have hreact_bound :
      |U x * (1 - (U x) ^ p.α)| ≤ (1 + M ^ p.α) * |U x| := by
    rw [abs_mul]
    have hfac : |1 - (U x) ^ p.α| ≤ 1 + M ^ p.α := by
      rw [abs_le]
      have hpow_nonneg : 0 ≤ (U x) ^ p.α := Real.rpow_nonneg hUx0 _
      have hpow_le : (U x) ^ p.α ≤ M ^ p.α := by
        simpa [abs_of_nonneg (Real.rpow_nonneg hUx0 _)] using hUα_abs
      constructor
      · linarith [hpow_le]
      · linarith [hpow_nonneg, hMα_nonneg]
    calc
      |U x| * |1 - (U x) ^ p.α| ≤ |U x| * (1 + M ^ p.α) :=
        mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
      _ = (1 + M ^ p.α) * |U x| := by ring
  have hstatx := hstat x
  unfold frozenWaveOperator at hstatx
  have hiter : iteratedDeriv 2 U x = deriv (deriv U) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hdd_eq :
      deriv (deriv U) x =
        -c * deriv U x +
          p.χ * deriv (fun y => (U y) ^ p.m *
            deriv (frozenElliptic p U) y) x -
          U x * (1 - (U x) ^ p.α) := by
    rw [hiter] at hstatx
    linarith
  rw [hdd_eq]
  calc
    |-c * deriv U x +
          p.χ * deriv (fun y => (U y) ^ p.m *
            deriv (frozenElliptic p U) y) x -
          U x * (1 - (U x) ^ p.α)|
        ≤ |-c * deriv U x| +
            |p.χ * deriv (fun y => (U y) ^ p.m *
              deriv (frozenElliptic p U) y) x| +
            |U x * (1 - (U x) ^ p.α)| := by
          calc
            |-c * deriv U x +
                p.χ * deriv (fun y => (U y) ^ p.m *
                  deriv (frozenElliptic p U) y) x -
                U x * (1 - (U x) ^ p.α)|
                ≤ |-c * deriv U x +
                    p.χ * deriv (fun y => (U y) ^ p.m *
                      deriv (frozenElliptic p U) y) x| +
                    |U x * (1 - (U x) ^ p.α)| := abs_sub _ _
            _ ≤ |-c * deriv U x| +
                  |p.χ * deriv (fun y => (U y) ^ p.m *
                    deriv (frozenElliptic p U) y) x| +
                  |U x * (1 - (U x) ^ p.α)| := by
                    linarith [abs_add_le (-c * deriv U x)
                      (p.χ * deriv (fun y => (U y) ^ p.m *
                        deriv (frozenElliptic p U) y) x)]
    _ = |c| * |deriv U x| +
          |p.χ| * |deriv (fun y => (U y) ^ p.m *
            deriv (frozenElliptic p U) y) x| +
          |U x * (1 - (U x) ^ p.α)| := by
            rw [abs_mul, abs_neg, abs_mul]
    _ ≤ |c| * |deriv U x| +
            |p.χ| *
              (|p.m| * M ^ (p.m - 1) * M ^ p.γ * |deriv U x| +
                M ^ (p.m - 1) * (M ^ p.γ + M ^ p.γ) * |U x|) +
            (1 + M ^ p.α) * |U x| := by
              have hchem_scaled :
                  |p.χ| *
                      |deriv (fun y => (U y) ^ p.m *
                        deriv (frozenElliptic p U) y) x| ≤
                    |p.χ| *
                      (|p.m| * M ^ (p.m - 1) * M ^ p.γ * |deriv U x| +
                        M ^ (p.m - 1) * (M ^ p.γ + M ^ p.γ) * |U x|) :=
                mul_le_mul_of_nonneg_left hflux_bound (abs_nonneg p.χ)
              have hchem_with_c :
                  |c| * |deriv U x| +
                      |p.χ| *
                        |deriv (fun y => (U y) ^ p.m *
                          deriv (frozenElliptic p U) y) x| ≤
                    |c| * |deriv U x| +
                      |p.χ| *
                        (|p.m| * M ^ (p.m - 1) * M ^ p.γ * |deriv U x| +
                          M ^ (p.m - 1) * (M ^ p.γ + M ^ p.γ) * |U x|) := by
                simpa [add_comm, add_left_comm, add_assoc] using
                  add_le_add_right hchem_scaled (|c| * |deriv U x|)
              exact add_le_add hchem_with_c hreact_bound
    _ =
        (|c| + |p.χ| * |p.m| * M ^ (p.m - 1) * M ^ p.γ) *
            |deriv U x| +
          (|p.χ| * M ^ (p.m - 1) * (M ^ p.γ + M ^ p.γ) +
              (1 + M ^ p.α)) *
            |U x| := by ring

private theorem stationaryJet_bound_of_second_deriv_abs_le
    {U : ℝ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsecond : ∀ x,
      |deriv (deriv U) x| ≤ A * |deriv U x| + B * |U x|) :
    ∃ K : ℝ, ∀ x,
      ‖stationaryJetDeriv U x‖ ≤ K * ‖stationaryJet U x‖ := by
  let K : ℝ := max 1 (A + B)
  have hK_nonneg : 0 ≤ K := by
    exact le_trans zero_le_one (le_max_left _ _)
  have hK_one : 1 ≤ K := le_max_left _ _
  have hK_AB : A + B ≤ K := le_max_right _ _
  refine ⟨K, ?_⟩
  intro x
  have htarget_nonneg : 0 ≤ K * ‖stationaryJet U x‖ :=
    mul_nonneg hK_nonneg (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg htarget_nonneg]
  intro i
  fin_cases i
  · have hD_comp :
        |deriv U x| ≤ ‖stationaryJet U x‖ := by
      simpa [stationaryJet, Real.norm_eq_abs] using
        (norm_le_pi_norm (stationaryJet U x) (1 : Fin 2))
    have hscale :
        ‖stationaryJet U x‖ ≤ K * ‖stationaryJet U x‖ := by
      calc
        ‖stationaryJet U x‖ = 1 * ‖stationaryJet U x‖ := by ring
        _ ≤ K * ‖stationaryJet U x‖ :=
          mul_le_mul_of_nonneg_right hK_one (norm_nonneg _)
    simpa [stationaryJetDeriv, Real.norm_eq_abs] using
      le_trans hD_comp hscale
  · have hD_comp :
        |deriv U x| ≤ ‖stationaryJet U x‖ := by
      simpa [stationaryJet, Real.norm_eq_abs] using
        (norm_le_pi_norm (stationaryJet U x) (1 : Fin 2))
    have hU_comp :
        |U x| ≤ ‖stationaryJet U x‖ := by
      simpa [stationaryJet, Real.norm_eq_abs] using
        (norm_le_pi_norm (stationaryJet U x) (0 : Fin 2))
    have hlin :
        A * |deriv U x| + B * |U x| ≤
          (A + B) * ‖stationaryJet U x‖ := by
      nlinarith [mul_le_mul_of_nonneg_left hD_comp hA,
        mul_le_mul_of_nonneg_left hU_comp hB]
    have hscale :
        (A + B) * ‖stationaryJet U x‖ ≤
          K * ‖stationaryJet U x‖ :=
      mul_le_mul_of_nonneg_right hK_AB (norm_nonneg _)
    have hdd :
        |deriv (deriv U) x| ≤ K * ‖stationaryJet U x‖ :=
      le_trans (hsecond x) (le_trans hlin hscale)
    simpa [stationaryJetDeriv, Real.norm_eq_abs] using hdd

private theorem reflected_second_deriv_abs_le
    {U : ℝ → ℝ} {A B : ℝ}
    (hUd_diff : Differentiable ℝ (deriv U))
    (hsecond : ∀ x,
      |deriv (deriv U) x| ≤ A * |deriv U x| + B * |U x|) :
    ∀ x,
      |deriv (deriv (fun t => U (-t))) x| ≤
        A * |deriv (fun t => U (-t)) x| + B * |(fun t => U (-t)) x| := by
  let Urev : ℝ → ℝ := fun t => U (-t)
  have hneg_diff : Differentiable ℝ (fun t : ℝ => -t) := differentiable_id.neg
  have hUrev_deriv_eq :
      deriv Urev = fun t => -deriv U (-t) := by
    funext t
    simpa [Urev] using deriv_comp_neg (f := U) (x := t)
  have hUrev_deriv2_eq :
      deriv (deriv Urev) = fun t => deriv (deriv U) (-t) := by
    funext t
    have hbase :
        deriv (fun s => deriv U (-s)) t = -deriv (deriv U) (-t) := by
      simpa using deriv_comp_neg (f := deriv U) (x := t)
    rw [hUrev_deriv_eq]
    have hbase_at : HasDerivAt (fun s => deriv U (-s))
        (-deriv (deriv U) (-t)) t := by
      have hsimpa := ((hUd_diff (-t)).hasDerivAt.comp t
        ((hasDerivAt_id t).neg))
      simp only [mul_neg, mul_one] at hsimpa ⊢; exact hsimpa
    have hneg_at : HasDerivAt (fun s => -deriv U (-s))
        (deriv (deriv U) (-t)) t := by
      convert hbase_at.neg using 1 <;> (try rfl)
      ring
    exact hneg_at.deriv
  intro x
  rw [hUrev_deriv2_eq, hUrev_deriv_eq]
  simpa [Urev, abs_neg] using hsecond (-x)

/-- A global linear bound for the second derivative supplies the profile-wise
Grönwall zero-Cauchy data.  This is the reusable scalar ODE core behind both
strict positivity of `U` and, below, strict positivity of `1 - U`. -/
theorem stationaryLinearGronwallProfileData_of_second_deriv_abs_le
    {U : ℝ → ℝ} {A B : ℝ}
    (hUd_diff : Differentiable ℝ (deriv U))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsecond : ∀ x,
      |deriv (deriv U) x| ≤ A * |deriv U x| + B * |U x|) :
    StationaryLinearGronwallProfileData U := by
  obtain ⟨K, hK⟩ :=
    stationaryJet_bound_of_second_deriv_abs_le
      (U := U) hA hB hsecond
  have hsecond_rev :
      ∀ x,
        |deriv (deriv (fun t => U (-t))) x| ≤
          A * |deriv (fun t => U (-t)) x| +
            B * |(fun t => U (-t)) x| :=
    reflected_second_deriv_abs_le hUd_diff hsecond
  obtain ⟨Krev, hKrev⟩ :=
    stationaryJet_bound_of_second_deriv_abs_le
      (U := fun t => U (-t)) hA hB hsecond_rev
  intro x₀ _hx₀ _hDx₀
  constructor
  · intro y _hy
    exact ⟨K, fun x _hx => hK x⟩
  · intro y _hy
    exact ⟨Krev, fun x _hx => hKrev x⟩



/-- A profile represented by a Green convolution of a continuous source is C²
for the purposes of the stationary Grönwall route. -/
theorem stationaryC2Regularity_of_greenRepresentation
    {c lam : ℝ} {U R : ℝ → ℝ}
    (hR_cont : Continuous R)
    (hRhi : ∀ x,
      IntegrableOn (gWeight (greenRootPlus c lam) R) (Ioi x))
    (hRlo : ∀ x,
      IntegrableOn (gWeight (greenRootMinus c lam) R) (Iic x))
    (hgreen : U = fun x => greenConv c lam R x) :
    Differentiable ℝ U ∧ Differentiable ℝ (deriv U) := by
  have hG_diff : Differentiable ℝ (greenConv c lam R) :=
    fun x =>
      (greenConv_hasDerivAt
        (c := c) (lam := lam) (H := R) hR_cont hRhi hRlo x).differentiableAt
  have hG_deriv_eq :
      deriv (greenConv c lam R) = fun x => greenConvDeriv c lam R x :=
    funext fun x =>
      (greenConv_hasDerivAt
        (c := c) (lam := lam) (H := R) hR_cont hRhi hRlo x).deriv
  have hGd_diff : Differentiable ℝ (deriv (greenConv c lam R)) := by
    rw [hG_deriv_eq]
    intro x
    exact (greenConvDeriv_hasDerivAt
      (c := c) (lam := lam) (H := R) hR_cont hRhi hRlo x).differentiableAt
  constructor
  · simpa [hgreen] using hG_diff
  · simpa [hgreen] using hGd_diff



/-- Build the real-exponent linear Grönwall payload for one stationary trapped
profile. -/
theorem stationaryLinearGronwallProfileData_of_trap
    {p : CMParams} {c κ M : ℝ} {U : ℝ → ℝ}
    (hM : 0 < M)
    (hU : InMonotoneWaveTrapSet κ M U)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0)
    (hU_diff : Differentiable ℝ U)
    (hUd_diff : Differentiable ℝ (deriv U)) :
    StationaryLinearGronwallProfileData U := by
  intro x₀ _hx₀ _hDx₀
  let A : ℝ := |c| + |p.χ| * |p.m| * M ^ (p.m - 1) * M ^ p.γ
  let B : ℝ := |p.χ| * M ^ (p.m - 1) * (M ^ p.γ + M ^ p.γ) +
    (1 + M ^ p.α)
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    positivity
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    positivity
  have hsecond : ∀ x,
      |deriv (deriv U) x| ≤ A * |deriv U x| + B * |U x| := by
    intro x
    simpa [A, B] using
      stationary_second_deriv_abs_le_of_trap
        (p := p) (c := c) (κ := κ) (M := M) (U := U)
        hM hU hstat hU_diff x
  obtain ⟨K, hK⟩ :=
    stationaryJet_bound_of_second_deriv_abs_le
      (U := U) hA_nonneg hB_nonneg hsecond
  have hsecond_rev :
      ∀ x,
        |deriv (deriv (fun t => U (-t))) x| ≤
          A * |deriv (fun t => U (-t)) x| +
            B * |(fun t => U (-t)) x| :=
    reflected_second_deriv_abs_le hUd_diff hsecond
  obtain ⟨Krev, hKrev⟩ :=
    stationaryJet_bound_of_second_deriv_abs_le
      (U := fun t => U (-t)) hA_nonneg hB_nonneg hsecond_rev
  constructor
  · intro y _hy
    exact ⟨K, fun x _hx => hK x⟩
  · intro y _hy
    exact ⟨Krev, fun x _hx => hKrev x⟩

/-- Strict positivity for one nontrivial stationary profile, with its `C²`
regularity supplied by the construction. -/
theorem stationaryProfile_strictlyPositive_of_trap_regularity
    {p : CMParams} {c κ M : ℝ} {U : ℝ → ℝ}
    (hM : 0 < M)
    (hU : InMonotoneWaveTrapSet κ M U)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0)
    (hU_diff : Differentiable ℝ U)
    (hUd_diff : Differentiable ℝ (deriv U))
    (hnontriv : ProfileNontrivial U) :
    ∀ x, 0 < U x :=
  stationaryProfile_strictlyPositive_of_linearGronwall
    hU.nonneg hU_diff hUd_diff
      (stationaryLinearGronwallProfileData_of_trap
        hM hU hstat hU_diff hUd_diff)
    hnontriv







/-- A monotone-wave-trap profile has a finite left limit.

This is the monotone-convergence part of the route to the left endpoint:
antitonicity gives the `atBot` limit as the supremum of the range, while the
trap bounds place the limit in `[0, M]`. -/
theorem monotoneTrap_left_limit_exists {κ M : ℝ} {U : ℝ → ℝ}
    (hU : InMonotoneWaveTrapSet κ M U) :
    ∃ L : ℝ, Tendsto U atBot (𝓝 L) ∧ 0 ≤ L ∧ L ≤ M := by
  let L : ℝ := sSup (Set.range U)
  have hbdd : BddAbove (Set.range U) := by
    refine ⟨M, ?_⟩
    rintro y ⟨x, rfl⟩
    exact hU.le_M x
  have hlim : Tendsto U atBot (𝓝 L) := by
    have hsimpa := tendsto_atBot_ciSup hU.antitone hbdd
    simp only [L] at hsimpa ⊢; exact hsimpa
  have hL0 : 0 ≤ L := by
    have hU0_le : U 0 ≤ L := by
      simpa [L] using le_csSup hbdd (Set.mem_range_self (0 : ℝ))
    exact le_trans (hU.nonneg 0) hU0_le
  have hLM : L ≤ M := by
    have hne : (Set.range U).Nonempty := Set.range_nonempty U
    simpa [L] using csSup_le hne (by
      rintro y ⟨x, rfl⟩
      exact hU.le_M x)
  exact ⟨L, hlim, hL0, hLM⟩

/-- A genuine left lower pin makes a finite left limit strictly positive. -/
theorem StrictlyPositiveAtLeft.limit_pos {U : ℝ → ℝ} {L : ℝ}
    (hleft : StrictlyPositiveAtLeft U) (hlim : Tendsto U atBot (𝓝 L)) :
    0 < L := by
  rcases hleft with ⟨δ, hδ, hδle⟩
  exact lt_of_lt_of_le hδ (ge_of_tendsto hlim hδle)

/-- Positive roots of the logistic reaction `s ↦ s * (1 - s ^ a)` equal `1`. -/
theorem reactionFun_root_eq_one_of_pos {a L : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hroot : reactionFun a L = 0) :
    L = 1 := by
  have hfactor : 1 - L ^ a = 0 := by
    unfold reactionFun at hroot
    rcases mul_eq_zero.mp hroot with hLzero | hfac
    · exact False.elim ((ne_of_gt hL) hLzero)
    · exact hfac
  have hpow : L ^ a = 1 := by linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow_lt : L ^ a < 1 := by
      rw [← Real.one_rpow a]
      exact Real.rpow_lt_rpow hL.le hlt ha
    linarith
  · have hpow_gt : 1 < L ^ a := by
      rw [← Real.one_rpow a]
      exact Real.rpow_lt_rpow zero_le_one hgt ha
    linarith

/-- Route-b pin step: a left limit that is a positive reaction root is `1`. -/
theorem tendsto_atBot_one_of_reaction_root_pin
    {a L : ℝ} {U : ℝ → ℝ}
    (ha : 0 < a) (hlim : Tendsto U atBot (𝓝 L))
    (hL : 0 < L) (hroot : reactionFun a L = 0) :
    Tendsto U atBot (𝓝 1) := by
  have hLone : L = 1 := reactionFun_root_eq_one_of_pos ha hL hroot
  simpa [hLone] using hlim


/-- A lower pin that is positive at one point gives a strictly positive left
tail.  Monotonicity transports the positive value at `x₀` to every `x ≤ x₀`. -/
theorem InMonotoneWaveTrapSet.strictlyPositiveAtLeft_of_lower_pin_at
    {κ M : ℝ} {φ U : ℝ → ℝ} (hU : InMonotoneWaveTrapSet κ M U)
    (hlower : ∀ x, φ x ≤ U x) {x₀ : ℝ} (hφpos : 0 < φ x₀) :
    StrictlyPositiveAtLeft U := by
  refine ⟨φ x₀, hφpos, ?_⟩
  refine eventually_atBot.2 ⟨x₀, ?_⟩
  intro x hx
  exact le_trans (hlower x₀) (hU.antitone hx)


/-- Single-profile route (b) with an explicit lower pin `φ ≤ U`, assuming the
pin is positive at one point. -/
theorem InMonotoneWaveTrapSet.tendsto_atBot_one_of_limit_root_and_lower_pin_at
    {κ M : ℝ} {φ U : ℝ → ℝ} (p : CMParams)
    (hU : InMonotoneWaveTrapSet κ M U)
    (hlower : ∀ x, φ x ≤ U x) {x₀ : ℝ} (hφpos : 0 < φ x₀)
    (hroot : ∀ L : ℝ, Tendsto U atBot (𝓝 L) → reactionFun p.α L = 0) :
    Tendsto U atBot (𝓝 1) := by
  rcases monotoneTrap_left_limit_exists hU with ⟨L, hlim, _hL0, _hLM⟩
  have hα : 0 < p.α := lt_of_lt_of_le zero_lt_one p.hα
  have hleft : StrictlyPositiveAtLeft U :=
    hU.strictlyPositiveAtLeft_of_lower_pin_at hlower hφpos
  have hL : 0 < L := hleft.limit_pos hlim
  exact tendsto_atBot_one_of_reaction_root_pin hα hlim hL (hroot L hlim)


/-- Flatness of a stationary frozen profile at the left endpoint: the two
linear derivative terms and the chemotactic flux derivative vanish at `-∞`. -/
def FrozenStationaryFlatAtLeft (p : CMParams) (U : ℝ → ℝ) : Prop :=
  Tendsto (fun x => iteratedDeriv 2 U x) atBot (𝓝 0) ∧
    Tendsto (fun x => deriv U x) atBot (𝓝 0) ∧
      Tendsto
        (fun x => deriv
          (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x)
        atBot (𝓝 0)

/-- Stationary-limit root step under the explicit flatness hypotheses at
`-∞`.  This isolates the analytic input still needed to derive `hroot` from
the stationary equation. -/
theorem reactionFun_root_of_stationary_flat_limit
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ} {L : ℝ}
    (hlim : Tendsto U atBot (𝓝 L))
    (hD2 : Tendsto (fun x => iteratedDeriv 2 U x) atBot (𝓝 0))
    (hD1 : Tendsto (fun x => deriv U x) atBot (𝓝 0))
    (hFlux : Tendsto
      (fun x => deriv
        (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x)
      atBot (𝓝 0))
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0) :
    reactionFun p.α L = 0 := by
  have hα_nonneg : 0 ≤ p.α := le_trans zero_le_one p.hα
  have hpow :
      Tendsto (fun x => (U x) ^ p.α) atBot (𝓝 (L ^ p.α)) :=
    hlim.rpow_const (Or.inr hα_nonneg)
  have hreact :
      Tendsto (fun x => reactionFun p.α (U x)) atBot
        (𝓝 (reactionFun p.α L)) := by
    unfold reactionFun
    exact hlim.mul (tendsto_const_nhds.sub hpow)
  have hsum :
      Tendsto
        (fun x =>
          iteratedDeriv 2 U x + c * deriv U x -
            p.χ *
              deriv
                (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x +
            reactionFun p.α (U x))
        atBot (𝓝 (reactionFun p.α L)) := by
    have hsimpa := (((hD2.add (hD1.const_mul c)).add (hFlux.const_mul (-p.χ))).add hreact)
    simp only [neg_mul, mul_zero, add_zero, zero_add] at hsimpa ⊢; exact hsimpa
  have hop :
      Tendsto (fun x => frozenWaveOperator p c U U x) atBot
        (𝓝 (reactionFun p.α L)) := by
    simpa [frozenWaveOperator, reactionFun, sub_eq_add_neg, mul_assoc] using hsum
  have hzero : Tendsto (fun x => frozenWaveOperator p c U U x) atBot (𝓝 0) := by
    simp [hstat]
  exact tendsto_nhds_unique hop hzero

/-- Equilibrium step at the left endpoint: passing the stationary frozen
equation to an `atBot` profile limit leaves exactly the logistic reaction root. -/
theorem reactionFun_root_of_stationary_equation_atBot_limit
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ} {L : ℝ}
    (hlim : Tendsto U atBot (𝓝 L))
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0)
    (hflat : FrozenStationaryFlatAtLeft p U) :
    reactionFun p.α L = 0 := by
  exact reactionFun_root_of_stationary_flat_limit hlim
    hflat.1 hflat.2.1 hflat.2.2 hstat


/-- Single-profile route (b) with an explicit lower pin and the stationary-flat
reaction-root step. -/
theorem InMonotoneWaveTrapSet.tendsto_atBot_one_of_stationary_flat_and_lower_pin_at
    {κ M : ℝ} {p : CMParams} {c : ℝ} {φ U : ℝ → ℝ}
    (hU : InMonotoneWaveTrapSet κ M U)
    (hlower : ∀ x, φ x ≤ U x) {x₀ : ℝ} (hφpos : 0 < φ x₀)
    (hflat : FrozenStationaryFlatAtLeft p U)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0) :
    Tendsto U atBot (𝓝 1) := by
  refine InMonotoneWaveTrapSet.tendsto_atBot_one_of_limit_root_and_lower_pin_at
    p hU hlower hφpos ?_
  intro L hlim
  exact reactionFun_root_of_stationary_equation_atBot_limit hlim hstat hflat

/-- The raw lower barrier supplies the explicit positive lower pin at
`lowerBarrierXPlus`, and monotonicity transports it to the whole left tail. -/
theorem InMonotoneWaveTrapSet.tendsto_atBot_one_of_stationary_flat_and_lowerBarrierRaw_pin
    {κ κtilde D M : ℝ} {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D)
    (hU : InMonotoneWaveTrapSet κ M U)
    (hlower : ∀ x, lowerBarrierRaw κ κtilde D x ≤ U x)
    (hflat : FrozenStationaryFlatAtLeft p U)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0) :
    Tendsto U atBot (𝓝 1) := by
  exact InMonotoneWaveTrapSet.tendsto_atBot_one_of_stationary_flat_and_lower_pin_at
    (p := p) (c := c) (hU := hU)
    (φ := lowerBarrierRaw κ κtilde D) hlower
    (x₀ := lowerBarrierXPlus κ κtilde D)
    (lowerBarrierRaw_pos_at_xplus hκ hgap hD) hflat hstat



















/-
  STALL REPORT — strict positivity `0 < U x` is NOT a trap-membership fact.

  Target (3),

      inMonotoneWaveTrapSet_pos
        (p : CMParams) (κ M : ℝ) (U : ℝ → ℝ)
        (hU : InMonotoneWaveTrapSet κ M U) (x : ℝ) : 0 < U x,

  does not follow from `InMonotoneWaveTrapSet κ M U` alone.

  Unfolding the definitions (Statements.lean):

    InMonotoneWaveTrapSet κ M u := InWaveTrapSet κ M u ∧ NonincreasingProfile u   (L4377)
    InWaveTrapSet κ M u :=
      IsCUnifBdd u ∧ ∀ x, 0 ≤ u x ∧ u x ≤ upperBarrier κ M x                       (L4371)

  The only lower bound the trap carries is the NON-strict `0 ≤ u x`.  There is
  no lower-barrier component in the membership predicate.  Concretely the zero
  function is a trap member: `InWaveTrapSet.zero` (Statements.lean L4745) proves
  `InWaveTrapSet κ M (fun _ => 0)` for `0 ≤ M`, and it is trivially antitone, so
  `InMonotoneWaveTrapSet κ M (fun _ => 0)` holds while `0 < (fun _ => 0) x` is
  false.  Hence the goal is unprovable from `hU` and is in fact a counterexample.

  The lower barrier `lowerBarrierPlateau κ κtilde D` (Statements.lean L4220),
  which IS strictly positive (`lowerBarrierPlateau_pos`, L4246, needs
  `0 < κ`, `0 < κtilde - κ`, `0 < D`), is used only to EXHIBIT specific trap
  members (`exists_D_gt_lowerBarrierPlateau_mem_InMonotoneWaveTrapSet`, L4968);
  it is not part of trap membership.

  Strict positivity of the constructed wave profile must therefore come from the
  Schauder fixed-point construction / Shen package (where the iterate is pinned
  above the positive lower barrier), supplied to `mk_auto_limits` as the
  hypothesis `hU_pos : ∀ x, 0 < U x` (see the callsite
  `Theorem_1_1.of_raw_frozen_stationary_branches`, Statements.lean L16429,
  which consumes `hU_pos` from the existence proof `hneg`/`hpos`).

  Required extra hypothesis (true one): a strict lower bound on `U`, e.g.
  `∀ x, lowerBarrierPlateau κ κtilde D x ≤ U x` together with the plateau
  positivity, or directly `∀ x, 0 < U x` from the construction.  None of these
  is available from `InMonotoneWaveTrapSet κ M U`.

  STALL REPORT — `hGreen` is likewise not a trap-membership fact.

  Target shape:

      ∀ U, InMonotoneWaveTrapSet κ M U →
        rotheLimit (rotheSeq U) = U → GreenIdentity p c lam U

  The trap supplies only continuity, boundedness, nonnegativity, upper-barrier
  control, and antitonicity.  `GreenIdentity` is the variation-of-parameters
  identity for `auxMap`, and the committed closing theorem is
  `greenIdentity_holds`, which additionally needs source continuity, the two
  weighted Green-tail integrability hypotheses, and the convolution
  representation of `auxMap`.  None of those data are fields of
  `InMonotoneWaveTrapSet`, and the fixed-point equality of the Rothe limit is not
  itself a convolution representation.  Thus `hGreen` remains the genuine
  Green-representation frontier.
-/

section AxiomAudit
end AxiomAudit

end Chemotaxis.Paper1
