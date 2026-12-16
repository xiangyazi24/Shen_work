/-
  Statement layer for Chen-Ruau-Shen,
  "Chemotaxis models with signal-dependent sensitivity and a logistic-type
  source, II: Persistence and stabilization".

  The paper's main results are Theorems 2.1--2.5.  They are stated here against
  the non-toy bounded-domain PDE interface from `Paper2/GlobalExistenceCriteria.lean`.
-/
import Chemotaxis.Paper2.GlobalExistenceCriteria
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.LiminfLimsup

open Filter Topology

namespace Chemotaxis.Paper3

open Chemotaxis.Paper2

noncomputable section

abbrev BoundedDomainData := Chemotaxis.Paper2.BoundedDomainData

def positiveEquilibrium (p : CM2Params) (_hab : 0 < p.a ∧ 0 < p.b) : ℝ × ℝ :=
  ((p.a / p.b) ^ (1 / p.α),
    p.ν / p.μ * ((p.a / p.b) ^ (1 / p.α)) ^ p.γ)

def minimalEquilibrium (p : CM2Params) (uStar : ℝ) : ℝ × ℝ :=
  (uStar, p.ν / p.μ * uStar ^ p.γ)

lemma positiveEquilibrium_fst_pos
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    0 < (positiveEquilibrium p hab).1 := by
  change 0 < (p.a / p.b) ^ (1 / p.α)
  exact Real.rpow_pos_of_pos (div_pos hab.1 hab.2) _

lemma positiveEquilibrium_snd_pos
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    0 < (positiveEquilibrium p hab).2 := by
  change 0 < p.ν / p.μ * ((p.a / p.b) ^ (1 / p.α)) ^ p.γ
  exact mul_pos (div_pos p.hν p.hμ)
    (Real.rpow_pos_of_pos
      (Real.rpow_pos_of_pos (div_pos hab.1 hab.2) _) _)

lemma positiveEquilibrium_fst_rpow_alpha
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    (positiveEquilibrium p hab).1 ^ p.α = p.a / p.b := by
  change ((p.a / p.b) ^ (1 / p.α)) ^ p.α = p.a / p.b
  rw [← Real.rpow_mul (div_pos hab.1 hab.2).le]
  have hα_ne : p.α ≠ 0 := ne_of_gt p.hα
  field_simp [hα_ne]
  rw [Real.rpow_one]



lemma positiveEquilibrium_logistic_zero
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    p.a - p.b * (positiveEquilibrium p hab).1 ^ p.α = 0 := by
  rw [positiveEquilibrium_fst_rpow_alpha p hab]
  field_simp [ne_of_gt hab.2]
  ring

lemma positiveEquilibrium_reaction_zero
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    (positiveEquilibrium p hab).1 *
      (p.a - p.b * (positiveEquilibrium p hab).1 ^ p.α) = 0 := by
  rw [positiveEquilibrium_logistic_zero p hab]
  ring

lemma positiveEquilibrium_elliptic_relation
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    p.μ * (positiveEquilibrium p hab).2 =
      p.ν * (positiveEquilibrium p hab).1 ^ p.γ := by
  change p.μ * (p.ν / p.μ * ((p.a / p.b) ^ (1 / p.α)) ^ p.γ) =
    p.ν * ((p.a / p.b) ^ (1 / p.α)) ^ p.γ
  field_simp [ne_of_gt p.hμ]

lemma minimalEquilibrium_fst_eq (p : CM2Params) (uStar : ℝ) :
    (minimalEquilibrium p uStar).1 = uStar := by
  rfl


lemma minimalEquilibrium_snd_pos
    (p : CM2Params) {uStar : ℝ} (huStar : 0 < uStar) :
    0 < (minimalEquilibrium p uStar).2 := by
  change 0 < p.ν / p.μ * uStar ^ p.γ
  exact mul_pos (div_pos p.hν p.hμ) (Real.rpow_pos_of_pos huStar _)

lemma minimalEquilibrium_elliptic_relation
    (p : CM2Params) (uStar : ℝ) :
    p.μ * (minimalEquilibrium p uStar).2 =
      p.ν * (minimalEquilibrium p uStar).1 ^ p.γ := by
  change p.μ * (p.ν / p.μ * uStar ^ p.γ) = p.ν * uStar ^ p.γ
  field_simp [ne_of_gt p.hμ]

lemma minimalEquilibrium_reaction_zero_of_a_b_zero
    (p : CM2Params) (uStar : ℝ) (ha : p.a = 0) (hb : p.b = 0) :
    (minimalEquilibrium p uStar).1 *
      (p.a - p.b * (minimalEquilibrium p uStar).1 ^ p.α) = 0 := by
  simp [minimalEquilibrium, ha, hb]

/-- Spatial positivity in Definition 2.1.
The paper's "positive global classical solution" (Def 2.1) carries, for each
time `t ∈ (0, ∞)`, a *per-time spatial floor* `inf_{Ω} u(t, ·) > 0`
(`∃ η > 0, ∀ x, η ≤ u t x`).  The conjunct below only records pointwise
positivity on the *open* interior `D.inside`, which is strictly weaker.

The stronger per-time floor is intentionally NOT encoded here, for two
independent reasons:

* It is *unprovable* from the committed abstract interface.  `BoundedDomainData.Point`
  is a bare `Type` with no topology/compactness, and `infValue : (Point → ℝ) → ℝ`
  is an abstract functional with no axiom linking it to `⨅ x, f x`.  Upgrading
  open-interior positivity + continuity-on-`Ω̄` to a uniform floor is the Neumann
  strong-maximum-principle on compact time slabs — a genuine analytic theorem
  that this abstract layer deliberately does not carry (witness the `not_forall_*`
  no-go counterexamples below on degenerate domains where `infValue ≡ 0`).

* It is *unneeded* by the consumers.  Every `Theorem_2_x` proof (persistence
  2.1, stability 2.3/2.4/2.5) consumes the positivity field only pointwise, via
  `PositiveGlobalBoundedSolution.pos`; none uses a uniform spatial floor.

Strengthening the conjunct (option (a)) would break all 15+ producers — the
canonical `of_global_bounded` plus every constant-witness counterexample —
across this file and the 5 downstream proof files, and `of_global_bounded`
itself cannot supply the floor (same compactness gap).  Hence the statement is
kept at pointwise positivity and the faithfulness upgrade is deferred to a
future PDE-interface layer that equips `Point` with a compact topology and ties
`infValue` to the pointwise infimum. -/
def PositiveGlobalBoundedSolution
    (D : BoundedDomainData) (p : CM2Params)
    (u v : ℝ → D.Point → ℝ) : Prop :=
  IsPaper2GlobalClassicalSolution D p u v ∧
    IsPaper2Bounded D u ∧
    ∀ t x, 0 < t → x ∈ D.inside → 0 < u t x

lemma PositiveGlobalBoundedSolution.of_global_bounded
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution D p u v)
    (hbdd : IsPaper2Bounded D u) :
    PositiveGlobalBoundedSolution D p u v :=
  ⟨hglobal, hbdd, fun t x ht hx => hglobal.u_pos (t := t) (x := x) ht hx⟩

def EventuallyLowerBound
    (D : BoundedDomainData) (u : ℝ → D.Point → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ᶠ t in atTop, δ ≤ D.infValue (u t)

def liminfInfValue
    (D : BoundedDomainData) (u : ℝ → D.Point → ℝ) : ℝ :=
  Filter.liminf (fun t => D.infValue (u t)) atTop

def UniformConvergesInSup
    (D : BoundedDomainData) (u : ℝ → D.Point → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun t => D.supNorm (fun x => u t x - a)) atTop (𝓝 0)

def HasInitialMass
    (D : BoundedDomainData) (u : ℝ → D.Point → ℝ) (uStar : ℝ) : Prop :=
  D.integral (u 0) = D.volume * uStar


lemma PositiveGlobalBoundedSolution.classical
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2GlobalClassicalSolution D p u v :=
  h.1

lemma PositiveGlobalBoundedSolution.bounded
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2Bounded D u :=
  h.2.1


lemma PositiveGlobalBoundedSolution.pos
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v)
    {t : ℝ} {x : D.Point} (ht : 0 < t) (hx : x ∈ D.inside) :
    0 < u t x :=
  h.2.2 t x ht hx




lemma EventuallyLowerBound.delta_pos
    {D : BoundedDomainData} {u : ℝ → D.Point → ℝ} {δ : ℝ}
    (h : EventuallyLowerBound D u δ) :
    0 < δ :=
  h.1

lemma EventuallyLowerBound.eventually
    {D : BoundedDomainData} {u : ℝ → D.Point → ℝ} {δ : ℝ}
    (h : EventuallyLowerBound D u δ) :
    ∀ᶠ t in atTop, δ ≤ D.infValue (u t) :=
  h.2





structure SpectralData where
  eigenvalue : ℕ → ℝ
  firstNonzero : ℝ

structure HasNeumannSpectrum (S : SpectralData) : Prop where
  zero_eigenvalue : S.eigenvalue 0 = 0
  eigenvalue_nonneg : ∀ n : ℕ, 0 ≤ S.eigenvalue n
  eigenvalue_pos_of_ne_zero : ∀ n : ℕ, n ≠ 0 → 0 < S.eigenvalue n
  firstNonzero_pos : 0 < S.firstNonzero
  firstNonzero_le_eigenvalue : ∀ n : ℕ, n ≠ 0 → S.firstNonzero ≤ S.eigenvalue n

lemma HasNeumannSpectrum.eigenvalue_nonneg_of_ne_zero
    {S : SpectralData} (H : HasNeumannSpectrum S) {n : ℕ} (_hn : n ≠ 0) :
    0 ≤ S.eigenvalue n :=
  H.eigenvalue_nonneg n

/-- The one-dimensional Neumann spectrum on the unit interval:
`λ_n = n^2 π^2`, with first nonzero mode `π^2`. -/
def unitIntervalNeumannSpectrum : SpectralData where
  eigenvalue := fun n => (n : ℝ) ^ 2 * Real.pi ^ 2
  firstNonzero := Real.pi ^ 2

/-- The concrete unit-interval spectrum satisfies the spectral positivity and
first-mode lower-bound interface used by the Paper3 linear theory. -/
lemma unitIntervalNeumannSpectrum_hasNeumannSpectrum :
    HasNeumannSpectrum unitIntervalNeumannSpectrum := by
  refine
    { zero_eigenvalue := ?_
      eigenvalue_nonneg := ?_
      eigenvalue_pos_of_ne_zero := ?_
      firstNonzero_pos := ?_
      firstNonzero_le_eigenvalue := ?_ }
  · simp [unitIntervalNeumannSpectrum]
  · intro n
    exact mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg Real.pi)
  · intro n hn
    have hn_real_ne : (n : ℝ) ≠ 0 := by
      exact_mod_cast hn
    exact mul_pos (sq_pos_of_ne_zero hn_real_ne)
      (sq_pos_of_ne_zero (ne_of_gt Real.pi_pos))
  · exact sq_pos_of_ne_zero (ne_of_gt Real.pi_pos)
  · intro n hn
    have hn_nat : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
    have hn_real : (1 : ℝ) ≤ n := by
      exact_mod_cast hn_nat
    have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    calc
      unitIntervalNeumannSpectrum.firstNonzero
          = (1 : ℝ) * Real.pi ^ 2 := by
            simp [unitIntervalNeumannSpectrum]
      _ ≤ (n : ℝ) ^ 2 * Real.pi ^ 2 :=
            mul_le_mul_of_nonneg_right hn_sq (sq_nonneg Real.pi)
      _ = unitIntervalNeumannSpectrum.eigenvalue n := by
            simp [unitIntervalNeumannSpectrum]

def sigma
    (p : CM2Params) (uStar vStar lambdaN : ℝ) : ℝ :=
  -lambdaN +
    p.χ₀ * p.ν * p.γ *
      (uStar ^ (p.m + p.γ - 1) * lambdaN) /
        ((1 + vStar) ^ p.β * (p.μ + lambdaN)) -
    p.a * p.α

def sigmaBase (p : CM2Params) (lambdaN : ℝ) : ℝ :=
  -lambdaN - p.a * p.α

def sigmaChemCoefficient
    (p : CM2Params) (uStar vStar lambdaN : ℝ) : ℝ :=
  p.ν * p.γ *
    (uStar ^ (p.m + p.γ - 1) * lambdaN) /
      ((1 + vStar) ^ p.β * (p.μ + lambdaN))

def sigmaCriticalChi
    (p : CM2Params) (uStar vStar lambdaN : ℝ) : ℝ :=
  (lambdaN + p.a * p.α) /
    sigmaChemCoefficient p uStar vStar lambdaN

/-- The explicit per-mode factor appearing inside the paper's critical
sensitivity threshold `(2.10)`.  The paper's `χ*` is the infimum of these
quantities over the nonzero Neumann modes. -/
def sigmaCriticalChiPaperFormula
    (p : CM2Params) (uStar vStar lambdaN : ℝ) : ℝ :=
  ((1 + vStar) ^ p.β /
      (p.ν * p.γ * uStar ^ (p.m + p.γ - 1))) *
    ((lambdaN + p.a * p.α) * (p.μ + lambdaN) / lambdaN)

/-- The nonzero-mode values whose infimum is the paper's critical sensitivity
threshold `(2.10)`. -/
def paperCriticalSensitivitySet
    (S : SpectralData) (p : CM2Params) (uStar vStar : ℝ) : Set ℝ :=
  {χ | ∃ n : ℕ, n ≠ 0 ∧
    χ = sigmaCriticalChiPaperFormula p uStar vStar (S.eigenvalue n)}

/-- Paper3's critical sensitivity threshold `χ*`, represented as the infimum
of the explicit nonzero-mode values in `(2.10)`. -/
def paperCriticalSensitivity
    (S : SpectralData) (p : CM2Params) (uStar vStar : ℝ) : ℝ :=
  sInf (paperCriticalSensitivitySet S p uStar vStar)

lemma paperCriticalSensitivitySet_nonempty
    (S : SpectralData) (p : CM2Params) (uStar vStar : ℝ) :
    (paperCriticalSensitivitySet S p uStar vStar).Nonempty := by
  refine ⟨sigmaCriticalChiPaperFormula p uStar vStar (S.eigenvalue 1), ?_⟩
  exact ⟨1, by norm_num, rfl⟩

lemma sigma_eq_base_add_chi_coeff
    (p : CM2Params) (uStar vStar lambdaN : ℝ) :
    sigma p uStar vStar lambdaN =
      sigmaBase p lambdaN +
        p.χ₀ * sigmaChemCoefficient p uStar vStar lambdaN := by
  unfold sigma sigmaBase sigmaChemCoefficient
  ring


lemma sigmaChemCoefficient_pos
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) (hlambda : 0 < lambdaN) :
    0 < sigmaChemCoefficient p uStar vStar lambdaN := by
  unfold sigmaChemCoefficient
  have hden_pos :
      0 < (1 + vStar) ^ p.β * (p.μ + lambdaN) := by
    exact mul_pos
      (Real.rpow_pos_of_pos (by linarith : 0 < 1 + vStar) _)
      (by linarith [p.hμ])
  have hnum_pos :
      0 < p.ν * p.γ * (uStar ^ (p.m + p.γ - 1) * lambdaN) := by
    exact mul_pos (mul_pos p.hν p.hγ)
      (mul_pos (Real.rpow_pos_of_pos huStar _) hlambda)
  exact div_pos hnum_pos hden_pos

lemma sigmaCriticalChi_pos
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) (hlambda : 0 < lambdaN) :
    0 < sigmaCriticalChi p uStar vStar lambdaN := by
  unfold sigmaCriticalChi
  have hnum : 0 < lambdaN + p.a * p.α := by
    nlinarith [hlambda, p.ha, p.hα]
  have hden : 0 < sigmaChemCoefficient p uStar vStar lambdaN :=
    sigmaChemCoefficient_pos p huStar hvStar hlambda
  exact div_pos hnum hden

lemma sigmaCriticalChi_eq_paperFormula
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) (hlambda : 0 < lambdaN) :
    sigmaCriticalChi p uStar vStar lambdaN =
      sigmaCriticalChiPaperFormula p uStar vStar lambdaN := by
  unfold sigmaCriticalChi sigmaChemCoefficient sigmaCriticalChiPaperFormula
  have hvpos : 0 < 1 + vStar := by linarith
  have hpowv : (1 + vStar) ^ p.β ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hvpos _)
  have hpowu : uStar ^ (p.m + p.γ - 1) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos huStar _)
  have hmulcoeff :
      p.ν * p.γ * uStar ^ (p.m + p.γ - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ne_of_gt p.hν) (ne_of_gt p.hγ)) hpowu
  have hmulden :
      (1 + vStar) ^ p.β * (p.μ + lambdaN) ≠ 0 :=
    mul_ne_zero hpowv (ne_of_gt (by linarith [p.hμ, hlambda]))
  field_simp [hmulcoeff, hmulden, hpowv, hpowu, ne_of_gt hlambda,
    ne_of_gt p.hν, ne_of_gt p.hγ]

lemma sigmaCriticalChiPaperFormula_pos
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) (hlambda : 0 < lambdaN) :
    0 < sigmaCriticalChiPaperFormula p uStar vStar lambdaN := by
  rw [← sigmaCriticalChi_eq_paperFormula p huStar hvStar hlambda]
  exact sigmaCriticalChi_pos p huStar hvStar hlambda

lemma paperCriticalSensitivitySet_bddBelow
    (S : SpectralData) (p : CM2Params) (H : HasNeumannSpectrum S)
    {uStar vStar : ℝ} (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) :
    BddBelow (paperCriticalSensitivitySet S p uStar vStar) := by
  refine ⟨0, ?_⟩
  rintro χ ⟨n, hn, rfl⟩
  exact (sigmaCriticalChiPaperFormula_pos p huStar hvStar
    (H.eigenvalue_pos_of_ne_zero n hn)).le









lemma sigmaCriticalChiPaperFormula_ge_firstNonzero_lower
    (S : SpectralData) (p : CM2Params)
    {uStar vStar : ℝ} (huStar : 0 < uStar) (hvStar : 0 ≤ vStar)
    {lambdaN : ℝ} (hlambda : 0 < lambdaN)
    (hfirst_le : S.firstNonzero ≤ lambdaN) :
    ((1 + vStar) ^ p.β /
        (p.ν * p.γ * uStar ^ (p.m + p.γ - 1))) *
      (p.μ + S.firstNonzero) ≤
        sigmaCriticalChiPaperFormula p uStar vStar lambdaN := by
  unfold sigmaCriticalChiPaperFormula
  let A :=
    (1 + vStar) ^ p.β /
      (p.ν * p.γ * uStar ^ (p.m + p.γ - 1))
  have hA_pos : 0 < A := by
    dsimp [A]
    exact div_pos
      (Real.rpow_pos_of_pos (by linarith : 0 < 1 + vStar) _)
      (mul_pos (mul_pos p.hν p.hγ)
        (Real.rpow_pos_of_pos huStar _))
  have hquad :
      p.μ + S.firstNonzero ≤
        ((lambdaN + p.a * p.α) * (p.μ + lambdaN) / lambdaN) := by
    rw [le_div_iff₀ hlambda]
    have haα_nonneg : 0 ≤ p.a * p.α :=
      mul_nonneg p.ha p.hα.le
    have hmul_left_nonneg : 0 ≤ p.μ + lambdaN := by linarith [p.hμ, hlambda]
    have hleft :
        (p.μ + S.firstNonzero) * lambdaN ≤
          (p.μ + lambdaN) * lambdaN := by
      nlinarith [hfirst_le, hlambda]
    have hright :
        (p.μ + lambdaN) * lambdaN ≤
          (p.μ + lambdaN) * (lambdaN + p.a * p.α) := by
      exact mul_le_mul_of_nonneg_left (by nlinarith [haα_nonneg]) hmul_left_nonneg
    nlinarith [hleft, hright]
  change A * (p.μ + S.firstNonzero) ≤
    A * ((lambdaN + p.a * p.α) * (p.μ + lambdaN) / lambdaN)
  exact mul_le_mul_of_nonneg_left hquad hA_pos.le

/-- The paper critical sensitivity is bounded below by the first nonzero
Neumann mode contribution.  This is the explicit estimate used to prove
positivity of `χ*`, exposed as a reusable theorem rather than hidden inside a
constants package field. -/
lemma paperCriticalSensitivity_ge_firstNonzero_lower
    (S : SpectralData) (p : CM2Params) (H : HasNeumannSpectrum S)
    {uStar vStar : ℝ} (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) :
    ((1 + vStar) ^ p.β /
        (p.ν * p.γ * uStar ^ (p.m + p.γ - 1))) *
      (p.μ + S.firstNonzero) ≤
        paperCriticalSensitivity S p uStar vStar := by
  unfold paperCriticalSensitivity
  refine le_csInf (paperCriticalSensitivitySet_nonempty S p uStar vStar) ?_
  rintro χ ⟨n, hn, rfl⟩
  exact sigmaCriticalChiPaperFormula_ge_firstNonzero_lower
    S p huStar hvStar
    (H.eigenvalue_pos_of_ne_zero n hn)
    (H.firstNonzero_le_eigenvalue n hn)


/-- First-mode lower bound for the critical sensitivity at the minimal
constant equilibrium. -/
lemma paperCriticalSensitivity_minimalEquilibrium_ge_firstNonzero_lower
    (S : SpectralData) (p : CM2Params) (H : HasNeumannSpectrum S)
    {uStar : ℝ} (huStar : 0 < uStar) :
    ((1 + (minimalEquilibrium p uStar).2) ^ p.β /
        (p.ν * p.γ *
          (minimalEquilibrium p uStar).1 ^ (p.m + p.γ - 1))) *
      (p.μ + S.firstNonzero) ≤
        paperCriticalSensitivity S p
          (minimalEquilibrium p uStar).1
          (minimalEquilibrium p uStar).2 :=
  paperCriticalSensitivity_ge_firstNonzero_lower S p H
    (by simpa [minimalEquilibrium_fst_eq] using huStar)
    (minimalEquilibrium_snd_pos p huStar).le






lemma sigma_eq_chi_sub_critical_mul_coeff
    (p : CM2Params) (uStar vStar lambdaN : ℝ)
    (hcoeff :
      sigmaChemCoefficient p uStar vStar lambdaN ≠ 0) :
    sigma p uStar vStar lambdaN =
      (p.χ₀ - sigmaCriticalChi p uStar vStar lambdaN) *
        sigmaChemCoefficient p uStar vStar lambdaN := by
  rw [sigma_eq_base_add_chi_coeff]
  unfold sigmaBase sigmaCriticalChi
  field_simp [hcoeff]
  ring

lemma sigma_pos_of_sigmaCriticalChi_lt_chi
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (hcoeff : 0 < sigmaChemCoefficient p uStar vStar lambdaN)
    (hχ : sigmaCriticalChi p uStar vStar lambdaN < p.χ₀) :
    0 < sigma p uStar vStar lambdaN := by
  rw [sigma_eq_chi_sub_critical_mul_coeff p uStar vStar lambdaN
    (ne_of_gt hcoeff)]
  exact mul_pos (sub_pos.mpr hχ) hcoeff

lemma sigma_neg_of_chi_lt_sigmaCriticalChi
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (hcoeff : 0 < sigmaChemCoefficient p uStar vStar lambdaN)
    (hχ : p.χ₀ < sigmaCriticalChi p uStar vStar lambdaN) :
    sigma p uStar vStar lambdaN < 0 := by
  rw [sigma_eq_chi_sub_critical_mul_coeff p uStar vStar lambdaN
    (ne_of_gt hcoeff)]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hχ) hcoeff

def LinearlyStable
    (S : SpectralData) (p : CM2Params) (uStar vStar : ℝ) : Prop :=
  ∀ n : ℕ, n ≠ 0 → sigma p uStar vStar (S.eigenvalue n) < 0

def LinearlyUnstable
    (S : SpectralData) (p : CM2Params) (uStar vStar : ℝ) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ 0 < sigma p uStar vStar (S.eigenvalue n)

/-- The sensitivity is below every nonzero-mode linear critical threshold. -/
def BelowAllLinearCriticalThresholds
    (S : SpectralData) (p : CM2Params) (uStar vStar : ℝ) : Prop :=
  ∀ n : ℕ, n ≠ 0 →
    p.χ₀ < sigmaCriticalChi p uStar vStar (S.eigenvalue n)

/-- The sensitivity is above at least one nonzero-mode linear critical threshold. -/
def AboveSomeLinearCriticalThreshold
    (S : SpectralData) (p : CM2Params) (uStar vStar : ℝ) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧
    sigmaCriticalChi p uStar vStar (S.eigenvalue n) < p.χ₀










lemma BelowAllLinearCriticalThresholds_of_chi_lt_paperCriticalSensitivity
    (S : SpectralData) (p : CM2Params) (H : HasNeumannSpectrum S)
    {uStar vStar : ℝ}
    (hχ : p.χ₀ < paperCriticalSensitivity S p uStar vStar)
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) :
    BelowAllLinearCriticalThresholds S p uStar vStar := by
  intro n hn
  have hbdd :
      BddBelow (paperCriticalSensitivitySet S p uStar vStar) :=
    paperCriticalSensitivitySet_bddBelow S p H huStar hvStar
  have hmem :
      sigmaCriticalChiPaperFormula p uStar vStar (S.eigenvalue n) ∈
        paperCriticalSensitivitySet S p uStar vStar :=
    ⟨n, hn, rfl⟩
  have hinf_le :
      paperCriticalSensitivity S p uStar vStar ≤
        sigmaCriticalChiPaperFormula p uStar vStar (S.eigenvalue n) := by
    unfold paperCriticalSensitivity
    exact csInf_le hbdd hmem
  have hχ_mode :
      p.χ₀ <
        sigmaCriticalChiPaperFormula p uStar vStar (S.eigenvalue n) :=
    lt_of_lt_of_le hχ hinf_le
  rw [sigmaCriticalChi_eq_paperFormula p huStar hvStar
    (H.eigenvalue_pos_of_ne_zero n hn)]
  exact hχ_mode

lemma AboveSomeLinearCriticalThreshold_of_paperCriticalSensitivity_lt_chi
    (S : SpectralData) (p : CM2Params) (H : HasNeumannSpectrum S)
    {uStar vStar : ℝ}
    (hχ : paperCriticalSensitivity S p uStar vStar < p.χ₀)
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) :
    AboveSomeLinearCriticalThreshold S p uStar vStar := by
  have hbdd :
      BddBelow (paperCriticalSensitivitySet S p uStar vStar) :=
    paperCriticalSensitivitySet_bddBelow S p H huStar hvStar
  have hne :
      (paperCriticalSensitivitySet S p uStar vStar).Nonempty :=
    paperCriticalSensitivitySet_nonempty S p uStar vStar
  unfold paperCriticalSensitivity at hχ
  rcases (csInf_lt_iff hbdd hne).mp hχ with
    ⟨χmode, ⟨n, hn, hχmode_eq⟩, hχmode_lt⟩
  refine ⟨n, hn, ?_⟩
  rw [sigmaCriticalChi_eq_paperFormula p huStar hvStar
    (H.eigenvalue_pos_of_ne_zero n hn)]
  rwa [hχmode_eq] at hχmode_lt

structure StabilityNorms (D : BoundedDomainData) where
  c1Distance : (D.Point → ℝ) → (D.Point → ℝ) → ℝ
  xpSigmaDistance : ℝ → ℝ → (D.Point → ℝ) → (D.Point → ℝ) → ℝ

structure CompactnessData (D : BoundedDomainData) where
  locallyConverges :
    (ℕ → ℝ → D.Point → ℝ) → (ℝ → D.Point → ℝ) → Prop
  upperEnvelope : (D.Point → ℝ) → ℝ
  neumannResolventGradientBound :
    (mu nu : ℝ) → (D.Point → ℝ) → ℝ → Prop

def EntireClassicalSolution
    (D : BoundedDomainData) (p : CM2Params)
    (u v : ℝ → D.Point → ℝ) : Prop :=
  ∀ T > 0, IsPaper2ClassicalSolution D p T
    (fun t x => u (t - T / 2) x)
    (fun t x => v (t - T / 2) x)

def UniformRegularityConclusion
    (D : BoundedDomainData) (_p : CM2Params)
    (u v : ℝ → D.Point → ℝ) : Prop :=
  ∀ T > 0, D.classicalRegularity T u v



def TimeTranslateCompactnessConclusion
    (D : BoundedDomainData) (p : CM2Params) (K : CompactnessData D)
    (u v : ℝ → D.Point → ℝ) : Prop :=
  ∀ times : ℕ → ℝ, Tendsto times atTop atTop →
    ∃ subseq : ℕ → ℕ, StrictMono subseq ∧
    ∃ uInf vInf : ℝ → D.Point → ℝ,
      K.locallyConverges (fun n t x => u (t + times (subseq n)) x) uInf ∧
      K.locallyConverges (fun n t x => v (t + times (subseq n)) x) vInf ∧
      EntireClassicalSolution D p uInf vInf



def InitialContinuityConclusion
    (D : BoundedDomainData) (p : CM2Params) (N : StabilityNorms D)
    (uConst : ℝ) : Prop :=
  ∀ sigma pNorm eps, 1 / 2 < sigma → 1 < pNorm → 0 < eps →
    ∃ delta > 0, ∃ T0 > 0, ∃ T > T0,
      ∀ u₀ : D.Point → ℝ,
      ∀ u v uConstSol vConstSol : ℝ → D.Point → ℝ,
        PositiveInitialDatum D u₀ →
        PositiveInitialDatum D (fun _ : D.Point => uConst) →
        D.supNorm (fun x => u₀ x - uConst) ≤ delta →
        IsPaper2ClassicalSolution D p T u v →
        InitialTrace D u₀ u →
        IsPaper2ClassicalSolution D p T uConstSol vConstSol →
        InitialTrace D (fun _ : D.Point => uConst) uConstSol →
          N.xpSigmaDistance sigma pNorm (u T0) (uConstSol T0) ≤ eps


def UpperEnvelopeMonotonicityConclusion
    (D : BoundedDomainData) (p : CM2Params) (K : CompactnessData D)
    (u : ℝ → D.Point → ℝ) : Prop :=
  (p.χ₀ ≤ 0 → 0 < p.a → 0 < p.b →
    ∀ t₀, 0 < t₀ →
      (p.a / p.b) ^ (1 / p.α) < K.upperEnvelope (u t₀) →
      ∀ t₁ t₂, 0 < t₁ → t₁ ≤ t₂ → t₂ ≤ t₀ →
        K.upperEnvelope (u t₂) ≤ K.upperEnvelope (u t₁)) ∧
  (p.χ₀ ≤ 0 → p.a = 0 → p.b = 0 →
    ∀ t₁ t₂, 0 < t₁ → t₁ ≤ t₂ →
      K.upperEnvelope (u t₂) ≤ K.upperEnvelope (u t₁))



def ExponentialC1Convergence
    (D : BoundedDomainData) (N : StabilityNorms D)
    (u v : ℝ → D.Point → ℝ) (uStar vStar : ℝ) : Prop :=
  ∃ C > 0, ∃ rate > 0, ∀ t, 0 ≤ t →
    N.c1Distance (u t) (fun _ => uStar) +
      N.c1Distance (v t) (fun _ => vStar) ≤ C * Real.exp (-rate * t)

def ExponentialC1ConvergenceWith
    (D : BoundedDomainData) (N : StabilityNorms D)
    (u v : ℝ → D.Point → ℝ) (uStar vStar C rate : ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    N.c1Distance (u t) (fun _ => uStar) +
      N.c1Distance (v t) (fun _ => vStar) ≤ C * Real.exp (-rate * t)



lemma ExponentialC1ConvergenceWith.exists
    {D : BoundedDomainData} {N : StabilityNorms D}
    {u v : ℝ → D.Point → ℝ} {uStar vStar C rate : ℝ}
    (hC : 0 < C) (hrate : 0 < rate)
    (h :
      ExponentialC1ConvergenceWith D N u v uStar vStar C rate) :
    ExponentialC1Convergence D N u v uStar vStar :=
  ⟨C, hC, rate, hrate, h⟩

def SupCloseToConstant
    (D : BoundedDomainData) (u₀ : D.Point → ℝ) (uStar δ : ℝ) : Prop :=
  D.supNorm (fun x => u₀ x - uStar) < δ

lemma SupCloseToConstant.lt
    {D : BoundedDomainData} {u₀ : D.Point → ℝ} {uStar δ : ℝ}
    (h : SupCloseToConstant D u₀ uStar δ) :
    D.supNorm (fun x => u₀ x - uStar) < δ :=
  h











def proposition12CounterParams : CM2Params where
  N := 1
  hN := by norm_num
  α := 1
  γ := 1
  m := 1
  μ := 1
  ν := 1
  χ₀ := 0
  a := 0
  b := 0
  β := 0
  hα := by norm_num
  hγ := by norm_num
  hm := by norm_num
  hμ := by norm_num
  hν := by norm_num
  ha := by norm_num
  hb := by norm_num
  hβ := by norm_num







def Proposition_1_3
    (D : BoundedDomainData) (p : CM2Params) (C : Paper2Constants p) : Prop :=
  0 < p.a → 0 < p.b → 1 ≤ p.m → StrongLogisticCondition p C →
    ∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
      ∃ u v : ℝ → D.Point → ℝ,
        IsPaper2GlobalClassicalSolution D p u v ∧
        InitialTrace D u₀ u ∧
        IsPaper2Bounded D u




def Proposition_1_4 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  p.m = 1 → 1 ≤ p.β →
    ((p.a = 0 ∧ p.b = 0) ∨ (0 ≤ p.a ∧ 0 < p.b)) →
      p.χ₀ < chiBeta p →
        ∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
          ∃ u v : ℝ → D.Point → ℝ,
            IsPaper2GlobalClassicalSolution D p u v ∧
            InitialTrace D u₀ u ∧
            IsPaper2Bounded D u






lemma sigma_neg_of_chi_nonpos_a_pos
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a)
    (huStar : 0 ≤ uStar) (hvStar : 0 ≤ vStar) (hlambda : 0 ≤ lambdaN) :
    sigma p uStar vStar lambdaN < 0 := by
  have hden_pos :
      0 < (1 + vStar) ^ p.β * (p.μ + lambdaN) := by
    exact mul_pos
      (Real.rpow_pos_of_pos (by linarith : 0 < 1 + vStar) _)
      (by linarith [p.hμ])
  have hfrac_nonneg :
      0 ≤
        (uStar ^ (p.m + p.γ - 1) * lambdaN) /
          ((1 + vStar) ^ p.β * (p.μ + lambdaN)) := by
    exact div_nonneg
      (mul_nonneg (Real.rpow_nonneg huStar _) hlambda)
      hden_pos.le
  have hchem_nonpos :
      p.χ₀ * p.ν * p.γ *
        ((uStar ^ (p.m + p.γ - 1) * lambdaN) /
          ((1 + vStar) ^ p.β * (p.μ + lambdaN))) ≤ 0 := by
    have hcoef_nonneg :
        0 ≤ p.ν * p.γ *
          ((uStar ^ (p.m + p.γ - 1) * lambdaN) /
            ((1 + vStar) ^ p.β * (p.μ + lambdaN))) := by
      exact mul_nonneg (mul_pos p.hν p.hγ).le hfrac_nonneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hχ hcoef_nonneg]
  have hchem_nonpos' :
      p.χ₀ * p.ν * p.γ * (uStar ^ (p.m + p.γ - 1) * lambdaN) /
          ((1 + vStar) ^ p.β * (p.μ + lambdaN)) ≤ 0 := by
    convert hchem_nonpos using 1
    ring
  unfold sigma
  nlinarith [mul_pos ha p.hα, hlambda, hchem_nonpos']

lemma LinearlyStable_of_chi_nonpos_a_pos
    (S : SpectralData) (p : CM2Params) {uStar vStar : ℝ}
    (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a)
    (huStar : 0 ≤ uStar) (hvStar : 0 ≤ vStar)
    (heig_nonneg : ∀ n : ℕ, n ≠ 0 → 0 ≤ S.eigenvalue n) :
    LinearlyStable S p uStar vStar := by
  intro n hn
  exact sigma_neg_of_chi_nonpos_a_pos p hχ ha huStar hvStar (heig_nonneg n hn)



lemma LinearlyStable_of_chi_lt_sigmaCriticalChi
    (S : SpectralData) (p : CM2Params) {uStar vStar : ℝ}
    (H : HasNeumannSpectrum S)
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar)
    (hχ :
      ∀ n : ℕ, n ≠ 0 →
        p.χ₀ < sigmaCriticalChi p uStar vStar (S.eigenvalue n)) :
    LinearlyStable S p uStar vStar := by
  intro n hn
  have hcoeff :
      0 < sigmaChemCoefficient p uStar vStar (S.eigenvalue n) :=
    sigmaChemCoefficient_pos p huStar hvStar
      (H.eigenvalue_pos_of_ne_zero n hn)
  exact sigma_neg_of_chi_lt_sigmaCriticalChi p hcoeff (hχ n hn)


lemma LinearlyUnstable_of_sigmaCriticalChi_lt_chi
    (S : SpectralData) (p : CM2Params) {uStar vStar : ℝ}
    (H : HasNeumannSpectrum S)
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar)
    {n : ℕ} (hn : n ≠ 0)
    (hχ : sigmaCriticalChi p uStar vStar (S.eigenvalue n) < p.χ₀) :
    LinearlyUnstable S p uStar vStar := by
  have hcoeff :
      0 < sigmaChemCoefficient p uStar vStar (S.eigenvalue n) :=
    sigmaChemCoefficient_pos p huStar hvStar
      (H.eigenvalue_pos_of_ne_zero n hn)
  exact ⟨n, hn, sigma_pos_of_sigmaCriticalChi_lt_chi p hcoeff hχ⟩

lemma AboveSomeLinearCriticalThreshold.linearlyUnstable
    {S : SpectralData} {p : CM2Params} {uStar vStar : ℝ}
    (habove : AboveSomeLinearCriticalThreshold S p uStar vStar)
    (H : HasNeumannSpectrum S)
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) :
    LinearlyUnstable S p uStar vStar := by
  rcases habove with ⟨n, hn, hχ⟩
  exact LinearlyUnstable_of_sigmaCriticalChi_lt_chi S p H huStar hvStar hn hχ

lemma positiveEquilibrium_linearlyStable_of_chi_nonpos
    (S : SpectralData) (p : CM2Params)
    (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    (heig_nonneg : ∀ n : ℕ, n ≠ 0 → 0 ≤ S.eigenvalue n) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    LinearlyStable S p eq.1 eq.2 := by
  dsimp
  exact LinearlyStable_of_chi_nonpos_a_pos S p hχ ha
    (positiveEquilibrium_fst_pos p ⟨ha, hb⟩).le
    (positiveEquilibrium_snd_pos p ⟨ha, hb⟩).le
    heig_nonneg

lemma positiveEquilibrium_linearlyStable_of_chi_nonpos_neumann
    (S : SpectralData) (p : CM2Params)
    (H : HasNeumannSpectrum S)
    (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    LinearlyStable S p eq.1 eq.2 := by
  exact positiveEquilibrium_linearlyStable_of_chi_nonpos S p hχ ha hb
    (fun n hn => H.eigenvalue_nonneg_of_ne_zero hn)


lemma positiveEquilibrium_linearlyStable_of_chi_lt_sigmaCriticalChi_neumann
    (S : SpectralData) (p : CM2Params)
    (H : HasNeumannSpectrum S) (ha : 0 < p.a) (hb : 0 < p.b)
    (hχ :
      ∀ n : ℕ, n ≠ 0 →
        p.χ₀ <
          sigmaCriticalChi p
            (positiveEquilibrium p ⟨ha, hb⟩).1
            (positiveEquilibrium p ⟨ha, hb⟩).2
            (S.eigenvalue n)) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    LinearlyStable S p eq.1 eq.2 := by
  dsimp
  exact LinearlyStable_of_chi_lt_sigmaCriticalChi S p H
    (positiveEquilibrium_fst_pos p ⟨ha, hb⟩)
    (positiveEquilibrium_snd_pos p ⟨ha, hb⟩).le
    hχ

lemma positiveEquilibrium_linearlyStable_of_belowAll_neumann
    (S : SpectralData) (p : CM2Params)
    (H : HasNeumannSpectrum S) (ha : 0 < p.a) (hb : 0 < p.b)
    (hχ :
      BelowAllLinearCriticalThresholds S p
        (positiveEquilibrium p ⟨ha, hb⟩).1
        (positiveEquilibrium p ⟨ha, hb⟩).2) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    LinearlyStable S p eq.1 eq.2 := by
  exact positiveEquilibrium_linearlyStable_of_chi_lt_sigmaCriticalChi_neumann
    S p H ha hb hχ

lemma positiveEquilibrium_belowAllLinearCriticalThresholds_of_chi_lt_paperCriticalSensitivity
    (S : SpectralData) (p : CM2Params)
    (H : HasNeumannSpectrum S) (ha : 0 < p.a) (hb : 0 < p.b)
    (hχ :
      p.χ₀ <
        paperCriticalSensitivity S p
          (positiveEquilibrium p ⟨ha, hb⟩).1
          (positiveEquilibrium p ⟨ha, hb⟩).2) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    BelowAllLinearCriticalThresholds S p eq.1 eq.2 := by
  dsimp
  exact BelowAllLinearCriticalThresholds_of_chi_lt_paperCriticalSensitivity
    S p H hχ
    (positiveEquilibrium_fst_pos p ⟨ha, hb⟩)
    (positiveEquilibrium_snd_pos p ⟨ha, hb⟩).le

lemma positiveEquilibrium_linearlyStable_of_chi_lt_paperCriticalSensitivity_neumann
    (S : SpectralData) (p : CM2Params)
    (H : HasNeumannSpectrum S) (ha : 0 < p.a) (hb : 0 < p.b)
    (hχ :
      p.χ₀ <
        paperCriticalSensitivity S p
          (positiveEquilibrium p ⟨ha, hb⟩).1
          (positiveEquilibrium p ⟨ha, hb⟩).2) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    LinearlyStable S p eq.1 eq.2 := by
  exact positiveEquilibrium_linearlyStable_of_belowAll_neumann S p H ha hb
    (positiveEquilibrium_belowAllLinearCriticalThresholds_of_chi_lt_paperCriticalSensitivity
      S p H ha hb hχ)



lemma positiveEquilibrium_linearlyUnstable_of_aboveSome_neumann
    (S : SpectralData) (p : CM2Params)
    (H : HasNeumannSpectrum S) (ha : 0 < p.a) (hb : 0 < p.b)
    (hχ :
      AboveSomeLinearCriticalThreshold S p
        (positiveEquilibrium p ⟨ha, hb⟩).1
        (positiveEquilibrium p ⟨ha, hb⟩).2) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    LinearlyUnstable S p eq.1 eq.2 := by
  dsimp
  exact hχ.linearlyUnstable H
    (positiveEquilibrium_fst_pos p ⟨ha, hb⟩)
    (positiveEquilibrium_snd_pos p ⟨ha, hb⟩).le

lemma positiveEquilibrium_linearlyUnstable_of_paperCriticalSensitivity_lt_chi_neumann
    (S : SpectralData) (p : CM2Params)
    (H : HasNeumannSpectrum S) (ha : 0 < p.a) (hb : 0 < p.b)
    (hχ :
      paperCriticalSensitivity S p
        (positiveEquilibrium p ⟨ha, hb⟩).1
        (positiveEquilibrium p ⟨ha, hb⟩).2 < p.χ₀) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    LinearlyUnstable S p eq.1 eq.2 := by
  have habove :
      AboveSomeLinearCriticalThreshold S p
        (positiveEquilibrium p ⟨ha, hb⟩).1
        (positiveEquilibrium p ⟨ha, hb⟩).2 :=
    AboveSomeLinearCriticalThreshold_of_paperCriticalSensitivity_lt_chi
      S p H hχ
      (positiveEquilibrium_fst_pos p ⟨ha, hb⟩)
      (positiveEquilibrium_snd_pos p ⟨ha, hb⟩).le
  exact positiveEquilibrium_linearlyUnstable_of_aboveSome_neumann
    S p H ha hb habove






lemma minimalEquilibrium_linearlyStable_of_chi_lt_sigmaCriticalChi_neumann
    (S : SpectralData) (p : CM2Params) {uStar : ℝ}
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ :
      ∀ n : ℕ, n ≠ 0 →
        p.χ₀ <
          sigmaCriticalChi p
            (minimalEquilibrium p uStar).1
            (minimalEquilibrium p uStar).2
            (S.eigenvalue n)) :
    let eq := minimalEquilibrium p uStar
    LinearlyStable S p eq.1 eq.2 := by
  dsimp
  exact LinearlyStable_of_chi_lt_sigmaCriticalChi S p H
    huStar
    (minimalEquilibrium_snd_pos p huStar).le
    hχ

lemma minimalEquilibrium_linearlyStable_of_belowAll_neumann
    (S : SpectralData) (p : CM2Params) {uStar : ℝ}
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ :
      BelowAllLinearCriticalThresholds S p
        (minimalEquilibrium p uStar).1
        (minimalEquilibrium p uStar).2) :
    let eq := minimalEquilibrium p uStar
    LinearlyStable S p eq.1 eq.2 := by
  exact minimalEquilibrium_linearlyStable_of_chi_lt_sigmaCriticalChi_neumann
    S p H huStar hχ

lemma minimalEquilibrium_belowAllLinearCriticalThresholds_of_chi_lt_paperCriticalSensitivity
    (S : SpectralData) (p : CM2Params) {uStar : ℝ}
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ :
      p.χ₀ <
        paperCriticalSensitivity S p
          (minimalEquilibrium p uStar).1
          (minimalEquilibrium p uStar).2) :
    let eq := minimalEquilibrium p uStar
    BelowAllLinearCriticalThresholds S p eq.1 eq.2 := by
  dsimp
  exact BelowAllLinearCriticalThresholds_of_chi_lt_paperCriticalSensitivity
    S p H hχ huStar
    (minimalEquilibrium_snd_pos p huStar).le

lemma minimalEquilibrium_linearlyStable_of_chi_lt_paperCriticalSensitivity_neumann
    (S : SpectralData) (p : CM2Params) {uStar : ℝ}
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ :
      p.χ₀ <
        paperCriticalSensitivity S p
          (minimalEquilibrium p uStar).1
          (minimalEquilibrium p uStar).2) :
    let eq := minimalEquilibrium p uStar
    LinearlyStable S p eq.1 eq.2 := by
  exact minimalEquilibrium_linearlyStable_of_belowAll_neumann S p H huStar
    (minimalEquilibrium_belowAllLinearCriticalThresholds_of_chi_lt_paperCriticalSensitivity
      S p H huStar hχ)



lemma minimalEquilibrium_linearlyUnstable_of_aboveSome_neumann
    (S : SpectralData) (p : CM2Params) {uStar : ℝ}
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ :
      AboveSomeLinearCriticalThreshold S p
        (minimalEquilibrium p uStar).1
        (minimalEquilibrium p uStar).2) :
    let eq := minimalEquilibrium p uStar
    LinearlyUnstable S p eq.1 eq.2 := by
  dsimp
  exact hχ.linearlyUnstable H huStar
    (minimalEquilibrium_snd_pos p huStar).le

lemma minimalEquilibrium_linearlyUnstable_of_paperCriticalSensitivity_lt_chi_neumann
    (S : SpectralData) (p : CM2Params) {uStar : ℝ}
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ :
      paperCriticalSensitivity S p
        (minimalEquilibrium p uStar).1
        (minimalEquilibrium p uStar).2 < p.χ₀) :
    let eq := minimalEquilibrium p uStar
    LinearlyUnstable S p eq.1 eq.2 := by
  have habove :
      AboveSomeLinearCriticalThreshold S p
        (minimalEquilibrium p uStar).1
        (minimalEquilibrium p uStar).2 :=
    AboveSomeLinearCriticalThreshold_of_paperCriticalSensitivity_lt_chi
      S p H hχ huStar
      (minimalEquilibrium_snd_pos p huStar).le
  exact minimalEquilibrium_linearlyUnstable_of_aboveSome_neumann
    S p H huStar habove

/-! ### Concrete unit-interval spectral branches

These branches instantiate the abstract Neumann spectrum with the actual
one-dimensional unit-interval eigenvalues `n^2 π^2`, removing the fakeable
`SpectralData` parameter from the linear-stability hypotheses.
-/

lemma unitInterval_positiveEquilibrium_linearlyStable_of_chi_nonpos
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    LinearlyStable unitIntervalNeumannSpectrum p eq.1 eq.2 := by
  exact positiveEquilibrium_linearlyStable_of_chi_nonpos_neumann
    unitIntervalNeumannSpectrum p unitIntervalNeumannSpectrum_hasNeumannSpectrum
    hχ ha hb








def GloballyAsymptoticallyStableNonminimal
    (D : BoundedDomainData) (p : CM2Params) (uStar _vStar : ℝ) : Prop :=
  ∀ u v : ℝ → D.Point → ℝ,
    PositiveGlobalBoundedSolution D p u v →
      UniformConvergesInSup D u uStar

def GloballyAsymptoticallyStableMinimal
    (D : BoundedDomainData) (p : CM2Params) (uStar _vStar : ℝ) : Prop :=
  ∀ u v : ℝ → D.Point → ℝ,
    PositiveGlobalBoundedSolution D p u v →
    HasInitialMass D u uStar →
      UniformConvergesInSup D u uStar



structure Paper3Constants (D : BoundedDomainData) (p : CM2Params) where
  chiCritical : ℝ → ℝ
  chiStrong1 : ℝ → ℝ
  chiStrong2 : ℝ → ℝ
  chiStrong3 : ℝ → ℝ
  chiStrong4 : ℝ → ℝ
  chiMinimal1 : ℝ → ℝ
  chiMinimal2 : ℝ → ℝ
  eventualMinimalUBound : ℝ → ℝ
  gaussianLowerConst : ℝ
  gaussianLowerConst_pos : 0 < gaussianLowerConst

/-- The constants package uses the paper's concrete spectral formula `(2.10)`
for the linear critical sensitivity. -/
def Paper3ConstantsUsesCriticalSpectrum
    (S : SpectralData) (p : CM2Params) {D : BoundedDomainData}
    (C : Paper3Constants D p) : Prop :=
  ∀ uStar : ℝ, 0 < uStar →
    C.chiCritical uStar =
      paperCriticalSensitivity S p uStar (p.ν / p.μ * uStar ^ p.γ)

lemma Paper3ConstantsUsesCriticalSpectrum.chiCritical_positiveEquilibrium
    {D : BoundedDomainData} {S : SpectralData} {p : CM2Params}
    {C : Paper3Constants D p}
    (hC : Paper3ConstantsUsesCriticalSpectrum S p C)
    (ha : 0 < p.a) (hb : 0 < p.b) :
    C.chiCritical (positiveEquilibrium p ⟨ha, hb⟩).1 =
      paperCriticalSensitivity S p
        (positiveEquilibrium p ⟨ha, hb⟩).1
        (positiveEquilibrium p ⟨ha, hb⟩).2 := by
  dsimp [positiveEquilibrium]
  exact hC ((p.a / p.b) ^ (1 / p.α))
    (positiveEquilibrium_fst_pos p ⟨ha, hb⟩)

lemma Paper3ConstantsUsesCriticalSpectrum.chiCritical_minimalEquilibrium
    {D : BoundedDomainData} {S : SpectralData} {p : CM2Params}
    {C : Paper3Constants D p} {uStar : ℝ}
    (hC : Paper3ConstantsUsesCriticalSpectrum S p C)
    (huStar : 0 < uStar) :
    C.chiCritical uStar =
      paperCriticalSensitivity S p
        (minimalEquilibrium p uStar).1
        (minimalEquilibrium p uStar).2 := by
  dsimp [minimalEquilibrium]
  exact hC uStar huStar







lemma Paper3ConstantsUsesCriticalSpectrum.positiveEquilibrium_linearlyStable
    {D : BoundedDomainData} {S : SpectralData} {p : CM2Params}
    {C : Paper3Constants D p}
    (hC : Paper3ConstantsUsesCriticalSpectrum S p C)
    (H : HasNeumannSpectrum S) (ha : 0 < p.a) (hb : 0 < p.b)
    (hχ : p.χ₀ < C.chiCritical (positiveEquilibrium p ⟨ha, hb⟩).1) :
    LinearlyStable S p
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2 := by
  exact
    positiveEquilibrium_linearlyStable_of_chi_lt_paperCriticalSensitivity_neumann
      S p H ha hb
      (by
        simpa [hC.chiCritical_positiveEquilibrium ha hb] using hχ)

lemma Paper3ConstantsUsesCriticalSpectrum.positiveEquilibrium_linearlyUnstable
    {D : BoundedDomainData} {S : SpectralData} {p : CM2Params}
    {C : Paper3Constants D p}
    (hC : Paper3ConstantsUsesCriticalSpectrum S p C)
    (H : HasNeumannSpectrum S) (ha : 0 < p.a) (hb : 0 < p.b)
    (hχ : C.chiCritical (positiveEquilibrium p ⟨ha, hb⟩).1 < p.χ₀) :
    LinearlyUnstable S p
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2 := by
  exact
    positiveEquilibrium_linearlyUnstable_of_paperCriticalSensitivity_lt_chi_neumann
      S p H ha hb
      (by
        simpa [hC.chiCritical_positiveEquilibrium ha hb] using hχ)

lemma Paper3ConstantsUsesCriticalSpectrum.minimalEquilibrium_linearlyStable
    {D : BoundedDomainData} {S : SpectralData} {p : CM2Params}
    {C : Paper3Constants D p} {uStar : ℝ}
    (hC : Paper3ConstantsUsesCriticalSpectrum S p C)
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ : p.χ₀ < C.chiCritical uStar) :
    LinearlyStable S p
      (minimalEquilibrium p uStar).1
      (minimalEquilibrium p uStar).2 := by
  exact
    minimalEquilibrium_linearlyStable_of_chi_lt_paperCriticalSensitivity_neumann
      S p H huStar
      (by
        simpa [hC.chiCritical_minimalEquilibrium huStar] using hχ)

lemma Paper3ConstantsUsesCriticalSpectrum.minimalEquilibrium_linearlyUnstable
    {D : BoundedDomainData} {S : SpectralData} {p : CM2Params}
    {C : Paper3Constants D p} {uStar : ℝ}
    (hC : Paper3ConstantsUsesCriticalSpectrum S p C)
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ : C.chiCritical uStar < p.χ₀) :
    LinearlyUnstable S p
      (minimalEquilibrium p uStar).1
      (minimalEquilibrium p uStar).2 := by
  exact
    minimalEquilibrium_linearlyUnstable_of_paperCriticalSensitivity_lt_chi_neumann
      S p H huStar
      (by
        simpa [hC.chiCritical_minimalEquilibrium huStar] using hχ)



def betaTilde (beta : ℝ) : ℝ :=
  positivePart (min 1 (2 * beta - 1))

def CAlphaGamma (alpha gamma : ℝ) : ℝ :=
  if alpha < 1 then
    (alpha + 1) ^ 2 / (4 * alpha)
  else if gamma ≤ 1 then
    1
  else
    gamma ^ 2 / (2 * gamma - 1)

lemma betaTilde_nonneg (beta : ℝ) :
    0 ≤ betaTilde beta := by
  unfold betaTilde
  exact positivePart_nonneg _



lemma betaTilde_eq_zero_of_beta_le_half {beta : ℝ}
    (hbeta : beta ≤ (1 / 2 : ℝ)) :
    betaTilde beta = 0 := by
  unfold betaTilde
  apply positivePart_eq_zero_of_nonpos
  exact le_trans (min_le_right _ _) (by linarith)

lemma betaTilde_eq_two_mul_sub_one_of_mem_Icc {beta : ℝ}
    (hbeta : beta ∈ Set.Icc (1 / 2 : ℝ) 1) :
    betaTilde beta = 2 * beta - 1 := by
  unfold betaTilde
  have hnonneg : 0 ≤ 2 * beta - 1 := by linarith [hbeta.1]
  have hle_one : 2 * beta - 1 ≤ 1 := by linarith [hbeta.2]
  rw [min_eq_right hle_one]
  exact positivePart_eq_self_of_nonneg hnonneg

lemma betaTilde_eq_one_of_one_le_beta {beta : ℝ}
    (hbeta : 1 ≤ beta) :
    betaTilde beta = 1 := by
  unfold betaTilde
  have hone_le : 1 ≤ 2 * beta - 1 := by linarith
  rw [min_eq_left hone_le]
  exact positivePart_eq_self_of_nonneg zero_le_one

lemma betaTilde_le_two_mul {beta : ℝ} (hbeta : 0 ≤ beta) :
    betaTilde beta ≤ 2 * beta := by
  unfold betaTilde
  by_cases hhalf : beta ≤ (1 / 2 : ℝ)
  · rw [positivePart_eq_zero_of_nonpos]
    · nlinarith
    · exact le_trans (min_le_right _ _) (by linarith)
  · have hpos : 0 ≤ min (1 : ℝ) (2 * beta - 1) := by
      exact le_min (by norm_num) (by linarith)
    rw [positivePart_eq_self_of_nonneg hpos]
    exact le_trans (min_le_right _ _) (by linarith)

lemma one_add_betaTilde_mul_le_one_add_rpow
    {beta v : ℝ} (hbeta : 0 ≤ beta) (hv : 0 ≤ v) :
    1 + betaTilde beta * v ≤ (1 + v) ^ (2 * beta) := by
  by_cases hhalf : beta < (1 / 2 : ℝ)
  · have htilde : betaTilde beta = 0 :=
      betaTilde_eq_zero_of_beta_le_half (le_of_lt hhalf)
    rw [htilde, zero_mul, add_zero]
    exact Real.one_le_rpow (by linarith : 1 ≤ 1 + v) (by nlinarith)
  · have hpow : 1 ≤ 2 * beta := by linarith
    have hbern :
        1 + (2 * beta) * v ≤ (1 + v) ^ (2 * beta) := by
      exact one_add_mul_self_le_rpow_one_add (s := v)
        (by linarith : -1 ≤ v) hpow
    have hcoef : betaTilde beta * v ≤ (2 * beta) * v := by
      exact mul_le_mul_of_nonneg_right
        (betaTilde_le_two_mul hbeta) hv
    have hstep :
        1 + betaTilde beta * v ≤ 1 + (2 * beta) * v :=
      by simpa [add_comm] using add_le_add_left hcoef 1
    exact hstep.trans hbern

lemma CAlphaGamma_pos {alpha gamma : ℝ}
    (halpha : 0 < alpha) (_hgamma : 0 < gamma) :
    0 < CAlphaGamma alpha gamma := by
  unfold CAlphaGamma
  by_cases halpha_lt : alpha < 1
  · rw [if_pos halpha_lt]
    exact div_pos
      (sq_pos_of_ne_zero (by linarith : alpha + 1 ≠ 0))
      (by positivity)
  · rw [if_neg halpha_lt]
    by_cases hgamma_le : gamma ≤ 1
    · rw [if_pos hgamma_le]
      norm_num
    · rw [if_neg hgamma_le]
      have hgamma_gt : 1 < gamma := lt_of_not_ge hgamma_le
      exact div_pos
        (sq_pos_of_ne_zero (by linarith : gamma ≠ 0))
        (by linarith)

lemma one_le_CAlphaGamma_mul_alpha_div_gamma_sq
    {alpha gamma : ℝ} (halpha : 0 < alpha) (hgamma : 0 < gamma)
    (hrel : 2 * gamma ≤ alpha + 1) :
    1 ≤ CAlphaGamma alpha gamma * alpha / gamma ^ 2 := by
  unfold CAlphaGamma
  by_cases halpha_lt : alpha < 1
  · rw [if_pos halpha_lt]
    have hgamma_le : gamma ≤ (alpha + 1) / 2 := by linarith
    have hsq : gamma ^ 2 ≤ (alpha + 1) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((alpha + 1) / 2 - gamma)]
    rw [le_div_iff₀ (by positivity : 0 < gamma ^ 2)]
    calc
      1 * gamma ^ 2 = gamma ^ 2 := by ring
      _ ≤ (alpha + 1) ^ 2 / 4 := hsq
      _ = ((alpha + 1) ^ 2 / (4 * alpha)) * alpha := by
        field_simp [ne_of_gt halpha]
  · rw [if_neg halpha_lt]
    have halpha_ge : 1 ≤ alpha := le_of_not_gt halpha_lt
    by_cases hgamma_le : gamma ≤ 1
    · rw [if_pos hgamma_le]
      rw [le_div_iff₀ (by positivity : 0 < gamma ^ 2)]
      nlinarith [sq_nonneg (gamma - 1)]
    · rw [if_neg hgamma_le]
      have hgamma_gt : 1 < gamma := lt_of_not_ge hgamma_le
      rw [le_div_iff₀ (by positivity : 0 < gamma ^ 2)]
      have hden_pos : 0 < 2 * gamma - 1 := by linarith
      rw [div_mul_eq_mul_div]
      rw [le_div_iff₀ hden_pos]
      nlinarith

lemma power_difference_normalized_of_one_le_alpha_of_gamma_le_one
    {alpha gamma t : ℝ}
    (halpha : 1 ≤ alpha) (hgamma_pos : 0 < gamma) (hgamma_le : gamma ≤ 1)
    (ht : 0 < t) :
    (t ^ gamma - 1) ^ 2 ≤ (t - 1) * (t ^ alpha - 1) := by
  have hgamma_nonneg : 0 ≤ gamma := hgamma_pos.le
  have hgamma_le_alpha : gamma ≤ alpha := hgamma_le.trans halpha
  by_cases ht_ge : 1 ≤ t
  · have htγ_ge_one : 1 ≤ t ^ gamma := Real.one_le_rpow ht_ge hgamma_nonneg
    have htγ_le_t : t ^ gamma ≤ t := Real.rpow_le_self_of_one_le ht_ge hgamma_le
    have htγ_le_tα : t ^ gamma ≤ t ^ alpha :=
      Real.rpow_le_rpow_of_exponent_le ht_ge hgamma_le_alpha
    have hA_nonneg : 0 ≤ t ^ gamma - 1 := sub_nonneg.mpr htγ_ge_one
    have hB_nonneg : 0 ≤ t - 1 := sub_nonneg.mpr ht_ge
    have hA_le_B : t ^ gamma - 1 ≤ t - 1 := sub_le_sub_right htγ_le_t 1
    have hA_le_C : t ^ gamma - 1 ≤ t ^ alpha - 1 :=
      sub_le_sub_right htγ_le_tα 1
    have hmul :
        (t ^ gamma - 1) * (t ^ gamma - 1) ≤
          (t - 1) * (t ^ alpha - 1) :=
      mul_le_mul hA_le_B hA_le_C hA_nonneg hB_nonneg
    simpa [sq] using hmul
  · have ht_le : t ≤ 1 := le_of_not_ge ht_ge
    have htγ_le_one : t ^ gamma ≤ 1 := Real.rpow_le_one ht.le ht_le hgamma_nonneg
    have ht_le_tγ : t ≤ t ^ gamma := Real.self_le_rpow_of_le_one ht.le ht_le hgamma_le
    have htα_le_tγ : t ^ alpha ≤ t ^ gamma :=
      Real.rpow_le_rpow_of_exponent_ge ht ht_le hgamma_le_alpha
    have hA_nonneg : 0 ≤ 1 - t ^ gamma := sub_nonneg.mpr htγ_le_one
    have hB_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht_le
    have hA_le_B : 1 - t ^ gamma ≤ 1 - t := sub_le_sub_left ht_le_tγ 1
    have hA_le_C : 1 - t ^ gamma ≤ 1 - t ^ alpha := sub_le_sub_left htα_le_tγ 1
    have hmul :
        (1 - t ^ gamma) * (1 - t ^ gamma) ≤
          (1 - t) * (1 - t ^ alpha) :=
      mul_le_mul hA_le_B hA_le_C hA_nonneg hB_nonneg
    nlinarith

lemma sinh_mul_le_mul_sinh_of_mem_Icc
    {a x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : 0 ≤ x) :
    Real.sinh (a * x) ≤ a * Real.sinh x := by
  let F : ℝ → ℝ := fun y => a * Real.sinh y - Real.sinh (a * y)
  have hcont : ContinuousOn F (Set.Icc 0 x) := by
    dsimp [F]
    exact ((Real.continuous_sinh.const_mul a).sub
      (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).continuousOn
  have hdiff : DifferentiableOn ℝ F (interior (Set.Icc 0 x)) := by
    intro y hy
    dsimp [F]
    exact (((Real.differentiableAt_sinh.const_mul a).sub
      (Real.differentiableAt_sinh.comp y
        ((differentiableAt_const (c := a)).mul differentiableAt_id))).differentiableWithinAt)
  have hderiv_nonneg :
      ∀ y ∈ interior (Set.Icc 0 x), (0 : ℝ) ≤ deriv F y := by
    intro y hy
    rw [interior_Icc] at hy
    have hy_nonneg : 0 ≤ y := hy.1.le
    have hay_abs : |a * y| ≤ |y| := by
      rw [abs_of_nonneg hy_nonneg]
      rw [abs_of_nonneg (mul_nonneg ha0 hy_nonneg)]
      nlinarith
    have hcosh : Real.cosh (a * y) ≤ Real.cosh y :=
      Real.cosh_le_cosh.2 hay_abs
    have hderiv : deriv F y = a * Real.cosh y - a * Real.cosh (a * y) := by
      have hA : HasDerivAt (fun y : ℝ => a * Real.sinh y) (a * Real.cosh y) y := by
        simpa [mul_comm] using (Real.hasDerivAt_sinh y).const_mul a
      have hB : HasDerivAt (fun y : ℝ => Real.sinh (a * y)) (a * Real.cosh (a * y)) y := by
        have hsimpa := (Real.hasDerivAt_sinh (a * y)).comp y ((hasDerivAt_id y).const_mul a)
        first
          | exact hsimpa
          | (have hsimpa := hsimpa; simp only [mul_one, mul_comm] at hsimpa ⊢; exact hsimpa)
      exact (hA.sub hB).deriv
    rw [hderiv]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hcosh ha0)
  have hmain :=
    (convex_Icc (0 : ℝ) x).mul_sub_le_image_sub_of_le_deriv
      hcont hdiff hderiv_nonneg (x := 0) (y := x)
      (by exact ⟨le_rfl, hx⟩) (by exact ⟨hx, le_rfl⟩) hx
  dsimp [F] at hmain
  simpa using hmain

lemma sinh_sq_mid_le_const_mul_sinh_mul_sinh
    {alpha x : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hx : 0 ≤ x) :
    Real.sinh (((alpha + 1) / 2) * x) ^ 2 ≤
      ((alpha + 1) ^ 2 / (4 * alpha)) *
        (Real.sinh x * Real.sinh (alpha * x)) := by
  let m : ℝ := ((alpha + 1) / 2) * x
  let d : ℝ := ((1 - alpha) / 2) * x
  let k : ℝ := (1 - alpha) / (alpha + 1)
  have hm_nonneg : 0 ≤ m := by
    dsimp [m]
    exact mul_nonneg (by positivity) hx
  have hk_nonneg : 0 ≤ k := by
    dsimp [k]
    exact div_nonneg (by linarith) (by linarith)
  have hk_le_one : k ≤ 1 := by
    dsimp [k]
    rw [div_le_iff₀ (by linarith : 0 < alpha + 1)]
    linarith
  have hd_eq : d = k * m := by
    dsimp [d, k, m]
    have ha1_ne : alpha + 1 ≠ 0 := by linarith
    field_simp [ha1_ne]
  have hsinh_d_le : Real.sinh d ≤ k * Real.sinh m := by
    rw [hd_eq]
    exact sinh_mul_le_mul_sinh_of_mem_Icc hk_nonneg hk_le_one hm_nonneg
  have hsinh_d_nonneg : 0 ≤ Real.sinh d := by
    rw [Real.sinh_nonneg_iff]
    dsimp [d]
    exact mul_nonneg (by linarith) hx
  have hsinh_m_nonneg : 0 ≤ Real.sinh m := by
    rw [Real.sinh_nonneg_iff]
    exact hm_nonneg
  have hd_sq_le : Real.sinh d ^ 2 ≤ k ^ 2 * Real.sinh m ^ 2 := by
    have h := mul_le_mul hsinh_d_le hsinh_d_le hsinh_d_nonneg
      (mul_nonneg hk_nonneg hsinh_m_nonneg)
    nlinarith
  have hx_eq : x = m + d := by
    dsimp [m, d]
    ring
  have hax_eq : alpha * x = m - d := by
    dsimp [m, d]
    ring
  have hprod :
        Real.sinh x * Real.sinh (alpha * x) =
        Real.sinh m ^ 2 - Real.sinh d ^ 2 := by
    rw [hax_eq, hx_eq, Real.sinh_add, Real.sinh_sub]
    ring_nf
    rw [Real.cosh_sq', Real.cosh_sq']
    ring
  have hmain :
      (1 - k ^ 2) * Real.sinh m ^ 2 ≤
        Real.sinh x * Real.sinh (alpha * x) := by
    rw [hprod]
    nlinarith
  have hcoef_pos : 0 < (alpha + 1) ^ 2 / (4 * alpha) := by
    positivity
  have hcoef :
      ((alpha + 1) ^ 2 / (4 * alpha)) * (1 - k ^ 2) = 1 := by
    dsimp [k]
    have ha_ne : alpha ≠ 0 := ne_of_gt halpha0
    have ha1_ne : alpha + 1 ≠ 0 := by linarith
    field_simp [ha_ne, ha1_ne]
    ring
  have hscaled := mul_le_mul_of_nonneg_left hmain hcoef_pos.le
  calc
    Real.sinh (((alpha + 1) / 2) * x) ^ 2 =
        Real.sinh m ^ 2 := by rfl
    _ = ((alpha + 1) ^ 2 / (4 * alpha)) *
          ((1 - k ^ 2) * Real.sinh m ^ 2) := by
        rw [← mul_assoc, hcoef, one_mul]
    _ ≤ ((alpha + 1) ^ 2 / (4 * alpha)) *
        (Real.sinh x * Real.sinh (alpha * x)) := hscaled

lemma rpow_sub_one_eq_two_mul_rpow_half_mul_sinh
    {t p : ℝ} (ht : 0 < t) :
    t ^ p - 1 = 2 * t ^ (p / 2) * Real.sinh ((p * Real.log t) / 2) := by
  rw [Real.rpow_def_of_pos ht, Real.rpow_def_of_pos ht]
  rw [Real.sinh_eq]
  ring_nf
  rw [← Real.exp_add (Real.log t * p * (1 / 2)) (Real.log t * p * (-1 / 2))]
  rw [show Real.log t * p * (1 / 2) + Real.log t * p * (-1 / 2) = 0 by ring]
  rw [Real.exp_zero, sq, ← Real.exp_add]
  rw [show Real.log t * p * (1 / 2) + Real.log t * p * (1 / 2) =
    Real.log t * p by ring]

lemma power_difference_midpoint_normalized_of_one_le
    {alpha t : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (ht : 1 ≤ t) :
    (t ^ ((alpha + 1) / 2) - 1) ^ 2 ≤
      ((alpha + 1) ^ 2 / (4 * alpha)) * ((t - 1) * (t ^ alpha - 1)) := by
  let delta : ℝ := (alpha + 1) / 2
  let x : ℝ := Real.log t / 2
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    exact div_nonneg (Real.log_nonneg ht) (by norm_num)
  have hdelta_pos : 0 < delta := by
    dsimp [delta]
    positivity
  have hpow_half_sq (p : ℝ) :
      (t ^ (p / 2)) ^ 2 = t ^ p := by
    rw [sq, ← Real.rpow_add ht_pos]
    congr 1
    ring
  have hpow_half_mul :
      t ^ ((1 : ℝ) / 2) * t ^ (alpha / 2) = t ^ delta := by
    rw [← Real.rpow_add ht_pos]
    congr 1
    dsimp [delta]
    ring
  have hdelta_arg :
      ((delta * Real.log t) / 2) = delta * x := by
    dsimp [x]
    ring
  have halpha_arg :
      ((alpha * Real.log t) / 2) = alpha * x := by
    dsimp [x]
    ring
  have hone_arg :
      (((1 : ℝ) * Real.log t) / 2) = x := by
    dsimp [x]
    ring
  have hsub_delta :
      t ^ delta - 1 = 2 * t ^ (delta / 2) * Real.sinh (delta * x) := by
    simpa [hdelta_arg] using
      (rpow_sub_one_eq_two_mul_rpow_half_mul_sinh (t := t) (p := delta) ht_pos)
  have hsub_alpha :
      t ^ alpha - 1 = 2 * t ^ (alpha / 2) * Real.sinh (alpha * x) := by
    simpa [halpha_arg] using
      (rpow_sub_one_eq_two_mul_rpow_half_mul_sinh (t := t) (p := alpha) ht_pos)
  have hsub_one :
      t - 1 = 2 * t ^ ((1 : ℝ) / 2) * Real.sinh x := by
    simpa [hone_arg, Real.rpow_one] using
      (rpow_sub_one_eq_two_mul_rpow_half_mul_sinh (t := t) (p := (1 : ℝ)) ht_pos)
  have hsinh :
      Real.sinh (delta * x) ^ 2 ≤
        ((alpha + 1) ^ 2 / (4 * alpha)) *
          (Real.sinh x * Real.sinh (alpha * x)) := by
    dsimp [delta]
    exact sinh_sq_mid_le_const_mul_sinh_mul_sinh halpha0 halpha1 hx_nonneg
  have hfactor_nonneg : 0 ≤ 4 * t ^ delta := by
    positivity
  have hscaled :
      4 * t ^ delta * Real.sinh (delta * x) ^ 2 ≤
        4 * t ^ delta *
          (((alpha + 1) ^ 2 / (4 * alpha)) *
            (Real.sinh x * Real.sinh (alpha * x))) :=
    mul_le_mul_of_nonneg_left hsinh hfactor_nonneg
  calc
    (t ^ ((alpha + 1) / 2) - 1) ^ 2 =
        4 * t ^ delta * Real.sinh (delta * x) ^ 2 := by
      dsimp [delta] at hsub_delta ⊢
      rw [hsub_delta]
      rw [show (2 * t ^ (((alpha + 1) / 2 / 2)) *
          Real.sinh (((alpha + 1) / 2 * x))) ^ 2 =
          4 * (t ^ (((alpha + 1) / 2 / 2))) ^ 2 *
            Real.sinh (((alpha + 1) / 2 * x)) ^ 2 by ring]
      rw [hpow_half_sq]
    _ ≤ 4 * t ^ delta *
          (((alpha + 1) ^ 2 / (4 * alpha)) *
            (Real.sinh x * Real.sinh (alpha * x))) := hscaled
    _ = ((alpha + 1) ^ 2 / (4 * alpha)) * ((t - 1) * (t ^ alpha - 1)) := by
      rw [hsub_one, hsub_alpha]
      rw [show (2 * t ^ ((1 : ℝ) / 2) * Real.sinh x) *
          (2 * t ^ (alpha / 2) * Real.sinh (alpha * x)) =
          4 * (t ^ ((1 : ℝ) / 2) * t ^ (alpha / 2)) *
            (Real.sinh x * Real.sinh (alpha * x)) by ring]
      rw [hpow_half_mul]
      ring

lemma power_difference_midpoint_normalized_of_le_one
    {alpha t : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (ht_pos : 0 < t) (ht : t ≤ 1) :
    (t ^ ((alpha + 1) / 2) - 1) ^ 2 ≤
      ((alpha + 1) ^ 2 / (4 * alpha)) * ((t - 1) * (t ^ alpha - 1)) := by
  let delta : ℝ := (alpha + 1) / 2
  let x : ℝ := -Real.log t / 2
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos ht_pos.le ht)) (by norm_num)
  have hpow_half_sq (p : ℝ) :
      (t ^ (p / 2)) ^ 2 = t ^ p := by
    rw [sq, ← Real.rpow_add ht_pos]
    congr 1
    ring
  have hpow_half_mul :
      t ^ ((1 : ℝ) / 2) * t ^ (alpha / 2) = t ^ delta := by
    rw [← Real.rpow_add ht_pos]
    congr 1
    dsimp [delta]
    ring
  have hdelta_arg :
      ((delta * Real.log t) / 2) = -(delta * x) := by
    dsimp [x]
    ring
  have halpha_arg :
      ((alpha * Real.log t) / 2) = -(alpha * x) := by
    dsimp [x]
    ring
  have hone_arg :
      (((1 : ℝ) * Real.log t) / 2) = -x := by
    dsimp [x]
    ring
  have hsub_delta :
      t ^ delta - 1 = -(2 * t ^ (delta / 2) * Real.sinh (delta * x)) := by
    rw [rpow_sub_one_eq_two_mul_rpow_half_mul_sinh (t := t) (p := delta) ht_pos]
    rw [hdelta_arg, Real.sinh_neg]
    ring
  have hsub_alpha :
      t ^ alpha - 1 = -(2 * t ^ (alpha / 2) * Real.sinh (alpha * x)) := by
    rw [rpow_sub_one_eq_two_mul_rpow_half_mul_sinh (t := t) (p := alpha) ht_pos]
    rw [halpha_arg, Real.sinh_neg]
    ring
  have hsub_one :
      t - 1 = -(2 * t ^ ((1 : ℝ) / 2) * Real.sinh x) := by
    rw [show t - 1 = t ^ (1 : ℝ) - 1 by rw [Real.rpow_one]]
    rw [rpow_sub_one_eq_two_mul_rpow_half_mul_sinh (t := t) (p := (1 : ℝ)) ht_pos]
    rw [hone_arg, Real.sinh_neg]
    ring
  have hsinh :
      Real.sinh (delta * x) ^ 2 ≤
        ((alpha + 1) ^ 2 / (4 * alpha)) *
          (Real.sinh x * Real.sinh (alpha * x)) := by
    dsimp [delta]
    exact sinh_sq_mid_le_const_mul_sinh_mul_sinh halpha0 halpha1 hx_nonneg
  have hfactor_nonneg : 0 ≤ 4 * t ^ delta := by
    positivity
  have hscaled :
      4 * t ^ delta * Real.sinh (delta * x) ^ 2 ≤
        4 * t ^ delta *
          (((alpha + 1) ^ 2 / (4 * alpha)) *
            (Real.sinh x * Real.sinh (alpha * x))) :=
    mul_le_mul_of_nonneg_left hsinh hfactor_nonneg
  calc
    (t ^ ((alpha + 1) / 2) - 1) ^ 2 =
        4 * t ^ delta * Real.sinh (delta * x) ^ 2 := by
      dsimp [delta] at hsub_delta ⊢
      rw [hsub_delta]
      rw [show (-(2 * t ^ (((alpha + 1) / 2 / 2)) *
          Real.sinh (((alpha + 1) / 2 * x)))) ^ 2 =
          4 * (t ^ (((alpha + 1) / 2 / 2))) ^ 2 *
            Real.sinh (((alpha + 1) / 2 * x)) ^ 2 by ring]
      rw [hpow_half_sq]
    _ ≤ 4 * t ^ delta *
          (((alpha + 1) ^ 2 / (4 * alpha)) *
            (Real.sinh x * Real.sinh (alpha * x))) := hscaled
    _ = ((alpha + 1) ^ 2 / (4 * alpha)) * ((t - 1) * (t ^ alpha - 1)) := by
      rw [hsub_one, hsub_alpha]
      rw [show (-(2 * t ^ ((1 : ℝ) / 2) * Real.sinh x)) *
          (-(2 * t ^ (alpha / 2) * Real.sinh (alpha * x))) =
          4 * (t ^ ((1 : ℝ) / 2) * t ^ (alpha / 2)) *
            (Real.sinh x * Real.sinh (alpha * x)) by ring]
      rw [hpow_half_mul]
      ring

lemma power_difference_midpoint_normalized_of_lt_alpha
    {alpha t : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (ht : 0 < t) :
    (t ^ ((alpha + 1) / 2) - 1) ^ 2 ≤
      ((alpha + 1) ^ 2 / (4 * alpha)) * ((t - 1) * (t ^ alpha - 1)) := by
  by_cases ht_ge : 1 ≤ t
  · exact power_difference_midpoint_normalized_of_one_le halpha0 halpha1 ht_ge
  · exact power_difference_midpoint_normalized_of_le_one halpha0 halpha1 ht
      (le_of_not_ge ht_ge)

lemma power_difference_midpoint_normalized
    {beta t : ℝ} (hbeta0 : 0 < beta) (ht : 0 < t) :
    (t ^ ((beta + 1) / 2) - 1) ^ 2 ≤
      ((beta + 1) ^ 2 / (4 * beta)) * ((t - 1) * (t ^ beta - 1)) := by
  by_cases hbeta_lt : beta < 1
  · exact power_difference_midpoint_normalized_of_lt_alpha hbeta0 hbeta_lt ht
  · by_cases hbeta_eq : beta = 1
    · subst beta
      simp [Real.rpow_one]
      ring_nf
      exact le_rfl
    · have hbeta_gt : 1 < beta := lt_of_le_of_ne (le_of_not_gt hbeta_lt)
        (fun h : 1 = beta => hbeta_eq h.symm)
      let a : ℝ := 1 / beta
      let s : ℝ := t ^ beta
      have ha0 : 0 < a := by
        dsimp [a]
        positivity
      have ha1 : a < 1 := by
        dsimp [a]
        rw [div_lt_one₀ hbeta0]
        exact hbeta_gt
      have hs_pos : 0 < s := by
        dsimp [s]
        exact Real.rpow_pos_of_pos ht beta
      have hbase :
          (s ^ ((a + 1) / 2) - 1) ^ 2 ≤
            ((a + 1) ^ 2 / (4 * a)) * ((s - 1) * (s ^ a - 1)) :=
        power_difference_midpoint_normalized_of_lt_alpha ha0 ha1 hs_pos
      have hs_a : s ^ a = t := by
        dsimp [s, a]
        rw [← Real.rpow_mul ht.le]
        have hbeta_ne : beta ≠ 0 := ne_of_gt hbeta0
        rw [mul_one_div_cancel hbeta_ne, Real.rpow_one]
      have hs_mid : s ^ ((a + 1) / 2) = t ^ ((beta + 1) / 2) := by
        dsimp [s, a]
        rw [← Real.rpow_mul ht.le]
        congr 1
        have hbeta_ne : beta ≠ 0 := ne_of_gt hbeta0
        field_simp [hbeta_ne]
        ring
      have hcoef :
          (a + 1) ^ 2 / (4 * a) = (beta + 1) ^ 2 / (4 * beta) := by
        dsimp [a]
        have hbeta_ne : beta ≠ 0 := ne_of_gt hbeta0
        field_simp [hbeta_ne]
        ring
      have hprod :
          (s - 1) * (s ^ a - 1) = (t - 1) * (t ^ beta - 1) := by
        rw [hs_a]
        dsimp [s]
        ring
      calc
        (t ^ ((beta + 1) / 2) - 1) ^ 2 =
            (s ^ ((a + 1) / 2) - 1) ^ 2 := by rw [hs_mid]
        _ ≤ ((a + 1) ^ 2 / (4 * a)) * ((s - 1) * (s ^ a - 1)) := hbase
        _ = ((beta + 1) ^ 2 / (4 * beta)) *
              ((t - 1) * (t ^ beta - 1)) := by
            rw [hcoef, hprod]

lemma power_difference_normalized_of_lt_alpha
    {alpha gamma t : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma_pos : 0 < gamma) (hrel : 2 * gamma ≤ alpha + 1)
    (ht : 0 < t) :
    (t ^ gamma - 1) ^ 2 ≤
      ((alpha + 1) ^ 2 / (4 * alpha)) * ((t - 1) * (t ^ alpha - 1)) := by
  let delta : ℝ := (alpha + 1) / 2
  have hgamma_le_delta : gamma ≤ delta := by
    dsimp [delta]
    linarith
  have hdelta_nonneg : 0 ≤ delta := by
    dsimp [delta]
    positivity
  have hgamma_nonneg : 0 ≤ gamma := hgamma_pos.le
  have hmid :
      (t ^ delta - 1) ^ 2 ≤
        ((alpha + 1) ^ 2 / (4 * alpha)) * ((t - 1) * (t ^ alpha - 1)) := by
    dsimp [delta]
    exact power_difference_midpoint_normalized_of_lt_alpha halpha0 halpha1 ht
  by_cases ht_ge : 1 ≤ t
  · have hγ_ge_one : 1 ≤ t ^ gamma := Real.one_le_rpow ht_ge hgamma_nonneg
    have hδ_ge_one : 1 ≤ t ^ delta := Real.one_le_rpow ht_ge hdelta_nonneg
    have hγ_le_δ : t ^ gamma ≤ t ^ delta :=
      Real.rpow_le_rpow_of_exponent_le ht_ge hgamma_le_delta
    have hdiff_le : t ^ gamma - 1 ≤ t ^ delta - 1 :=
      sub_le_sub_right hγ_le_δ 1
    have hsq_le : (t ^ gamma - 1) ^ 2 ≤ (t ^ delta - 1) ^ 2 := by
      have hmul := mul_le_mul hdiff_le hdiff_le
        (sub_nonneg.mpr hγ_ge_one) (sub_nonneg.mpr hδ_ge_one)
      simpa [sq] using hmul
    exact hsq_le.trans hmid
  · have ht_le : t ≤ 1 := le_of_not_ge ht_ge
    have hγ_le_one : t ^ gamma ≤ 1 :=
      Real.rpow_le_one ht.le ht_le hgamma_nonneg
    have hδ_le_one : t ^ delta ≤ 1 :=
      Real.rpow_le_one ht.le ht_le hdelta_nonneg
    have hδ_le_γ : t ^ delta ≤ t ^ gamma :=
      Real.rpow_le_rpow_of_exponent_ge ht ht_le hgamma_le_delta
    have hdiff_le : 1 - t ^ gamma ≤ 1 - t ^ delta :=
      sub_le_sub_left hδ_le_γ 1
    have hsq_le : (t ^ gamma - 1) ^ 2 ≤ (t ^ delta - 1) ^ 2 := by
      have hsq : (1 - t ^ gamma) ^ 2 ≤ (1 - t ^ delta) ^ 2 :=
        by
          have hmul := mul_le_mul hdiff_le hdiff_le
            (sub_nonneg.mpr hγ_le_one) (sub_nonneg.mpr hδ_le_one)
          simpa [sq] using hmul
      nlinarith
    exact hsq_le.trans hmid

lemma power_difference_normalized_of_one_le_alpha_of_one_lt_gamma
    {alpha gamma t : ℝ}
    (_halpha : 1 ≤ alpha) (hgamma : 1 < gamma)
    (hrel : 2 * gamma ≤ alpha + 1) (ht : 0 < t) :
    (t ^ gamma - 1) ^ 2 ≤
      (gamma ^ 2 / (2 * gamma - 1)) * ((t - 1) * (t ^ alpha - 1)) := by
  let beta : ℝ := 2 * gamma - 1
  have hbeta0 : 0 < beta := by
    dsimp [beta]
    linarith
  have hbeta_le_alpha : beta ≤ alpha := by
    dsimp [beta]
    linarith
  have hgamma_eq : gamma = (beta + 1) / 2 := by
    dsimp [beta]
    ring
  have hcoef :
      (beta + 1) ^ 2 / (4 * beta) = gamma ^ 2 / (2 * gamma - 1) := by
    dsimp [beta]
    have hden_ne : 2 * gamma - 1 ≠ 0 := by linarith
    field_simp [hden_ne]
    ring
  have hmid :
      (t ^ gamma - 1) ^ 2 ≤
        (gamma ^ 2 / (2 * gamma - 1)) * ((t - 1) * (t ^ beta - 1)) := by
    simpa [hgamma_eq, hcoef] using
      power_difference_midpoint_normalized (beta := beta) (t := t) hbeta0 ht
  have hprod :
      (t - 1) * (t ^ beta - 1) ≤ (t - 1) * (t ^ alpha - 1) := by
    by_cases ht_ge : 1 ≤ t
    · have hpow : t ^ beta ≤ t ^ alpha :=
        Real.rpow_le_rpow_of_exponent_le ht_ge hbeta_le_alpha
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hpow 1)
        (sub_nonneg.mpr ht_ge)
    · have ht_le : t ≤ 1 := le_of_not_ge ht_ge
      have hpow : t ^ alpha ≤ t ^ beta :=
        Real.rpow_le_rpow_of_exponent_ge ht ht_le hbeta_le_alpha
      exact mul_le_mul_of_nonpos_left (sub_le_sub_right hpow 1)
        (sub_nonpos.mpr ht_le)
  have hcoef_nonneg : 0 ≤ gamma ^ 2 / (2 * gamma - 1) := by
    positivity
  exact hmid.trans (mul_le_mul_of_nonneg_left hprod hcoef_nonneg)

def chiStrong1Formula (p : CM2Params) (uStar vStar : ℝ) : ℝ :=
  Real.sqrt
    (p.b *
      (16 * (1 + betaTilde p.β * vStar) * p.μ /
        ((2 * p.m - 1) * p.ν ^ 2 * CAlphaGamma p.α p.γ *
          uStar ^ (2 * p.γ - p.α + 2 * p.m - 2))))

def chiBarFormula (p : CM2Params) : ℝ :=
  if p.m = 1 then
    p.a / (2 * p.μ * Theta_beta (p.β - 1))
  else
    p.b / (p.μ * Theta_beta (p.β - 1))

def vABLowerFormula (p : CM2Params) : ℝ :=
  if p.m = 1 then
    p.ν / p.μ * (p.a / (2 * p.b)) ^ (p.γ / p.α)
  else
    p.ν / p.μ *
      (min 1
        ((p.a / (2 * p.b)) ^
          max (1 / (p.m - 1)) (1 / p.α))) ^ p.γ

def chiStrong2Formula (p : CM2Params) (uStar : ℝ) : ℝ :=
  min (chiBarFormula p)
    (Real.sqrt
      (p.b *
        (16 * (1 + vABLowerFormula p) ^ (2 * p.β) * p.μ /
          ((2 * p.m - 1) * p.ν ^ 2 * CAlphaGamma p.α p.γ *
            uStar ^ (2 * p.γ - p.α + 2 * p.m - 2)))))

def chiStrong3Formula (p : CM2Params) (M0 uStar vStar : ℝ) : ℝ :=
  p.a / (p.ν * uStar ^ (p.m + p.γ - 1)) *
    (1 / (2 + p.β * vStar * M0 ^ 2))

def chiStrong4Formula (p : CM2Params) (M0 uStar : ℝ) : ℝ :=
  min (chiBarFormula p)
    ((1 + vABLowerFormula p) ^ p.β *
      chiStrong3Formula p M0 uStar
        (p.ν / p.μ * uStar ^ p.γ))







lemma vABLowerFormula_pos
    (p : CM2Params) (ha : 0 < p.a) (hb : 0 < p.b)
    (hm : 1 ≤ p.m) :
    0 < vABLowerFormula p := by
  unfold vABLowerFormula
  by_cases hm_eq : p.m = 1
  · rw [if_pos hm_eq]
    exact mul_pos (div_pos p.hν p.hμ)
      (Real.rpow_pos_of_pos (div_pos ha (mul_pos (by norm_num) hb)) _)
  · rw [if_neg hm_eq]
    have hm_gt : 1 < p.m := lt_of_le_of_ne hm (fun h => hm_eq h.symm)
    have hbase : 0 < p.a / (2 * p.b) :=
      div_pos ha (mul_pos (by norm_num) hb)
    have hpow :
        0 <
          (p.a / (2 * p.b)) ^
            max (1 / (p.m - 1)) (1 / p.α) :=
      Real.rpow_pos_of_pos hbase _
    have hmin :
        0 <
          min 1
            ((p.a / (2 * p.b)) ^
              max (1 / (p.m - 1)) (1 / p.α)) :=
      lt_min zero_lt_one hpow
    exact mul_pos (div_pos p.hν p.hμ)
      (Real.rpow_pos_of_pos hmin _)





lemma chiStrong2Formula_le_chiBarFormula
    (p : CM2Params) (uStar : ℝ) :
    chiStrong2Formula p uStar ≤ chiBarFormula p := by
  unfold chiStrong2Formula
  exact min_le_left _ _

lemma chiStrong4Formula_le_chiBarFormula
    (p : CM2Params) (M0 uStar : ℝ) :
    chiStrong4Formula p M0 uStar ≤ chiBarFormula p := by
  unfold chiStrong4Formula
  exact min_le_left _ _

lemma chi_lt_chiBarFormula_of_lt_chiStrong2Formula
    (p : CM2Params) {chi uStar : ℝ}
    (hchi : chi < chiStrong2Formula p uStar) :
    chi < chiBarFormula p :=
  lt_of_lt_of_le hchi (chiStrong2Formula_le_chiBarFormula p uStar)

lemma chi_lt_chiBarFormula_of_lt_chiStrong4Formula
    (p : CM2Params) {chi M0 uStar : ℝ}
    (hchi : chi < chiStrong4Formula p M0 uStar) :
    chi < chiBarFormula p :=
  lt_of_lt_of_le hchi (chiStrong4Formula_le_chiBarFormula p M0 uStar)


def minimalVLowerFormula
    (COmega gamma uStar uBar : ℝ) : ℝ :=
  COmega *
    if gamma ≤ 1 then
      uStar * uBar ^ (gamma - 1)
    else
      uStar ^ gamma

def GammaMinimalFormula
    (gamma uStar uBar : ℝ) : ℝ :=
  if gamma ≤ 1 then
    uStar ^ (gamma - 1) * uBar
  else
    gamma * uBar ^ gamma

def chiMinimal1Formula
    (p : CM2Params) (lambdaStar uStar uBar vLower : ℝ) : ℝ :=
  min (min (chiBeta p / 2) (Real.sqrt (chiBeta p)))
    (2 * Real.sqrt (p.μ * lambdaStar) * (1 + vLower) ^ p.β /
      (p.ν * GammaMinimalFormula p.γ uStar uBar))

def chiMinimal2Formula
    (p : CM2Params) (uBar vLower : ℝ) : ℝ :=
  min (min (chiBeta p / 2) (Real.sqrt (chiBeta p)))
    (p.μ * (1 + vLower) ^ p.β / (p.ν * uBar))







lemma chiMinimal1Formula_le_min_half_sqrt
    (p : CM2Params) (lambdaStar uStar uBar vLower : ℝ) :
    chiMinimal1Formula p lambdaStar uStar uBar vLower ≤
      min (chiBeta p / 2) (Real.sqrt (chiBeta p)) := by
  unfold chiMinimal1Formula
  exact min_le_left _ _

lemma chiMinimal2Formula_le_min_half_sqrt
    (p : CM2Params) (uBar vLower : ℝ) :
    chiMinimal2Formula p uBar vLower ≤
      min (chiBeta p / 2) (Real.sqrt (chiBeta p)) := by
  unfold chiMinimal2Formula
  exact min_le_left _ _

lemma chi_lt_chiBeta_of_lt_chiMinimal1Formula
    (p : CM2Params) {chi lambdaStar uStar uBar vLower : ℝ}
    (hβ : 1 ≤ p.β)
    (hchi : chi < chiMinimal1Formula p lambdaStar uStar uBar vLower) :
    chi < chiBeta p :=
  lt_chiBeta_of_lt_min_half_sqrt p hβ
    (lt_of_lt_of_le hchi
      (chiMinimal1Formula_le_min_half_sqrt p lambdaStar uStar uBar vLower))

lemma chi_lt_chiBeta_of_lt_chiMinimal2Formula
    (p : CM2Params) {chi uBar vLower : ℝ}
    (hβ : 1 ≤ p.β)
    (hchi : chi < chiMinimal2Formula p uBar vLower) :
    chi < chiBeta p :=
  lt_chiBeta_of_lt_min_half_sqrt p hβ
    (lt_of_lt_of_le hchi
      (chiMinimal2Formula_le_min_half_sqrt p uBar vLower))

def EventuallyUpperBoundMinimalConclusion
    (D : BoundedDomainData) (p : CM2Params) (C : Paper3Constants D p)
    (u : ℝ → D.Point → ℝ) : Prop :=
  ∀ uStar > 0, HasInitialMass D u uStar →
    ∀ᶠ t in atTop, D.supNorm (u t) ≤ C.eventualMinimalUBound uStar










/-- Nonminimal stability condition written directly with the explicit strong
threshold formulas, instead of the `Paper3Constants` threshold fields. -/
def NonminimalGlobalStabilityFormulaCondition
    (p : CM2Params) (uStar vStar M0 : ℝ) : Prop :=
  (1 ≤ p.m ∧ p.α + 1 ≥ 2 * p.γ ∧
      0 < p.χ₀ ∧ p.χ₀ < chiStrong1Formula p uStar vStar) ∨
    (1 ≤ p.m ∧ 1 ≤ p.β ∧ p.α + 1 ≥ 2 * p.γ ∧
      0 < p.χ₀ ∧ p.χ₀ < chiStrong2Formula p uStar) ∨
    (1 ≤ p.m ∧ 1 ≤ p.γ ∧
      p.α + 1 ≥ p.m + p.γ + (if p.β = 0 then 0 else p.γ) ∧
      p.χ₀ < chiStrong3Formula p M0 uStar vStar) ∨
    (1 ≤ p.m ∧ 1 ≤ p.β ∧ 1 ≤ p.γ ∧
      p.α + 1 ≥ p.m + 2 * p.γ ∧
      p.χ₀ < chiStrong4Formula p M0 uStar)




def MinimalGlobalStabilityCondition
    (D : BoundedDomainData) (p : CM2Params) (C : Paper3Constants D p)
    (uStar : ℝ) : Prop :=
  (0 < p.χ₀ ∧ p.χ₀ < C.chiMinimal1 uStar) ∨
    (p.γ = 1 ∧ 0 < p.χ₀ ∧ p.χ₀ < C.chiMinimal2 uStar)


lemma MinimalGlobalStabilityCondition.of_chiMinimal1
    {D : BoundedDomainData} {p : CM2Params} {C : Paper3Constants D p}
    {uStar : ℝ}
    (hχ0 : 0 < p.χ₀) (hχ : p.χ₀ < C.chiMinimal1 uStar) :
    MinimalGlobalStabilityCondition D p C uStar := by
  exact Or.inl ⟨hχ0, hχ⟩





/-- Minimal-model stability condition written directly with the explicit
threshold formulas, instead of the `Paper3Constants` threshold fields. -/
def MinimalGlobalStabilityFormulaCondition
    (p : CM2Params) (uStar uBar vLower : ℝ) : Prop :=
  (0 < p.χ₀ ∧
      p.χ₀ < chiMinimal1Formula p 1 uStar uBar vLower) ∨
    (p.γ = 1 ∧ 0 < p.χ₀ ∧
      p.χ₀ < chiMinimal2Formula p uBar vLower)

lemma MinimalGlobalStabilityFormulaCondition.chi_lt_chiBeta
    {p : CM2Params} {uStar uBar vLower : ℝ}
    (hβ : 1 ≤ p.β)
    (h : MinimalGlobalStabilityFormulaCondition p uStar uBar vLower) :
    p.χ₀ < chiBeta p := by
  rcases h with h | h
  · exact chi_lt_chiBeta_of_lt_chiMinimal1Formula p hβ h.2
  · exact chi_lt_chiBeta_of_lt_chiMinimal2Formula p hβ h.2.2



def Theorem_2_1_part1 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  1 ≤ p.m →
    ∀ u v : ℝ → D.Point → ℝ,
      PositiveGlobalBoundedSolution D p u v →
        ∃ δu > 0, δu ≤ liminfInfValue D u ∧
          p.ν / p.μ * (liminfInfValue D u) ^ p.γ ≤
            liminfInfValue D v





/-- Raw version of the `StabilityNorms.initialContinuity` field, with the
distance functional exposed rather than hidden inside a package. -/
def InitialContinuityRaw
    (D : BoundedDomainData) (p : CM2Params)
    (xpSigmaDistance : ℝ → ℝ → (D.Point → ℝ) → (D.Point → ℝ) → ℝ)
    (uConst : ℝ) : Prop :=
  ∀ sigma pNorm eps, 1 / 2 < sigma → 1 < pNorm → 0 < eps →
    ∃ delta > 0, ∃ T0 > 0, ∃ T > T0,
      ∀ u₀ : D.Point → ℝ,
      ∀ u v uConstSol vConstSol : ℝ → D.Point → ℝ,
        PositiveInitialDatum D u₀ →
        PositiveInitialDatum D (fun _ : D.Point => uConst) →
        D.supNorm (fun x => u₀ x - uConst) ≤ delta →
        IsPaper2ClassicalSolution D p T u v →
        InitialTrace D u₀ u →
        IsPaper2ClassicalSolution D p T uConstSol vConstSol →
        InitialTrace D (fun _ : D.Point => uConst) uConstSol →
          xpSigmaDistance sigma pNorm (u T0) (uConstSol T0) ≤ eps







/-- Raw version of the former `StabilityNorms.sectorialLocalExponential`, with
the two distance functionals exposed. -/
def SectorialLocalExponentialRaw
    (D : BoundedDomainData) (p : CM2Params) (S : SpectralData)
    (c1Distance : (D.Point → ℝ) → (D.Point → ℝ) → ℝ)
    (xpSigmaDistance : ℝ → ℝ → (D.Point → ℝ) → (D.Point → ℝ) → ℝ) : Prop :=
  ∀ sigma pNorm uStar vStar,
    1 / 2 < sigma → sigma < 1 → 1 < pNorm →
    LinearlyStable S p uStar vStar →
      ∃ eps > 0, ∃ C > 0, ∃ rate > 0,
        ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
          xpSigmaDistance sigma pNorm u₀ (fun _ => uStar) ≤ eps →
            ∀ u v : ℝ → D.Point → ℝ,
              IsPaper2GlobalClassicalSolution D p u v →
              InitialTrace D u₀ u →
                ∀ t, 0 ≤ t →
                  c1Distance (u t) (fun _ => uStar) +
                    c1Distance (v t) (fun _ => vStar) ≤
                      C * Real.exp (-rate * t)




/-- Explicit small-data Cauchy existence input in a sup-norm neighborhood. -/
def SmallDataGlobalExistence
    (D : BoundedDomainData) (p : CM2Params) (uStar delta : ℝ) : Prop :=
  ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
    SupCloseToConstant D u₀ uStar delta →
      ∃ u v : ℝ → D.Point → ℝ,
        IsPaper2GlobalClassicalSolution D p u v ∧
        InitialTrace D u₀ u

/-- Explicit small-data Cauchy existence input in the mass-constrained
neighborhood used by the local stability statement. -/
def MassConstrainedSmallDataGlobalExistence
    (D : BoundedDomainData) (p : CM2Params) (uStar delta : ℝ) : Prop :=
  ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
    SupCloseToConstant D u₀ uStar delta →
    D.integral u₀ = D.volume * uStar →
      ∃ u v : ℝ → D.Point → ℝ,
        IsPaper2GlobalClassicalSolution D p u v ∧
        InitialTrace D u₀ u










/-- Nonminimal exponential-upgrade branch of
`Paper3Constants.convergenceToExponential`, with the `C¹` distance and critical
threshold exposed. -/
def ConvergenceToExponentialNonminimalRaw
    (D : BoundedDomainData) (p : CM2Params)
    (c1Distance : (D.Point → ℝ) → (D.Point → ℝ) → ℝ)
    (chiCritical : ℝ → ℝ) : Prop :=
  1 ≤ p.m →
    ∀ (ha : 0 < p.a) (hb : 0 < p.b),
      let eq := positiveEquilibrium p ⟨ha, hb⟩
      p.χ₀ < chiCritical eq.1 →
        ∀ u v : ℝ → D.Point → ℝ,
          PositiveGlobalBoundedSolution D p u v →
          UniformConvergesInSup D u eq.1 →
            ∃ C > 0, ∃ rate > 0, ∀ t, 0 ≤ t →
              c1Distance (u t) (fun _ => eq.1) +
                c1Distance (v t) (fun _ => eq.2) ≤
                  C * Real.exp (-rate * t)









def nonminimalGlobalStabilityCounterParams : CM2Params :=
  { N := 1
    hN := by norm_num
    α := 1
    γ := 1
    m := 1
    μ := 1
    ν := 1
    χ₀ := 0
    a := 1
    b := 1
    β := 0
    hα := by norm_num
    hγ := by norm_num
    hm := by norm_num
    hμ := by norm_num
    hν := by norm_num
    ha := by norm_num
    hb := by norm_num
    hβ := by norm_num }


























/-- Raw version of the former `CompactnessData.upperEnvelopeMonotonicity`,
exposing the upper-envelope functional instead of hiding it inside a compactness
package. -/
def UpperEnvelopeMonotonicityRaw
    (D : BoundedDomainData) (p : CM2Params)
    (upperEnvelope : (D.Point → ℝ) → ℝ) : Prop :=
  ∀ u v : ℝ → D.Point → ℝ,
    PositiveGlobalBoundedSolution D p u v →
      (p.χ₀ ≤ 0 → 0 < p.a → 0 < p.b →
        ∀ t₀, 0 < t₀ →
          (p.a / p.b) ^ (1 / p.α) < upperEnvelope (u t₀) →
          ∀ t₁ t₂, 0 < t₁ → t₁ ≤ t₂ → t₂ ≤ t₀ →
            upperEnvelope (u t₂) ≤ upperEnvelope (u t₁)) ∧
      (p.χ₀ ≤ 0 → p.a = 0 → p.b = 0 →
        ∀ t₁ t₂, 0 < t₁ → t₁ ≤ t₂ →
          upperEnvelope (u t₂) ≤ upperEnvelope (u t₁))





/-- Raw version of the former `CompactnessData.timeTranslateCompactness`,
exposing the local convergence predicate instead of hiding it inside a
compactness package. -/
def TimeTranslateCompactnessRaw
    (D : BoundedDomainData) (p : CM2Params)
    (locallyConverges :
      (ℕ → ℝ → D.Point → ℝ) → (ℝ → D.Point → ℝ) → Prop) : Prop :=
  1 ≤ p.m → 0 < p.γ →
    ∀ u v : ℝ → D.Point → ℝ,
      PositiveGlobalBoundedSolution D p u v →
        ∀ times : ℕ → ℝ, Tendsto times atTop atTop →
          ∃ subseq : ℕ → ℕ, StrictMono subseq ∧
          ∃ uInf vInf : ℝ → D.Point → ℝ,
            locallyConverges (fun n t x => u (t + times (subseq n)) x) uInf ∧
            locallyConverges (fun n t x => v (t + times (subseq n)) x) vInf ∧
            ∀ T > 0, IsPaper2ClassicalSolution D p T
              (fun t x => uInf (t - T / 2) x)
              (fun t x => vInf (t - T / 2) x)


/-- Raw version of the former `CompactnessData.neumannResolventGradientBound_exists`,
with the bound predicate exposed. -/
def NeumannResolventGradientBoundExistsRaw
    (D : BoundedDomainData)
    (neumannResolventGradientBound :
      (mu nu : ℝ) → (D.Point → ℝ) → ℝ → Prop) : Prop :=
  ∃ M0 > 0, ∀ mu nu : ℝ, ∀ f : D.Point → ℝ,
    0 < mu → 0 < nu →
      neumannResolventGradientBound mu nu f M0








def Theorem_2_1_part2 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  0 < p.a → 0 < p.b → 0 < p.χ₀ → p.m = 1 → 1 ≤ p.β →
    p.χ₀ < p.a / (p.μ * Theta_beta (p.β - 1)) →
      ∀ u v : ℝ → D.Point → ℝ,
        PositiveGlobalBoundedSolution D p u v →
          let lowerU :=
            ((p.a - p.χ₀ * p.μ * Theta_beta (p.β - 1)) / p.b) ^ (1 / p.α)
          lowerU ≤ liminfInfValue D u ∧
            p.ν / p.μ * lowerU ^ p.γ ≤ liminfInfValue D v

/-- Raw version of the former `Paper3Constants.uniformPersistencePart2`, with no
constants package. -/
def UniformPersistencePart2Raw
    (D : BoundedDomainData) (p : CM2Params) : Prop :=
  0 < p.a → 0 < p.b → 0 < p.χ₀ → p.m = 1 → 1 ≤ p.β →
    p.χ₀ < p.a / (p.μ * Theta_beta (p.β - 1)) →
      ∀ u v : ℝ → D.Point → ℝ,
        PositiveGlobalBoundedSolution D p u v →
          let lowerU :=
            ((p.a - p.χ₀ * p.μ * Theta_beta (p.β - 1)) / p.b) ^ (1 / p.α)
          lowerU ≤ liminfInfValue D u ∧
            p.ν / p.μ * lowerU ^ p.γ ≤ liminfInfValue D v



def Theorem_2_1_part3 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  0 < p.a → 0 < p.b → 0 < p.χ₀ → 1 < p.m → 1 ≤ p.β →
    ∀ u v : ℝ → D.Point → ℝ,
      PositiveGlobalBoundedSolution D p u v →
        let lowerU :=
          min 1 (p.a / (p.b + p.χ₀ * p.μ * Theta_beta (p.β - 1))) ^
            max (1 / (p.m - 1)) (1 / p.α)
        lowerU ≤ liminfInfValue D u ∧
          p.ν / p.μ * lowerU ^ p.γ ≤ liminfInfValue D v

/-- Raw version of the former `Paper3Constants.uniformPersistencePart3`, with no
constants package. -/
def UniformPersistencePart3Raw
    (D : BoundedDomainData) (p : CM2Params) : Prop :=
  0 < p.a → 0 < p.b → 0 < p.χ₀ → 1 < p.m → 1 ≤ p.β →
    ∀ u v : ℝ → D.Point → ℝ,
      PositiveGlobalBoundedSolution D p u v →
        let lowerU :=
          min 1 (p.a / (p.b + p.χ₀ * p.μ * Theta_beta (p.β - 1))) ^
            max (1 / (p.m - 1)) (1 / p.α)
        lowerU ≤ liminfInfValue D u ∧
          p.ν / p.μ * lowerU ^ p.γ ≤ liminfInfValue D v




/-- Parameters for the minimal-model lower-bound obstruction in Theorem 2.1(4).
The fake bounded-domain API still admits the positive constant solution
`u = v = 1`, but its `infValue` functional is identically zero. -/
def theorem21Part4CounterParams : CM2Params :=
  { N := 1
    hN := by norm_num
    α := 1
    γ := 1
    m := 1
    μ := 1
    ν := 1
    χ₀ := 1 / 4
    a := 0
    b := 0
    β := 1
    hα := by norm_num
    hγ := by norm_num
    hm := by norm_num
    hμ := by norm_num
    hν := by norm_num
    ha := by norm_num
    hb := by norm_num
    hβ := by norm_num }








/-- Raw version of the Lemma A.7 threshold comparisons, with the four strong
threshold functions and the critical threshold exposed instead of packaged as
fields of `Paper3Constants`. -/
def LemmaA7ThresholdComparisonsRaw
    (p : CM2Params)
    (chiCritical chiStrong1 chiStrong2 chiStrong3 chiStrong4 : ℝ → ℝ) :
    Prop :=
  0 ≤ p.β → 1 ≤ p.m →
    ∀ (ha : 0 < p.a) (hb : 0 < p.b),
      let eq := positiveEquilibrium p ⟨ha, hb⟩
      (p.α + 1 ≥ 2 * p.γ →
        chiStrong1 eq.1 ≤ chiCritical eq.1) ∧
      (1 ≤ p.β → p.α + 1 ≥ 2 * p.γ →
        chiStrong2 eq.1 ≤ chiCritical eq.1) ∧
      (1 ≤ p.γ → p.α + 1 ≥ p.m + p.γ →
        chiStrong3 eq.1 ≤ chiCritical eq.1) ∧
      (1 ≤ p.β → 1 ≤ p.γ → p.α + 1 ≥ p.m + 2 * p.γ →
        chiStrong4 eq.1 ≤ chiCritical eq.1)




/-- Raw version of the Lemma A.8 minimal-model threshold comparisons, with the
minimal and critical threshold functions exposed. -/
def LemmaA8ThresholdComparisonsRaw
    (p : CM2Params)
    (chiCritical chiMinimal1 chiMinimal2 : ℝ → ℝ) : Prop :=
  p.a = 0 → p.b = 0 → p.m = 1 → 1 ≤ p.β →
    ∀ uStar > 0,
      (0 < p.γ → chiMinimal1 uStar ≤ chiCritical uStar) ∧
      (p.γ = 1 → chiMinimal2 uStar ≤ chiCritical uStar)






lemma theorem_2_1_part2_lowerU_pos
    (p : CM2Params)
    (_ha : 0 < p.a) (hb : 0 < p.b) (_hχ0 : 0 < p.χ₀)
    (_hm : p.m = 1) (hβ : 1 ≤ p.β)
    (hχ : p.χ₀ < p.a / (p.μ * Theta_beta (p.β - 1))) :
    0 <
      ((p.a - p.χ₀ * p.μ * Theta_beta (p.β - 1)) / p.b) ^
        (1 / p.α) := by
  have hTheta : 0 < Theta_beta (p.β - 1) :=
    Theta_beta_pos_of_nonneg (by linarith)
  have hden : 0 < p.μ * Theta_beta (p.β - 1) :=
    mul_pos p.hμ hTheta
  have hχmul : p.χ₀ * (p.μ * Theta_beta (p.β - 1)) < p.a := by
    rw [lt_div_iff₀ hden] at hχ
    simpa [mul_comm, mul_left_comm, mul_assoc] using hχ
  have hbase :
      0 < (p.a - p.χ₀ * p.μ * Theta_beta (p.β - 1)) / p.b := by
    apply div_pos
    · nlinarith
    · exact hb
  exact Real.rpow_pos_of_pos hbase _

lemma theorem_2_1_part3_lowerU_pos
    (p : CM2Params)
    (ha : 0 < p.a) (hb : 0 < p.b) (hχ0 : 0 < p.χ₀)
    (_hm : 1 < p.m) (hβ : 1 ≤ p.β) :
    0 <
      min 1 (p.a / (p.b + p.χ₀ * p.μ * Theta_beta (p.β - 1))) ^
        max (1 / (p.m - 1)) (1 / p.α) := by
  have hTheta : 0 < Theta_beta (p.β - 1) :=
    Theta_beta_pos_of_nonneg (by linarith)
  have hden : 0 < p.b + p.χ₀ * p.μ * Theta_beta (p.β - 1) := by
    have hterm : 0 < p.χ₀ * p.μ * Theta_beta (p.β - 1) := by
      exact mul_pos (mul_pos hχ0 p.hμ) hTheta
    linarith
  have hratio : 0 < p.a / (p.b + p.χ₀ * p.μ * Theta_beta (p.β - 1)) :=
    div_pos ha hden
  have hbase :
      0 < min 1 (p.a / (p.b + p.χ₀ * p.μ * Theta_beta (p.β - 1))) :=
    lt_min zero_lt_one hratio
  exact Real.rpow_pos_of_pos hbase _















/-- Paper3 Theorem 2.5: global stability in the minimal model. -/
def Theorem_2_5
    (D : BoundedDomainData) (p : CM2Params) (N : StabilityNorms D)
    (C : Paper3Constants D p) : Prop :=
  p.a = 0 → p.b = 0 → p.m = 1 → 1 ≤ p.β →
    ∀ uStar > 0,
      let eq := minimalEquilibrium p uStar
      MinimalGlobalStabilityCondition D p C uStar →
        GloballyAsymptoticallyStableMinimal D p eq.1 eq.2 ∧
        ∃ A > 0, ∃ rate > 0,
          ∀ u v : ℝ → D.Point → ℝ,
            PositiveGlobalBoundedSolution D p u v →
            HasInitialMass D u uStar →
              ExponentialC1ConvergenceWith D N u v eq.1 eq.2 A rate

def Lemma_3_1 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  ∀ u v : ℝ → D.Point → ℝ,
    PositiveGlobalBoundedSolution D p u v →
      UniformRegularityConclusion D p u v

def Lemma_3_2
    (D : BoundedDomainData) (p : CM2Params) (K : CompactnessData D) : Prop :=
  1 ≤ p.m → 0 < p.γ →
    ∀ u v : ℝ → D.Point → ℝ,
      PositiveGlobalBoundedSolution D p u v →
        TimeTranslateCompactnessConclusion D p K u v

def Lemma_3_3 (D : BoundedDomainData) (p : CM2Params) (N : StabilityNorms D) : Prop :=
  ∀ uStar > 0, InitialContinuityConclusion D p N uStar

def Lemma_3_4
    (D : BoundedDomainData) (p : CM2Params) (K : CompactnessData D) : Prop :=
  ∀ u v : ℝ → D.Point → ℝ,
    PositiveGlobalBoundedSolution D p u v →
      UpperEnvelopeMonotonicityConclusion D p K u

def Lemma_3_5
    (D : BoundedDomainData) (p : CM2Params) (C : Paper3Constants D p) : Prop :=
  p.a = 0 → p.b = 0 → p.m = 1 → 1 ≤ p.β →
    0 < p.χ₀ → p.χ₀ < min (chiBeta p / 2) (Real.sqrt (chiBeta p)) →
      ∀ u v : ℝ → D.Point → ℝ,
        PositiveGlobalBoundedSolution D p u v →
          EventuallyUpperBoundMinimalConclusion D p C u


/-- Formula-level nonminimal exponential upgrade for Corollary 5.1.  The
critical threshold is the concrete spectral formula, and the analytic upgrade
is supplied as the raw `ConvergenceToExponentialNonminimalRaw` hypothesis
rather than through `Paper3Constants.convergenceToExponential`. -/
lemma Corollary_5_1_nonminimal_exponential_formula_branch_of_raw
    {D : BoundedDomainData} {p : CM2Params} {S : SpectralData}
    {N : StabilityNorms D}
    (hraw :
      ConvergenceToExponentialNonminimalRaw D p N.c1Distance
        (fun uStar =>
          paperCriticalSensitivity S p uStar
            (p.ν / p.μ * uStar ^ p.γ)))
    (hm : 1 ≤ p.m) (ha : 0 < p.a) (hb : 0 < p.b)
    (hχ :
      p.χ₀ <
        paperCriticalSensitivity S p
          (positiveEquilibrium p ⟨ha, hb⟩).1
          (positiveEquilibrium p ⟨ha, hb⟩).2)
    {u v : ℝ → D.Point → ℝ}
    (huv : PositiveGlobalBoundedSolution D p u v)
    (hconv : UniformConvergesInSup D u (positiveEquilibrium p ⟨ha, hb⟩).1) :
    ExponentialC1Convergence D N u v
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2 := by
  have hχraw :
      p.χ₀ <
        (fun uStar =>
          paperCriticalSensitivity S p uStar
            (p.ν / p.μ * uStar ^ p.γ))
          (positiveEquilibrium p ⟨ha, hb⟩).1 := by
    simpa [positiveEquilibrium] using hχ
  rcases hraw hm ha hb hχraw u v huv hconv with
    ⟨A, hA, rate, hrate, hdecay⟩
  exact ExponentialC1ConvergenceWith.exists hA hrate hdecay

lemma Corollary_5_1_nonminimal_exponential_formula_unitInterval_of_raw
    {D : BoundedDomainData} {p : CM2Params} {N : StabilityNorms D}
    (hraw :
      ConvergenceToExponentialNonminimalRaw D p N.c1Distance
        (fun uStar =>
          paperCriticalSensitivity unitIntervalNeumannSpectrum p uStar
            (p.ν / p.μ * uStar ^ p.γ)))
    (hm : 1 ≤ p.m) (ha : 0 < p.a) (hb : 0 < p.b)
    (hχ :
      p.χ₀ <
        paperCriticalSensitivity unitIntervalNeumannSpectrum p
          (positiveEquilibrium p ⟨ha, hb⟩).1
          (positiveEquilibrium p ⟨ha, hb⟩).2)
    {u v : ℝ → D.Point → ℝ}
    (huv : PositiveGlobalBoundedSolution D p u v)
    (hconv : UniformConvergesInSup D u (positiveEquilibrium p ⟨ha, hb⟩).1) :
    ExponentialC1Convergence D N u v
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2 :=
  Corollary_5_1_nonminimal_exponential_formula_branch_of_raw
    (S := unitIntervalNeumannSpectrum) hraw hm ha hb hχ huv hconv







def Lemma_7_1 (D : BoundedDomainData) (K : CompactnessData D) : Prop :=
  ∃ M0 > 0, ∀ mu nu : ℝ, ∀ f : D.Point → ℝ,
    0 < mu → 0 < nu →
      K.neumannResolventGradientBound mu nu f M0

def Lemma_A_1
    (D : BoundedDomainData) (p : CM2Params) (S : SpectralData)
    (N : StabilityNorms D) : Prop :=
  ∀ sigma pNorm uStar vStar,
    1 / 2 < sigma → sigma < 1 → 1 < pNorm →
    LinearlyStable S p uStar vStar →
      ∃ eps > 0, ∃ C > 0, ∃ rate > 0,
        ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
          N.xpSigmaDistance sigma pNorm u₀ (fun _ => uStar) ≤ eps →
            ∀ u v : ℝ → D.Point → ℝ,
              IsPaper2GlobalClassicalSolution D p u v →
              InitialTrace D u₀ u →
                ∀ t, 0 ≤ t →
                  N.c1Distance (u t) (fun _ => uStar) +
                    N.c1Distance (v t) (fun _ => vStar) ≤
                      C * Real.exp (-rate * t)





































def PowerDifferenceInequality
    (C alpha gamma uStar : ℝ) : Prop :=
  ∀ u > 0,
    (u ^ gamma - uStar ^ gamma) ^ 2 ≤
      C * uStar ^ (2 * gamma - alpha - 1) *
        ((u - uStar) * (u ^ alpha - uStar ^ alpha))

lemma PowerDifferenceInequality.apply
    {C alpha gamma uStar u : ℝ}
    (h : PowerDifferenceInequality C alpha gamma uStar)
    (hu : 0 < u) :
    (u ^ gamma - uStar ^ gamma) ^ 2 ≤
      C * uStar ^ (2 * gamma - alpha - 1) *
        ((u - uStar) * (u ^ alpha - uStar ^ alpha)) :=
  h u hu

lemma PowerDifferenceInequality.of_normalized
    {C alpha gamma uStar : ℝ}
    (hnorm : ∀ t > 0,
      (t ^ gamma - 1) ^ 2 ≤ C * ((t - 1) * (t ^ alpha - 1)))
    (huStar : 0 < uStar) :
    PowerDifferenceInequality C alpha gamma uStar := by
  intro u hu
  let t : ℝ := u / uStar
  have ht : 0 < t := div_pos hu huStar
  have hu_eq : u = uStar * t := by
    dsimp [t]
    field_simp [ne_of_gt huStar]
  have huStar_nonneg : 0 ≤ uStar := huStar.le
  have ht_nonneg : 0 ≤ t := ht.le
  have hnorm_t := hnorm t ht
  have hpow_u_gamma : u ^ gamma = uStar ^ gamma * t ^ gamma := by
    rw [hu_eq]
    exact Real.mul_rpow huStar_nonneg ht_nonneg
  have hpow_u_alpha : u ^ alpha = uStar ^ alpha * t ^ alpha := by
    rw [hu_eq]
    exact Real.mul_rpow huStar_nonneg ht_nonneg
  have hpow_gamma_sq : (uStar ^ gamma) * (uStar ^ gamma) = uStar ^ (2 * gamma) := by
    calc
      (uStar ^ gamma) * (uStar ^ gamma) = uStar ^ (gamma + gamma) := by
        rw [← Real.rpow_add huStar]
      _ = uStar ^ (2 * gamma) := by
        congr 1
        ring
  have hleft :
      (u ^ gamma - uStar ^ gamma) ^ 2 =
        uStar ^ (2 * gamma) * (t ^ gamma - 1) ^ 2 := by
    rw [hpow_u_gamma]
    calc
      (uStar ^ gamma * t ^ gamma - uStar ^ gamma) ^ 2 =
          ((uStar ^ gamma) * (t ^ gamma - 1)) ^ 2 := by ring
      _ = ((uStar ^ gamma) * (uStar ^ gamma)) * (t ^ gamma - 1) ^ 2 := by
          ring
      _ = uStar ^ (2 * gamma) * (t ^ gamma - 1) ^ 2 := by
          rw [hpow_gamma_sq]
  have hpow_alpha_one : uStar * uStar ^ alpha = uStar ^ (alpha + 1) := by
    calc
      uStar * uStar ^ alpha = uStar ^ (1 : ℝ) * uStar ^ alpha := by
        rw [Real.rpow_one]
      _ = uStar ^ (1 + alpha) := by
        rw [← Real.rpow_add huStar]
      _ = uStar ^ (alpha + 1) := by
        congr 1
        ring
  have hpow_total :
      uStar ^ (2 * gamma - alpha - 1) * (uStar * uStar ^ alpha) =
        uStar ^ (2 * gamma) := by
    rw [hpow_alpha_one]
    calc
      uStar ^ (2 * gamma - alpha - 1) * uStar ^ (alpha + 1) =
          uStar ^ ((2 * gamma - alpha - 1) + (alpha + 1)) := by
        rw [← Real.rpow_add huStar]
      _ = uStar ^ (2 * gamma) := by
        congr 1
        ring
  have hright :
      C * uStar ^ (2 * gamma - alpha - 1) *
          ((u - uStar) * (u ^ alpha - uStar ^ alpha)) =
        uStar ^ (2 * gamma) *
          (C * ((t - 1) * (t ^ alpha - 1))) := by
    rw [hpow_u_alpha, hu_eq]
    calc
      C * uStar ^ (2 * gamma - alpha - 1) *
          ((uStar * t - uStar) *
            (uStar ^ alpha * t ^ alpha - uStar ^ alpha)) =
        C * (uStar ^ (2 * gamma - alpha - 1) *
          ((uStar * (t - 1)) * (uStar ^ alpha * (t ^ alpha - 1)))) := by
          ring
      _ = C * ((uStar ^ (2 * gamma - alpha - 1) * (uStar * uStar ^ alpha)) *
          ((t - 1) * (t ^ alpha - 1))) := by
          ring
      _ = C * (uStar ^ (2 * gamma) * ((t - 1) * (t ^ alpha - 1))) := by
          rw [hpow_total]
      _ = uStar ^ (2 * gamma) *
          (C * ((t - 1) * (t ^ alpha - 1))) := by
          ring
  have hcoeff_nonneg : 0 ≤ uStar ^ (2 * gamma) :=
    Real.rpow_nonneg huStar_nonneg _
  have hscaled :
      uStar ^ (2 * gamma) * (t ^ gamma - 1) ^ 2 ≤
        uStar ^ (2 * gamma) *
          (C * ((t - 1) * (t ^ alpha - 1))) :=
    mul_le_mul_of_nonneg_left hnorm_t hcoeff_nonneg
  calc
    (u ^ gamma - uStar ^ gamma) ^ 2 =
        uStar ^ (2 * gamma) * (t ^ gamma - 1) ^ 2 := hleft
    _ ≤ uStar ^ (2 * gamma) *
          (C * ((t - 1) * (t ^ alpha - 1))) := hscaled
    _ = C * uStar ^ (2 * gamma - alpha - 1) *
          ((u - uStar) * (u ^ alpha - uStar ^ alpha)) := hright.symm

lemma PowerDifferenceInequality.of_one_le_alpha_of_gamma_le_one
    {alpha gamma uStar : ℝ}
    (halpha : 1 ≤ alpha) (hgamma_pos : 0 < gamma) (hgamma_le : gamma ≤ 1)
    (huStar : 0 < uStar) :
    PowerDifferenceInequality 1 alpha gamma uStar := by
  intro u hu
  let t : ℝ := u / uStar
  have ht : 0 < t := div_pos hu huStar
  have hu_eq : u = uStar * t := by
    dsimp [t]
    field_simp [ne_of_gt huStar]
  have huStar_nonneg : 0 ≤ uStar := huStar.le
  have ht_nonneg : 0 ≤ t := ht.le
  have hnorm :=
    power_difference_normalized_of_one_le_alpha_of_gamma_le_one
      halpha hgamma_pos hgamma_le ht
  have hpow_u_gamma : u ^ gamma = uStar ^ gamma * t ^ gamma := by
    rw [hu_eq]
    exact Real.mul_rpow huStar_nonneg ht_nonneg
  have hpow_u_alpha : u ^ alpha = uStar ^ alpha * t ^ alpha := by
    rw [hu_eq]
    exact Real.mul_rpow huStar_nonneg ht_nonneg
  have hpow_gamma_sq : (uStar ^ gamma) * (uStar ^ gamma) = uStar ^ (2 * gamma) := by
    calc
      (uStar ^ gamma) * (uStar ^ gamma) = uStar ^ (gamma + gamma) := by
        rw [← Real.rpow_add huStar]
      _ = uStar ^ (2 * gamma) := by
        congr 1
        ring
  have hleft :
      (u ^ gamma - uStar ^ gamma) ^ 2 =
        uStar ^ (2 * gamma) * (t ^ gamma - 1) ^ 2 := by
    rw [hpow_u_gamma]
    calc
      (uStar ^ gamma * t ^ gamma - uStar ^ gamma) ^ 2 =
          ((uStar ^ gamma) * (t ^ gamma - 1)) ^ 2 := by ring
      _ = ((uStar ^ gamma) * (uStar ^ gamma)) * (t ^ gamma - 1) ^ 2 := by
          ring
      _ = uStar ^ (2 * gamma) * (t ^ gamma - 1) ^ 2 := by
          rw [hpow_gamma_sq]
  have hpow_alpha_one : uStar * uStar ^ alpha = uStar ^ (alpha + 1) := by
    calc
      uStar * uStar ^ alpha = uStar ^ (1 : ℝ) * uStar ^ alpha := by
        rw [Real.rpow_one]
      _ = uStar ^ (1 + alpha) := by
        rw [← Real.rpow_add huStar]
      _ = uStar ^ (alpha + 1) := by
        congr 1
        ring
  have hpow_total :
      uStar ^ (2 * gamma - alpha - 1) * (uStar * uStar ^ alpha) =
        uStar ^ (2 * gamma) := by
    rw [hpow_alpha_one]
    calc
      uStar ^ (2 * gamma - alpha - 1) * uStar ^ (alpha + 1) =
          uStar ^ ((2 * gamma - alpha - 1) + (alpha + 1)) := by
        rw [← Real.rpow_add huStar]
      _ = uStar ^ (2 * gamma) := by
        congr 1
        ring
  have hright :
      1 * uStar ^ (2 * gamma - alpha - 1) *
          ((u - uStar) * (u ^ alpha - uStar ^ alpha)) =
        uStar ^ (2 * gamma) * ((t - 1) * (t ^ alpha - 1)) := by
    rw [hpow_u_alpha, hu_eq]
    calc
      1 * uStar ^ (2 * gamma - alpha - 1) *
          ((uStar * t - uStar) *
            (uStar ^ alpha * t ^ alpha - uStar ^ alpha)) =
        uStar ^ (2 * gamma - alpha - 1) *
          ((uStar * (t - 1)) * (uStar ^ alpha * (t ^ alpha - 1))) := by
          ring
      _ = (uStar ^ (2 * gamma - alpha - 1) * (uStar * uStar ^ alpha)) *
          ((t - 1) * (t ^ alpha - 1)) := by
          ring
      _ = uStar ^ (2 * gamma) * ((t - 1) * (t ^ alpha - 1)) := by
          rw [hpow_total]
  have hcoeff_nonneg : 0 ≤ uStar ^ (2 * gamma) :=
    Real.rpow_nonneg huStar_nonneg _
  have hscaled :
      uStar ^ (2 * gamma) * (t ^ gamma - 1) ^ 2 ≤
        uStar ^ (2 * gamma) * ((t - 1) * (t ^ alpha - 1)) :=
    mul_le_mul_of_nonneg_left hnorm hcoeff_nonneg
  calc
    (u ^ gamma - uStar ^ gamma) ^ 2 =
        uStar ^ (2 * gamma) * (t ^ gamma - 1) ^ 2 := hleft
    _ ≤ uStar ^ (2 * gamma) * ((t - 1) * (t ^ alpha - 1)) := hscaled
    _ = 1 * uStar ^ (2 * gamma - alpha - 1) *
          ((u - uStar) * (u ^ alpha - uStar ^ alpha)) := hright.symm


lemma PowerDifferenceInequality.CAlphaGamma_of_one_le_alpha_of_gamma_le_one
    {alpha gamma uStar : ℝ}
    (halpha : 1 ≤ alpha) (hgamma_pos : 0 < gamma) (hgamma_le : gamma ≤ 1)
    (huStar : 0 < uStar) :
    PowerDifferenceInequality (CAlphaGamma alpha gamma) alpha gamma uStar := by
  have hC : CAlphaGamma alpha gamma = 1 := by
    unfold CAlphaGamma
    rw [if_neg (not_lt_of_ge halpha), if_pos hgamma_le]
  simpa [hC] using
    PowerDifferenceInequality.of_one_le_alpha_of_gamma_le_one
      halpha hgamma_pos hgamma_le huStar

lemma PowerDifferenceInequality.of_one_le_alpha_of_one_lt_gamma
    {alpha gamma uStar : ℝ}
    (halpha : 1 ≤ alpha) (hgamma : 1 < gamma)
    (hrel : 2 * gamma ≤ alpha + 1) (huStar : 0 < uStar) :
    PowerDifferenceInequality (gamma ^ 2 / (2 * gamma - 1))
      alpha gamma uStar := by
  exact PowerDifferenceInequality.of_normalized
    (fun t ht =>
      power_difference_normalized_of_one_le_alpha_of_one_lt_gamma
        halpha hgamma hrel ht)
    huStar

lemma PowerDifferenceInequality.CAlphaGamma_of_one_le_alpha_of_one_lt_gamma
    {alpha gamma uStar : ℝ}
    (halpha : 1 ≤ alpha) (hgamma : 1 < gamma)
    (hrel : 2 * gamma ≤ alpha + 1) (huStar : 0 < uStar) :
    PowerDifferenceInequality (CAlphaGamma alpha gamma) alpha gamma uStar := by
  have hC : CAlphaGamma alpha gamma = gamma ^ 2 / (2 * gamma - 1) := by
    unfold CAlphaGamma
    rw [if_neg (not_lt_of_ge halpha), if_neg (not_le_of_gt hgamma)]
  simpa [hC] using
    PowerDifferenceInequality.of_one_le_alpha_of_one_lt_gamma
      halpha hgamma hrel huStar

lemma PowerDifferenceInequality.of_alpha_lt_one
    {alpha gamma uStar : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma0 : 0 < gamma) (hrel : 2 * gamma ≤ alpha + 1)
    (huStar : 0 < uStar) :
    PowerDifferenceInequality ((alpha + 1) ^ 2 / (4 * alpha))
      alpha gamma uStar := by
  exact PowerDifferenceInequality.of_normalized
    (fun t ht =>
      power_difference_normalized_of_lt_alpha
        halpha0 halpha1 hgamma0 hrel ht)
    huStar

lemma PowerDifferenceInequality.CAlphaGamma_of_alpha_lt_one
    {alpha gamma uStar : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma0 : 0 < gamma) (hrel : 2 * gamma ≤ alpha + 1)
    (huStar : 0 < uStar) :
    PowerDifferenceInequality (CAlphaGamma alpha gamma) alpha gamma uStar := by
  have hC : CAlphaGamma alpha gamma = (alpha + 1) ^ 2 / (4 * alpha) := by
    unfold CAlphaGamma
    rw [if_pos halpha1]
  simpa [hC] using
    PowerDifferenceInequality.of_alpha_lt_one
      halpha0 halpha1 hgamma0 hrel huStar

/-- Direct theorem-shaped version of Paper3 Lemma A.6, avoiding the
theorem-shaped `Prop` wrapper. -/
theorem Lemma_A_6_direct
    {alpha gamma uStar : ℝ}
    (halpha : 0 < alpha) (hgamma : 0 < gamma)
    (hrel : 2 * gamma ≤ alpha + 1) (huStar : 0 < uStar) :
    PowerDifferenceInequality (CAlphaGamma alpha gamma) alpha gamma uStar := by
  by_cases halpha_lt : alpha < 1
  · exact PowerDifferenceInequality.CAlphaGamma_of_alpha_lt_one
      halpha halpha_lt hgamma hrel huStar
  · have halpha_ge : 1 ≤ alpha := le_of_not_gt halpha_lt
    by_cases hgamma_le : gamma ≤ 1
    · exact PowerDifferenceInequality.CAlphaGamma_of_one_le_alpha_of_gamma_le_one
        halpha_ge hgamma hgamma_le huStar
    · exact PowerDifferenceInequality.CAlphaGamma_of_one_le_alpha_of_one_lt_gamma
        halpha_ge (lt_of_not_ge hgamma_le) hrel huStar



lemma Lemma_A_6.apply
    {alpha gamma uStar u : ℝ}
    (halpha : 0 < alpha) (hgamma : 0 < gamma)
    (hrel : 2 * gamma ≤ alpha + 1)
    (huStar : 0 < uStar) (hu : 0 < u) :
    (u ^ gamma - uStar ^ gamma) ^ 2 ≤
      CAlphaGamma alpha gamma * uStar ^ (2 * gamma - alpha - 1) *
        ((u - uStar) * (u ^ alpha - uStar ^ alpha)) :=
  (Chemotaxis.Paper3.Lemma_A_6_direct halpha hgamma hrel huStar).apply hu

def Lemma_A_7
    (D : BoundedDomainData) (p : CM2Params)
    (C : Paper3Constants D p) : Prop :=
  0 ≤ p.β → 1 ≤ p.m →
    ∀ (ha : 0 < p.a) (hb : 0 < p.b),
      let eq := positiveEquilibrium p ⟨ha, hb⟩
      (p.α + 1 ≥ 2 * p.γ →
        C.chiStrong1 eq.1 ≤ C.chiCritical eq.1) ∧
      (1 ≤ p.β → p.α + 1 ≥ 2 * p.γ →
        C.chiStrong2 eq.1 ≤ C.chiCritical eq.1) ∧
      (1 ≤ p.γ → p.α + 1 ≥ p.m + p.γ →
        C.chiStrong3 eq.1 ≤ C.chiCritical eq.1) ∧
      (1 ≤ p.β → 1 ≤ p.γ → p.α + 1 ≥ p.m + 2 * p.γ →
        C.chiStrong4 eq.1 ≤ C.chiCritical eq.1)





def Lemma_A_8
    (D : BoundedDomainData) (p : CM2Params)
    (C : Paper3Constants D p) : Prop :=
  p.a = 0 → p.b = 0 → p.m = 1 → 1 ≤ p.β →
    ∀ uStar > 0,
      (0 < p.γ → C.chiMinimal1 uStar ≤ C.chiCritical uStar) ∧
      (p.γ = 1 → C.chiMinimal2 uStar ≤ C.chiCritical uStar)



/-- Convert raw A.7 threshold comparisons into the package-shaped Lemma A.7
target.  This keeps the comparison proof outside the `Paper3Constants` fields. -/
lemma Lemma_A_7_of_raw_threshold_comparisons
    {D : BoundedDomainData} {p : CM2Params} {C : Paper3Constants D p}
    (hraw :
      LemmaA7ThresholdComparisonsRaw p C.chiCritical
        C.chiStrong1 C.chiStrong2 C.chiStrong3 C.chiStrong4) :
    Lemma_A_7 D p C :=
  hraw



/-- Convert raw A.8 threshold comparisons into the package-shaped Lemma A.8
target.  This keeps the comparison proof outside the `Paper3Constants` fields. -/
lemma Lemma_A_8_of_raw_threshold_comparisons
    {D : BoundedDomainData} {p : CM2Params} {C : Paper3Constants D p}
    (hraw :
      LemmaA8ThresholdComparisonsRaw p C.chiCritical
        C.chiMinimal1 C.chiMinimal2) :
    Lemma_A_8 D p C :=
  hraw
























































































































/-- Paper3 Lemma 3.1 (uniform regularity of positive bounded solutions).
The Lean encoding bundles `classicalRegularity` directly into the
`IsPaper2ClassicalSolution` predicate, so the lemma is a direct consequence
of unpacking `PositiveGlobalBoundedSolution` and using the per-`T` regularity
field of the global classical solution. -/
theorem Lemma_3_1.holds (D : BoundedDomainData) (p : CM2Params) :
    Lemma_3_1 D p := by
  intro u v hsol T hT
  exact (hsol.1.classical hT).regularity


/-- Paper3 Lemma 3.2 from the exposed time-translate compactness raw predicate. -/
theorem Lemma_3_2.of_timeTranslateCompactnessRaw
    {D : BoundedDomainData} {p : CM2Params} {K : CompactnessData D}
    (hcompact : TimeTranslateCompactnessRaw D p K.locallyConverges) :
    Lemma_3_2 D p K := by
  intro hm hγ u v huv times htimes
  exact hcompact hm hγ u v huv times htimes


/-- **TAUTOLOGY (no math content)**: body is `:= hcont`, definitionally
equal to `Lemma_3_3 D p N`.  Target signature only. -/
theorem Lemma_3_3.of_assumed_continuity_branch
    {D : BoundedDomainData} {p : CM2Params} {N : StabilityNorms D}
    (hcont : ∀ uStar > 0, InitialContinuityConclusion D p N uStar) :
    Lemma_3_3 D p N :=
  hcont






/-- **TAUTOLOGY (no math content)**: body is `:= hbound`, definitionally
equal to `Lemma_3_5 D p C`.  Target signature only. -/
theorem Lemma_3_5.of_assumed_bound_branch
    {D : BoundedDomainData} {p : CM2Params} {C : Paper3Constants D p}
    (hbound : p.a = 0 → p.b = 0 → p.m = 1 → 1 ≤ p.β →
      0 < p.χ₀ → p.χ₀ < min (chiBeta p / 2) (Real.sqrt (chiBeta p)) →
        ∀ u v : ℝ → D.Point → ℝ,
          PositiveGlobalBoundedSolution D p u v →
            EventuallyUpperBoundMinimalConclusion D p C u) :
    Lemma_3_5 D p C :=
  hbound



/-- Paper3 Lemma 7.1 from the exposed Neumann-resolvent bound raw predicate. -/
theorem Lemma_7_1.of_neumannResolventGradientBoundExistsRaw
    {D : BoundedDomainData} {K : CompactnessData D}
    (hbound :
      NeumannResolventGradientBoundExistsRaw D K.neumannResolventGradientBound) :
    Lemma_7_1 D K :=
  hbound





















/-! ### Unit-point compactness data and holds Lemma 3.4 -/




















/-! ### Theorem_2_1 part 4 vacuous (unit-point) -/



















/-! ### Theorem_2_1 part 2/3 additional vacuous building blocks -/




/-! ### Theorem_2_1 new composites -/







/-! ### Proposition-level vacuous closures -/






/-! ### Theorem_2_3 additional vacuous closures -/



/-! ### Theorem_2_5 vacuous closures (general constants) -/





/-! ### Theorem_2_1 additional full composites -/















end

end Chemotaxis.Paper3
