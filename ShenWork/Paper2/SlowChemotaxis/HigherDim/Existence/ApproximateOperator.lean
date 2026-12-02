import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.ChartCoefficients

/-!
# The approximate Neumann heat operator

P05 defines the cutoff-patched approximate operator.
P06 records its uncancelled derivative estimates.
-/

open MeasureTheory Set Filter Topology Laplacian
open scoped BigOperators ContDiff

namespace ShenWork.HigherDim.Existence

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}

/-- Pull a local coordinate operator back to the ambient spatial variable. -/
def pulledChartApprox (c : NormalChart Ω φ k) {R : ℝ}
    (a : ExtendedPrincipalCoefficients c R) (χ : Scalar n)
    (t : ℝ) (f : Scalar n) (x : E n) : ℝ :=
  chartApprox c a χ t f (c.toChart x)

/-- The approximate heat operator constructed from the square partition. -/
def approxOp (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (t : ℝ) (f : Scalar n) (x : E n) : ℝ :=
  ∑ i : Fin A.count,
    A.cutoff i x * pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f x

/-- Its pointwise time derivative; the derivative theorem proves that this
total Lean definition has its intended value at every positive time. -/
def timeApproxOp (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (t : ℝ) (f : Scalar n) (x : E n) : ℝ :=
  deriv (fun s : ℝ => approxOp A a s f x) t

/-- P05: each local coordinate integral is absolutely integrable. -/
theorem chartApprox_integrable (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {t : ℝ} (ht : 0 < t)
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) (ξ : E n) :
    IntegrableOn
      (fun η => chartKernel (A.chart i) (a i) t ξ η *
        chartCoordinateInput (A.chart i) (A.cutoff i) f η)
      (modelDomain k (A.chart i).boundary) := by
  sorry

/-- P05: the approximate operator depends only on the values on the closed
domain, regardless of exterior representatives. -/
theorem approxOp_congr (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {f g : Scalar n} (hfg : EqOn f g (closure Ω))
    (t : ℝ) :
    approxOp A a t f = approxOp A a t g := by
  sorry

/-- P05: additivity, with integrability supplied by continuity on the compact
closed domain. -/
theorem approxOp_add (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) {f g : Scalar n}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω)) :
    approxOp A a t (fun x => f x + g x) =
      fun x => approxOp A a t f x + approxOp A a t g x := by
  sorry

/-- P05: homogeneity of the approximate operator. -/
theorem approxOp_smul (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) {f : Scalar n}
    (hf : ContinuousOn f (closure Ω)) (r : ℝ) :
    approxOp A a t (fun x => r * f x) =
      fun x => r * approxOp A a t f x := by
  sorry

/-- P05: the cutoff construction is smooth in the ambient variables at positive
times, including on both sides of the physical boundary. -/
theorem approxOp_joint_contDiff (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E n => approxOp A a q.1 f q.2)
      (Ioi 0 ×ˢ univ) := by
  sorry

/-- P05: the reflected kernels and normal-flat cutoffs give the exact homogeneous
Neumann condition before the Volterra correction. -/
theorem approxOp_neumann (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) {f : Scalar n}
    (hf : ContinuousOn f (closure Ω)) :
    NeumannBC Ω φ (approxOp A a t f) := by
  sorry

/-- P05: strong initial convergence for each continuous input. This is not
operator-norm convergence to the identity. -/
theorem approxOp_initial_tendsto (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) :
    Tendsto
      (fun t : ℝ => supNorm Ω (fun x => approxOp A a t f x - f x))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  sorry

/-- P06: the uncancelled spatial bounds through order three. The order-zero case
also supplies uniform boundedness of the approximate operator. -/
theorem approxOp_spatial_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
      ∀ p : ℕ, p ≤ 3 →
        supNorm Ω (iteratedFDeriv ℝ p (approxOp A a t f)) ≤
          C * t ^ (-(p : ℝ) / 2) * supNorm Ω f := by
  sorry

/-- P06: the uncancelled time derivative and its first spatial derivative. -/
theorem approxOp_time_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
        supNorm Ω (timeApproxOp A a t f) ≤
            C * t ^ (-(1 : ℝ)) * supNorm Ω f ∧
        supNorm Ω (fderiv ℝ (timeApproxOp A a t f)) ≤
            C * t ^ (-(3 : ℝ) / 2) * supNorm Ω f := by
  sorry

/-- P06: positive-time continuity of the spatial second jet and time derivative
is uniform over inputs in a bounded sup-norm ball. -/
theorem approxOp_jet_time_continuity (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s : ℝ, 0 < s → |s - t| < ρ →
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
        c2Norm Ω (fun x => approxOp A a s f x - approxOp A a t f x) +
          supNorm Ω (fun x => timeApproxOp A a s f x - timeApproxOp A a t f x) ≤
            ε * supNorm Ω f := by
  sorry

end

end ShenWork.HigherDim.Existence
