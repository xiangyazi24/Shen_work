import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.ApproximateOperator
import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.JetEstimates

/-!
# Cancellation, residual estimates, and bounded operator packaging

P07--P10 give the estimates needed by the Volterra construction.
The final operator package is constructed from the explicit scalar kernels;
it is not an assumed heat operator.
-/

open MeasureTheory Set Filter Topology Laplacian
open scoped BigOperators ContDiff

namespace ShenWork.HigherDim.Existence

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}

/-- P07: the patched approximate operator has a controlled mass defect.
No equality `approxOp A a t 1 = 1` is asserted. -/
theorem approxOp_mass_cancellation (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
        supNorm Ω (iteratedFDeriv ℝ 2 (approxOp A a t (fun _ => 1))) +
          supNorm Ω (timeApproxOp A a t (fun _ => 1)) ≤
            C * t ^ (-(1 : ℝ) / 2) := by
  sorry

/-- P08: spatial Hölder cancellation makes the second-order singularity
integrable in time. -/
theorem approxOp_holder_second_order_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n,
      ContinuousOn f (closure Ω) → HolderFinite Ω η f →
        c2Norm Ω (approxOp A a t f) +
          supNorm Ω (timeApproxOp A a t f) ≤
            C * t ^ (-1 + η / 2) * holderNorm Ω η f := by
  sorry

/-- P08: a quantitative initial trace estimate for Hölder inputs, with no
initial normal compatibility assumption. -/
theorem approxOp_holder_initial_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n,
      ContinuousOn f (closure Ω) → HolderFinite Ω η f →
        supNorm Ω (fun x => approxOp A a t f x - f x) ≤
          C * t ^ (η / 2) * holderNorm Ω η f := by
  sorry

/-- The residual of the approximate heat equation. -/
def errorOp (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (t : ℝ) (f : Scalar n) (x : E n) : ℝ :=
  timeApproxOp A a t f x - Δ (approxOp A a t f) x

/-- The residual kernel before cutoff commutators.
The sign is source matrix minus evaluation matrix. -/
def chartResidualKernel (c : NormalChart Ω φ k) {R : ℝ}
    (a : ExtendedPrincipalCoefficients c R)
    (t : ℝ) (ξ η : E n) : ℝ :=
  (∑ i, ∑ j,
    (a.matrix η i j - chartA c ξ i j) *
      fderiv ℝ (fderiv ℝ (fun z => chartKernel c a t z η)) ξ
        (coordBasis n i) (coordBasis n j)) -
  ∑ j, chartB c ξ j *
    fderiv ℝ (fun z => chartKernel c a t z η) ξ (coordBasis n j)

/-- P09: exact residual identity, including both cutoff commutators. -/
theorem errorOp_expansion (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) {f : Scalar n}
    (hf : ContinuousOn f (closure Ω)) {x : E n} (hx : x ∈ Ω) :
    errorOp A a t f x =
      ∑ i : Fin A.count,
        ((A.cutoff i x *
          ∫ η in modelDomain k (A.chart i).boundary,
            chartResidualKernel (A.chart i) (a i) t ((A.chart i).toChart x) η *
              chartCoordinateInput (A.chart i) (A.cutoff i) f η) -
        2 * inner ℝ (gradient (A.cutoff i) x)
          (gradient (pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f) x) -
        Δ (A.cutoff i) x *
          pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f x) := by
  sorry

/-- P09: the residual remains smooth in the ambient variables at positive
times. -/
theorem errorOp_joint_contDiff (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E n => errorOp A a q.1 f q.2)
      (Ioi 0 ×ˢ univ) := by
  sorry

/-- P09: one spatial power in the coefficient difference makes the residual
integrable in time as an operator on continuous functions. -/
theorem errorOp_sup_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
        supNorm Ω (errorOp A a t f) ≤
          C * t ^ (-(1 : ℝ) / 2) * supNorm Ω f := by
  sorry

/-- P09: differentiating the residual once costs an additional half-power of
time. -/
theorem errorOp_first_order_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
        c1Norm Ω (errorOp A a t f) ≤
          C * t ^ (-(1 : ℝ)) * supNorm Ω f := by
  sorry

/-- P10: interpolation gives the residual's Hölder operator estimate. -/
theorem errorOp_holder_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
        HolderFinite Ω η (errorOp A a t f) ∧
        holderNorm Ω η (errorOp A a t f) ≤
          C * t ^ (-(1 + η) / 2) * supNorm Ω f := by
  sorry

/-- P10: positive-time continuity in the operator norm from continuous inputs
to Hölder outputs, expressed without requiring a separate Hölder-space instance. -/
theorem errorOp_holder_time_continuity (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s : ℝ, 0 < s → |s - t| < ρ →
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
        HolderFinite Ω η (fun x => errorOp A a s f x - errorOp A a t f x) ∧
        holderNorm Ω η (fun x => errorOp A a s f x - errorOp A a t f x) ≤
          ε * supNorm Ω f := by
  sorry

/-- Bounded continuous-operator realizations of the three explicitly defined
kernel operators. Their values at nonpositive times are fixed to zero. -/
structure ParametrixOperators (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i)) where
  /-- The approximate heat operators. -/
  Z : ℝ → (KFun Ω →L[ℝ] KFun Ω)
  /-- Their operator time derivatives at positive times. -/
  Zd : ℝ → (KFun Ω →L[ℝ] KFun Ω)
  /-- Their heat-equation residuals. -/
  E : ℝ → (KFun Ω →L[ℝ] KFun Ω)
  /-- A concrete total-time convention outside the constructed time region. -/
  nonpositive : ∀ t : ℝ, t ≤ 0 → Z t = 0 ∧ Zd t = 0 ∧ E t = 0
  /-- Evaluation agrees with the explicit approximate kernel construction. -/
  z_representation :
    ∀ t : ℝ, 0 < t → ∀ f : KFun Ω, ∀ x : ↥(closure Ω),
      Z t f x = approxOp A a t (ambient Ω f) x.1
  /-- Evaluation agrees with the explicit pointwise time derivative. -/
  zd_representation :
    ∀ t : ℝ, 0 < t → ∀ f : KFun Ω, ∀ x : ↥(closure Ω),
      Zd t f x = timeApproxOp A a t (ambient Ω f) x.1
  /-- Evaluation agrees with the explicit heat-equation residual. -/
  e_representation :
    ∀ t : ℝ, 0 < t → ∀ f : KFun Ω, ∀ x : ↥(closure Ω),
      E t f x = errorOp A a t (ambient Ω f) x.1

/-- P05--P10: scalar linearity and the proved bounds construct the continuous
linear operators required by the Volterra argument. -/
theorem parametrixOperators_nonempty (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i)) :
    Nonempty (ParametrixOperators A a) := by
  sorry

/-- Choose the bounded-operator realization whose existence was just proved. -/
def parametrixOperators (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i)) :
    ParametrixOperators A a :=
  Classical.choice (parametrixOperators_nonempty hn hΩ A a)

/-- P05--P06: differentiation of the kernel construction is valid in the
continuous-linear-operator norm at every positive time. -/
theorem parametrixOperators_hasDerivAt (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) {t : ℝ} (ht : 0 < t) :
    HasDerivAt O.Z (O.Zd t) t := by
  sorry

/-- P05--P10: all three operator families are norm-continuous away from zero. -/
theorem parametrixOperators_continuous (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) :
    ContinuousOn O.Z (Ioi 0) ∧
      ContinuousOn O.Zd (Ioi 0) ∧ ContinuousOn O.E (Ioi 0) := by
  sorry

/-- P05: the operator realization has the required strong initial trace. -/
theorem parametrixOperators_initial (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) (f : KFun Ω) :
    Tendsto (fun t : ℝ => O.Z t f)
      (nhdsWithin 0 (Ioi 0)) (nhds f) := by
  sorry

/-- P05: the realization has classical spatial derivatives and Neumann data. -/
theorem parametrixOperators_spatial_regular (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) {t : ℝ} (ht : 0 < t) (f : KFun Ω) :
    ContDiffOn ℝ 2 (ambient Ω (O.Z t f)) (closure Ω) ∧
      NeumannBC Ω φ (ambient Ω (O.Z t f)) := by
  sorry

/-- P06 and P09: operator-norm and first/second spatial smoothing estimates,
with one common finite constant. -/
theorem parametrixOperators_basic_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖O.Z t‖ ≤ C ∧
        ‖O.Zd t‖ ≤ C * t ^ (-(1 : ℝ)) ∧
        ‖O.E t‖ ≤ C * t ^ (-(1 : ℝ) / 2) ∧
        ∀ f : KFun Ω,
          c1Norm Ω (ambient Ω (O.Z t f)) ≤
              C * t ^ (-(1 : ℝ) / 2) * ‖f‖ ∧
          c2Norm Ω (ambient Ω (O.Z t f)) + ‖O.Zd t f‖ ≤
              C * t ^ (-(1 : ℝ)) * ‖f‖ := by
  sorry

/-- P08 and P10: the two Hölder bounds required by the singular convolution
argument. The first assumes Hölder input; the second gains Hölder regularity. -/
theorem parametrixOperators_holder_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : KFun Ω,
        (HolderFinite Ω η (ambient Ω f) →
          c2Norm Ω (ambient Ω (O.Z t f)) + ‖O.Zd t f‖ ≤
            C * t ^ (-1 + η / 2) * holderNorm Ω η (ambient Ω f)) ∧
        HolderFinite Ω η (ambient Ω (O.E t f)) ∧
        holderNorm Ω η (ambient Ω (O.E t f)) ≤
          C * t ^ (-(1 + η) / 2) * ‖f‖ := by
  sorry

/-- P09: the operator residual identity uses the within Hessian on the closed
domain, so it is independent of the zero-extension representative. -/
theorem parametrixOperators_residual_identity (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) {t : ℝ} (ht : 0 < t)
    (f : KFun Ω) {x : E n} (hx : x ∈ closure Ω) :
    ambient Ω (O.E t f) x =
      ambient Ω (O.Zd t f) x -
        ∑ i : Fin n,
          d2Within Ω (ambient Ω (O.Z t f)) x
            (coordBasis n i) (coordBasis n i) := by
  sorry

end

end ShenWork.HigherDim.Existence
