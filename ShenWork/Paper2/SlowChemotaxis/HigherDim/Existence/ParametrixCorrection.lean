import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.ApproximateBounds
import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.HeatInterface
import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.SingularConvolution

/-!
# Volterra correction of the approximate Neumann operator

P11 and P12. The correction is the sum of an explicit iterated-convolution
series. The approximation package contains only estimates for the approximate
kernel and its error; it does not contain an exact heat solution.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators

noncomputable section

namespace ShenWork.HigherDim.Existence

variable {n : ℕ}

/-- The estimates for the concrete P05 approximate operator and its P09 error. -/
structure ParametrixBounds (Ω : Set (E n)) (φ : E n → ℝ)
    (Z Zd R : ℝ → KFun Ω →L[ℝ] KFun Ω) (T CZ CR : ℝ) : Prop where
  /-- A positive construction interval. -/
  time_pos : 0 < T
  /-- The short-time estimates are stated below one. -/
  time_le_one : T ≤ 1
  /-- A nonnegative approximate-operator bound. -/
  CZ_nonneg : 0 ≤ CZ
  /-- A nonnegative error bound. -/
  CR_nonneg : 0 ≤ CR
  /-- Positive-time norm continuity of the approximate operator. -/
  Z_continuous : ContinuousOn Z (Ioi 0)
  /-- Positive-time norm continuity of its derivative. -/
  Zd_continuous : ContinuousOn Zd (Ioi 0)
  /-- The derivative is the actual operator-norm derivative. -/
  Z_hasDeriv : ∀ t, 0 < t → HasDerivAt Z (Zd t) t
  /-- Classical spatial jets for the approximate operator. -/
  Z_classical : ∀ f, C2TimeContinuous Ω (Ioi 0) (fun t => Z t f)
  /-- The approximate operator already satisfies the boundary condition. -/
  Z_neumann : ∀ t, 0 < t → ∀ f, NeumannBC Ω φ (ambient Ω (Z t f))
  /-- The initial trace is strong, not operator-norm convergence to the identity. -/
  Z_initial : ∀ f, Tendsto (fun t => Z t f) (𝓝[>] 0) (𝓝 f)
  /-- The error is the actual heat residual. -/
  residual : ∀ t, 0 < t → ∀ f, ∀ x ∈ closure Ω,
    ambient Ω (R t f) x =
      ambient Ω (Zd t f) x - heatLaplacian Ω (ambient Ω (Z t f)) x
  /-- The error is norm-continuous at positive times. -/
  R_continuous : ContinuousOn R (Ioi 0)
  /-- Uniform sup-norm boundedness of the approximate family. -/
  Z_bound : ∀ t ∈ Ioc 0 T, ‖Z t‖ ≤ CZ
  /-- Its first-derivative smoothing bound. -/
  Z_first : ∀ t ∈ Ioc 0 T, ∀ f,
    c1Norm Ω (ambient Ω (Z t f)) ≤ CZ * t ^ (-(1 / 2 : ℝ)) * ‖f‖
  /-- Its second-derivative and time-derivative bound. -/
  Z_second : ∀ t ∈ Ioc 0 T, ∀ f,
    c2Norm Ω (ambient Ω (Z t f)) + ‖Zd t f‖ ≤ CZ * t ^ (-1 : ℝ) * ‖f‖
  /-- The cancellation gain for Hölder inputs. -/
  Z_holder : ∀ θ, 0 < θ → θ < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ f,
      HolderFinite Ω θ (ambient Ω f) →
      c2Norm Ω (ambient Ω (Z t f)) + ‖Zd t f‖ ≤
        C * t ^ (-1 + θ / 2) * holderNorm Ω θ (ambient Ω f)
  /-- The quantitative initial trace on Hölder inputs. -/
  Z_holder_initial : ∀ θ, 0 < θ → θ < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ f,
      HolderFinite Ω θ (ambient Ω f) →
      ‖Z t f - f‖ ≤ C * t ^ (θ / 2) * holderNorm Ω θ (ambient Ω f)
  /-- The error loses only half a time power. -/
  R_bound : ∀ t ∈ Ioc 0 T, ‖R t‖ ≤ CR * t ^ (-(1 / 2 : ℝ))
  /-- The Hölder mapping bound for the error. -/
  R_holder : ∀ θ, 0 < θ → θ < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T,
      HolderOperatorFinite Ω θ (R t) ∧
        holderOperatorNorm Ω θ (R t) ≤ C * t ^ (-(1 + θ) / 2)
  /-- Positive-time continuity of the error in the stronger operator norm. -/
  R_holder_continuous : ∀ θ, 0 < θ → θ < 1 → ∀ t ∈ Ioc 0 T,
    Tendsto (fun s => holderOperatorNorm Ω θ (R s - R t))
      (𝓝[Ioc 0 T] t) (𝓝 0)

/-- All data used by the correction, with the estimates already proved. -/
structure ParametrixData (Ω : Set (E n)) (φ : E n → ℝ) where
  /-- The approximate operator. -/
  Z : ℝ → KFun Ω →L[ℝ] KFun Ω
  /-- Its time derivative. -/
  Zd : ℝ → KFun Ω →L[ℝ] KFun Ω
  /-- Its heat residual. -/
  R : ℝ → KFun Ω →L[ℝ] KFun Ω
  /-- The short construction time. -/
  T : ℝ
  /-- A common approximate-operator bound. -/
  CZ : ℝ
  /-- The error bound. -/
  CR : ℝ
  /-- The P05--P10 conclusions. -/
  bounds : ParametrixBounds Ω φ Z Zd R T CZ CR


/-- P05--P10 packaged for the particular operators defined by the reflected kernels. -/
theorem parametrix_bounds_from_operators {Ω : Set (E n)} {φ : Scalar n}
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) {k : Fin n}
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) :
    ∃ CZ CR : ℝ, ParametrixBounds Ω φ O.Z O.Zd O.E 1 CZ CR := by
  sorry

/-- Construct correction data whose operator fields are exactly the kernel operators. -/
def parametrixDataOfOperators {Ω : Set (E n)} {φ : Scalar n}
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) {k : Fin n}
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) : ParametrixData Ω φ :=
  let h := parametrix_bounds_from_operators hn hΩ A a O
  { Z := O.Z
    Zd := O.Zd
    R := O.E
    T := 1
    CZ := Classical.choose h
    CR := Classical.choose (Classical.choose_spec h)
    bounds := Classical.choose_spec (Classical.choose_spec h) }

/-- Assembly of P05--P10 for the explicit reflected approximate kernel.
The proof packages the concrete operators from ApproximateBounds. -/
theorem exists_parametrix_data {Ω : Set (E n)} {φ : E n → ℝ}
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) :
    Nonempty (ParametrixData Ω φ) := by
  sorry

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X]

/-- The signed iterated convolutions in the Neumann series for the correction. -/
def volterraTerm (R : ℝ → X →L[ℝ] X) : ℕ → ℝ → X →L[ℝ] X
  | 0, t => -R t
  | k + 1, t => -opConvolution R (volterraTerm R k) t

/-- The actual Volterra correction, defined independently of a convergence proof. -/
def volterraQ (R : ℝ → X →L[ℝ] X) (t : ℝ) : X →L[ℝ] X :=
  ∑' k : ℕ, volterraTerm R k t

/-- Geometric bounds and summability of the explicit correction series. -/
theorem volterraTerm_summable
    {R : ℝ → X →L[ℝ] X} {τ C : ℝ}
    (hτ : 0 < τ) (hC : 0 ≤ C)
    (hRc : ContinuousOn R (Ioc 0 τ))
    (hR : ∀ t ∈ Ioc 0 τ, ‖R t‖ ≤ C * t ^ (-(1 / 2 : ℝ)))
    (hsmall : C * Real.pi * Real.sqrt τ < 1) :
    (∀ k : ℕ, ∀ t ∈ Ioc 0 τ,
      Real.sqrt t * ‖volterraTerm R k t‖ ≤
        C * (C * Real.pi * Real.sqrt τ) ^ k) ∧
    ∀ t ∈ Ioc 0 τ, Summable (fun k => volterraTerm R k t) := by
  sorry

/-- P11: the series is continuous, obeys its weighted bound, and solves the
Volterra equation with the stated composition order. -/
theorem volterraQ_spec
    {R : ℝ → X →L[ℝ] X} {τ C : ℝ}
    (hτ : 0 < τ) (hC : 0 ≤ C)
    (hRc : ContinuousOn R (Ioc 0 τ))
    (hR : ∀ t ∈ Ioc 0 τ, ‖R t‖ ≤ C * t ^ (-(1 / 2 : ℝ)))
    (hsmall : C * Real.pi * Real.sqrt τ < 1) :
    ContinuousOn (volterraQ R) (Ioc 0 τ) ∧
    ∀ t ∈ Ioc 0 τ,
      ‖volterraQ R t‖ ≤
        C / (1 - C * Real.pi * Real.sqrt τ) * t ^ (-(1 / 2 : ℝ)) ∧
      IntegrableOn
        (fun s => (R (t - s)).comp (volterraQ R s)) (Ioo 0 t) ∧
      volterraQ R t = -R t - opConvolution R (volterraQ R) t := by
  sorry

/-- A concrete time on which the Volterra series has contraction factor below one. -/
def correctionTime (T C : ℝ) : ℝ :=
  min T ((1 / (2 * (C + 1) * (Real.pi + 1))) ^ (2 : ℕ))

/-- The concrete time is positive and satisfies every required smallness bound. -/
theorem correctionTime_spec {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) :
    0 < correctionTime T C ∧
      correctionTime T C ≤ T ∧
      C * Real.pi * Real.sqrt (correctionTime T C) < 1 := by
  sorry

/-- P12: the same correction has the required Hölder mapping bound. -/
theorem volterraQ_holder {Ω : Set (E n)} {φ : E n → ℝ}
    (D : ParametrixData Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
        HolderOperatorFinite Ω θ (volterraQ D.R t) ∧
        holderOperatorNorm Ω θ (volterraQ D.R t) ≤
          C * t ^ (-(1 + θ) / 2) := by
  sorry

/-- P12: continuity is also valid in the Hölder operator norm. -/
theorem volterraQ_holder_continuous {Ω : Set (E n)} {φ : E n → ℝ}
    (D : ParametrixData Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
      Tendsto (fun s =>
        holderOperatorNorm Ω θ (volterraQ D.R s - volterraQ D.R t))
        (𝓝[Ioc 0 (correctionTime D.T D.CR)] t) (𝓝 0) := by
  sorry

end ShenWork.HigherDim.Existence
