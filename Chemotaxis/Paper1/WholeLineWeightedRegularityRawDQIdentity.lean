import Chemotaxis.Paper1.WholeLineWeightedRegularityRawDQCommutation

open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal

noncomputable section

namespace Chemotaxis.Paper1

/-- The conjugated raw spatial quotient used in the cap exhaustion. -/
def rawSpatialDifferenceQuotient
    (eta h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  eta * f x + spatialDifferenceQuotient h f x

/-- Linear BUC realization of the conjugated raw spatial quotient. -/
def wholeLineBUCRawSpatialDifferenceQuotientLinearMap (eta h : ℝ) :
    WholeLineBUC →ₗ[ℝ] WholeLineBUC where
  toFun := fun u => eta • u + h⁻¹ • (wholeLineBUCTranslate h u - u)
  map_add' := by
    intro u v
    rw [wholeLineBUCTranslate_add]
    module
  map_smul' := by
    intro r u
    rw [wholeLineBUCTranslate_smul]
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro x
    simp [smul_eq_mul]
    ring

/-- Continuous BUC realization of the conjugated raw spatial quotient. -/
def wholeLineBUCRawSpatialDifferenceQuotientCLM (eta h : ℝ) :
    WholeLineBUC →L[ℝ] WholeLineBUC :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ := RingHom.id ℝ) (E := WholeLineBUC) (F := WholeLineBUC)
    (wholeLineBUCRawSpatialDifferenceQuotientLinearMap eta h)
    (|eta| + 2 * |h⁻¹|) (fun u => by
      change ‖eta • u + h⁻¹ • (wholeLineBUCTranslate h u - u)‖ ≤
        (|eta| + 2 * |h⁻¹|) * ‖u‖
      calc
        ‖eta • u + h⁻¹ • (wholeLineBUCTranslate h u - u)‖ ≤
            ‖eta • u‖ + ‖h⁻¹ • (wholeLineBUCTranslate h u - u)‖ :=
          by simpa only using
            (norm_add_le (eta • u)
              (h⁻¹ • (wholeLineBUCTranslate h u - u)))
        _ = |eta| * ‖u‖ + |h⁻¹| *
            ‖wholeLineBUCTranslate h u - u‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |eta| * ‖u‖ + |h⁻¹| * (2 * ‖u‖) := by
          gcongr
          calc
            ‖wholeLineBUCTranslate h u - u‖ ≤
                ‖wholeLineBUCTranslate h u‖ + ‖u‖ := by
              simpa only using
                (norm_sub_le (wholeLineBUCTranslate h u) u)
            _ ≤ ‖u‖ + ‖u‖ :=
              add_le_add (wholeLineBUCTranslate_norm_le h u) le_rfl
            _ = 2 * ‖u‖ := by ring
        _ = (|eta| + 2 * |h⁻¹|) * ‖u‖ := by ring)

@[simp] theorem wholeLineBUCRawSpatialDifferenceQuotientCLM_coe
    (eta h : ℝ) (u : WholeLineBUC) :
    (wholeLineBUCRawSpatialDifferenceQuotientCLM eta h u).1 =
      rawSpatialDifferenceQuotient eta h u.1 := by
  funext x
  change (eta • u + h⁻¹ • (wholeLineBUCTranslate h u - u)).1 x = _
  simp [rawSpatialDifferenceQuotient, spatialDifferenceQuotient,
    div_eq_mul_inv, smul_eq_mul]
  ring





/-- Value moving heat flow commutes with the raw quotient, in the named raw
interface. -/
theorem rawSpatialDifferenceQuotient_movingFrameHeatOp
    {t : ℝ} (ht : 0 < t) (c h eta : ℝ)
    (u : WholeLineBUC) (x : ℝ) :
    rawSpatialDifferenceQuotient eta h
        (movingFrameHeatOp c t u.1) x =
      movingFrameHeatOp c t
        (rawSpatialDifferenceQuotient eta h u.1) x := by
  exact rawSpatialDifferenceQuotient_movingFrameHeatOp_buc
    ht c h eta u x

/-- Gradient moving heat flow commutes with the raw quotient. -/
theorem rawSpatialDifferenceQuotient_movingFrameHeatGradOp
    {t : ℝ} (ht : 0 < t) (c h eta : ℝ)
    (u : WholeLineBUC) (x : ℝ) :
    rawSpatialDifferenceQuotient eta h
        (movingFrameHeatGradOp c t u.1) x =
      movingFrameHeatGradOp c t
        (rawSpatialDifferenceQuotient eta h u.1) x := by
  exact rawSpatialDifferenceQuotient_movingFrameHeatGradOp_buc
    ht c h eta u x


end Chemotaxis.Paper1
