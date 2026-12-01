/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two lower bounds for the expanded chemotaxis term

Here `U`, `Ux`, `V`, `Vx` stand for the values of `u`, `u_x`, `v`, `v_x` at one
point.
-/

namespace ShenWork.SlowChemotaxis

/-- The expanded form of `(u^m v_x (1+v)^(-β))_x`. -/
noncomputable def fluxDivergence (m β μ ν γ U Ux V Vx : ℝ) : ℝ :=
  (m * U ^ (m - 1) * Ux) * Vx * (1 + V) ^ (-β) +
    U ^ m * (μ * V - ν * U ^ γ) * (1 + V) ^ (-β) -
    β * U ^ m * Vx ^ 2 * (1 + V) ^ (-β - 1)

variable {m β μ ν γ U Ux V Vx : ℝ}

/-- An upper bound for minus the chemotaxis term when `0 < u ≤ M`, `|v_x| ≤ S`, `u_x ≥ 0`
and `u^(m-1) u_x ≤ D`.  It does not use the sign of `v_x`. -/
theorem neg_fluxDivergence_le {M S D : ℝ}
    (hm : 0 < m) (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hU : 0 < U) (hUM : U ≤ M) (hV : 0 ≤ V) (hVx : |Vx| ≤ S)
    (hUx : 0 ≤ Ux) (hD : U ^ (m - 1) * Ux ≤ D) :
    -fluxDivergence m β μ ν γ U Ux V Vx ≤
      m * D * S + M ^ m * (ν * M ^ γ) + β * M ^ m * S ^ 2 := by
  have hbase : 1 ≤ 1 + V := by linarith
  have hf0 : 0 ≤ (1 + V) ^ (-β) := Real.rpow_nonneg (by linarith) _
  have hf1 : (1 + V) ^ (-β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
  have hg0 : 0 ≤ (1 + V) ^ (-β - 1) := Real.rpow_nonneg (by linarith) _
  have hg1 : (1 + V) ^ (-β - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
  have hS : 0 ≤ S := (abs_nonneg _).trans hVx
  have hM : 0 ≤ M := hU.le.trans hUM
  have hUm : U ^ m ≤ M ^ m := Real.rpow_le_rpow hU.le hUM hm.le
  have hUm0 : 0 ≤ U ^ m := Real.rpow_nonneg hU.le _
  have hUγ : U ^ γ ≤ M ^ γ := Real.rpow_le_rpow hU.le hUM hγ
  have hUγ0 : 0 ≤ U ^ γ := Real.rpow_nonneg hU.le _
  have hG0 : 0 ≤ U ^ (m - 1) * Ux := mul_nonneg (Real.rpow_nonneg hU.le _) hUx
  have h1 : -((m * U ^ (m - 1) * Ux) * Vx * (1 + V) ^ (-β)) ≤ m * D * S := by
    calc -((m * U ^ (m - 1) * Ux) * Vx * (1 + V) ^ (-β))
        = (m * (U ^ (m - 1) * Ux)) * ((-Vx) * (1 + V) ^ (-β)) := by ring
      _ ≤ (m * (U ^ (m - 1) * Ux)) * S := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hm.le hG0)
          calc (-Vx) * (1 + V) ^ (-β) ≤ S * (1 + V) ^ (-β) :=
                mul_le_mul_of_nonneg_right ((neg_le_abs Vx).trans hVx) hf0
            _ ≤ S * 1 := mul_le_mul_of_nonneg_left hf1 hS
            _ = S := mul_one S
      _ ≤ m * D * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hm.le) hS
  have h2 : -(U ^ m * (μ * V - ν * U ^ γ) * (1 + V) ^ (-β)) ≤
      M ^ m * (ν * M ^ γ) := by
    calc -(U ^ m * (μ * V - ν * U ^ γ) * (1 + V) ^ (-β))
        = U ^ m * (1 + V) ^ (-β) * (ν * U ^ γ) -
            U ^ m * (1 + V) ^ (-β) * (μ * V) := by ring
      _ ≤ U ^ m * (1 + V) ^ (-β) * (ν * U ^ γ) :=
          sub_le_self _ (mul_nonneg (mul_nonneg hUm0 hf0) (mul_nonneg hμ hV))
      _ ≤ M ^ m * (ν * M ^ γ) := by
          refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hUγ hν)
            (mul_nonneg hν hUγ0) (Real.rpow_nonneg hM _)
          calc U ^ m * (1 + V) ^ (-β) ≤ U ^ m * 1 :=
                mul_le_mul_of_nonneg_left hf1 hUm0
            _ ≤ M ^ m := by rw [mul_one]; exact hUm
  have hVx2 : Vx ^ 2 ≤ S ^ 2 := sq_le_sq' (abs_le.mp hVx).1 (abs_le.mp hVx).2
  have h3 : β * U ^ m * Vx ^ 2 * (1 + V) ^ (-β - 1) ≤ β * M ^ m * S ^ 2 := by
    calc β * U ^ m * Vx ^ 2 * (1 + V) ^ (-β - 1)
        ≤ β * U ^ m * Vx ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hg1
            (mul_nonneg (mul_nonneg hβ hUm0) (sq_nonneg _))
      _ = β * U ^ m * Vx ^ 2 := mul_one _
      _ ≤ β * M ^ m * S ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hUm hβ) hVx2 (sq_nonneg _)
            (mul_nonneg hβ (Real.rpow_nonneg hM _))
  unfold fluxDivergence
  linarith

/-- If `u_x, v_x ≥ 0`, `v ≤ V₁`, `2κ ≤ μ v - ν u^γ` and `β v_x² ≤ κ`, then the chemotaxis
term is at least `(1 + V₁)^(-β) κ u^m`. -/
theorem le_fluxDivergence {V₁ κ : ℝ}
    (hm : 0 < m) (hβ : 0 ≤ β) (hκ : 0 ≤ κ)
    (hU : 0 < U) (hV : 0 ≤ V) (hV₁ : V ≤ V₁) (hUx : 0 ≤ Ux) (hVx : 0 ≤ Vx)
    (hsource : 2 * κ ≤ μ * V - ν * U ^ γ) (hgrad : β * Vx ^ 2 ≤ κ) :
    U ^ m * ((1 + V₁) ^ (-β) * κ) ≤ fluxDivergence m β μ ν γ U Ux V Vx := by
  have hbase : 1 ≤ 1 + V := by linarith
  have hf0 : 0 ≤ (1 + V) ^ (-β) := Real.rpow_nonneg (by linarith) _
  have hfV : (1 + V₁) ^ (-β) ≤ (1 + V) ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hgf : (1 + V) ^ (-β - 1) ≤ (1 + V) ^ (-β) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  have hUm0 : 0 ≤ U ^ m := Real.rpow_nonneg hU.le _
  have h1 : 0 ≤ (m * U ^ (m - 1) * Ux) * Vx * (1 + V) ^ (-β) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hm.le
      (Real.rpow_nonneg hU.le _)) hUx) hVx) hf0
  have hb : 0 ≤ β * Vx ^ 2 := mul_nonneg hβ (sq_nonneg _)
  have h2 : (1 + V₁) ^ (-β) * κ ≤
      (μ * V - ν * U ^ γ) * (1 + V) ^ (-β) - β * Vx ^ 2 * (1 + V) ^ (-β - 1) := by
    calc (1 + V₁) ^ (-β) * κ ≤ (1 + V) ^ (-β) * κ :=
          mul_le_mul_of_nonneg_right hfV hκ
      _ = 2 * κ * (1 + V) ^ (-β) - κ * (1 + V) ^ (-β) := by ring
      _ ≤ (μ * V - ν * U ^ γ) * (1 + V) ^ (-β) -
            β * Vx ^ 2 * (1 + V) ^ (-β - 1) := by
          refine sub_le_sub (mul_le_mul_of_nonneg_right hsource hf0) ?_
          exact (mul_le_mul_of_nonneg_left hgf hb).trans
            (mul_le_mul_of_nonneg_right hgrad hf0)
  have h3 := mul_le_mul_of_nonneg_left h2 hUm0
  unfold fluxDivergence
  linarith

end ShenWork.SlowChemotaxis

#print axioms ShenWork.SlowChemotaxis.neg_fluxDivergence_le
#print axioms ShenWork.SlowChemotaxis.le_fluxDivergence
