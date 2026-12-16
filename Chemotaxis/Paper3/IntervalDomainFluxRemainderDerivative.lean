/- Exact seven-term derivative estimate for the eliminated flux remainder. -/
import Chemotaxis.Paper3.IntervalDomainEliminatedNonlinearity

namespace Chemotaxis.Paper3

open Real

noncomputable section

/-- Derivative of the three-term eliminated flux remainder when `m = 1`.
The arguments represent `w, w_x, z1_x, z1_xx, z2_x, z2_xx,
q-qStar, q_x, z_x, z_xx`. -/
def paper3EliminatedFluxRemainderDerivativeValue
    (uStar qStar w wx z1x z1xx z2x z2xx qDiff qx zx zxx : ℝ) : ℝ :=
  wx * qStar * z1x + w * qStar * z1xx +
    wx * qStar * z2x + (uStar + w) * qStar * z2xx +
      wx * qDiff * zx + (uStar + w) * qx * zx +
        (uStar + w) * qDiff * zxx

/-- Three-term physical flux remainder written as functions of space. -/
def paper3EliminatedFluxRemainderThreeTermProfile
    (uStar qStar : ℝ)
    (w z1x z2x q zx : ℝ → ℝ) (x : ℝ) : ℝ :=
  w x * qStar * z1x x +
    (uStar + w x) * qStar * z2x x +
      (uStar + w x) * (q x - qStar) * zx x

/-- Exact product-rule derivative of the three-term eliminated remainder. -/
theorem paper3EliminatedFluxRemainderThreeTermProfile_hasDerivAt
    {uStar qStar x w0 wx0 z1x0 z1xx0 z2x0 z2xx0 q0 qx0 zx0 zxx0 : ℝ}
    {w z1x z2x q zx : ℝ → ℝ}
    (hw : HasDerivAt w wx0 x)
    (hz1 : HasDerivAt z1x z1xx0 x)
    (hz2 : HasDerivAt z2x z2xx0 x)
    (hq : HasDerivAt q qx0 x)
    (hz : HasDerivAt zx zxx0 x)
    (hw0 : w x = w0) (hz1x0 : z1x x = z1x0)
    (hz2x0 : z2x x = z2x0) (hq0 : q x = q0) (hzx0 : zx x = zx0) :
    HasDerivAt
      (paper3EliminatedFluxRemainderThreeTermProfile
        uStar qStar w z1x z2x q zx)
      (paper3EliminatedFluxRemainderDerivativeValue
        uStar qStar w0 wx0 z1x0 z1xx0 z2x0 z2xx0
          (q0 - qStar) qx0 zx0 zxx0) x := by
  unfold paper3EliminatedFluxRemainderThreeTermProfile
    paper3EliminatedFluxRemainderDerivativeValue
  refine (((hw.mul_const qStar).mul hz1).add
      ((((hasDerivAt_const x uStar).add hw).mul_const qStar).mul hz2) |>.add
        ((((hasDerivAt_const x uStar).add hw).mul
          (hq.sub_const qStar)).mul hz)).congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, hw0, hz1x0, hz2x0, hq0, hzx0]
  ring




/-- Route-(a) constants: the three second-derivative factors remain in `L²`
instead of being replaced by false pointwise `C²` bounds. -/
structure EliminatedFluxDerivativeExpansionBounds where
  M : ℝ
  L : ℝ
  U : ℝ
  Cz1x : ℝ
  Cz2x : ℝ
  Cq : ℝ
  Cqx : ℝ
  Czx : ℝ
  M_nonneg : 0 ≤ M
  M_le_one : M ≤ 1
  L_nonneg : 0 ≤ L
  L_le_M : L ≤ M
  U_nonneg : 0 ≤ U
  Cz1x_nonneg : 0 ≤ Cz1x
  Cz2x_nonneg : 0 ≤ Cz2x
  Cq_nonneg : 0 ≤ Cq
  Cqx_nonneg : 0 ≤ Cqx
  Czx_nonneg : 0 ≤ Czx

def eliminatedFluxDerivativeExpansionConstant
    (H : EliminatedFluxDerivativeExpansionBounds) (qStar : ℝ) : ℝ :=
  |qStar| * H.Cz1x + |qStar| * H.Cz2x +
    H.Cq * H.Czx + H.U * H.Cqx * H.Czx

theorem eliminatedFluxDerivativeExpansionConstant_nonneg
    (H : EliminatedFluxDerivativeExpansionBounds) (qStar : ℝ) :
    0 ≤ eliminatedFluxDerivativeExpansionConstant H qStar := by
  unfold eliminatedFluxDerivativeExpansionConstant
  have h1 : 0 ≤ |qStar| * H.Cz1x :=
    mul_nonneg (abs_nonneg _) H.Cz1x_nonneg
  have h2 : 0 ≤ |qStar| * H.Cz2x :=
    mul_nonneg (abs_nonneg _) H.Cz2x_nonneg
  have h3 : 0 ≤ H.Cq * H.Czx :=
    mul_nonneg H.Cq_nonneg H.Czx_nonneg
  have h4 : 0 ≤ H.U * H.Cqx * H.Czx :=
    mul_nonneg (mul_nonneg H.U_nonneg H.Cqx_nonneg) H.Czx_nonneg
  exact add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4

private theorem abs_seven_sum_le
    (a b c d e f g : ℝ) :
    |a + b + c + d + e + f + g| ≤
      |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
  calc
    |a + b + c + d + e + f + g| ≤ |a + b + c + d + e + f| + |g| :=
      abs_add_le _ _
    _ ≤ (|a + b + c + d + e| + |f|) + |g| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ ((|a + b + c + d| + |e|) + |f|) + |g| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ (((|a + b + c| + |d|) + |e|) + |f|) + |g| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ ((((|a + b| + |c|) + |d|) + |e|) + |f|) + |g| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
      have hab := abs_add_le a b
      linarith

/-- Route-(a) pointwise majorant.  Only the bounded factors are absorbed into
the quadratic constant; `z1xx`, `z2xx`, and `zxx` are left as `L²` factors. -/
theorem paper3EliminatedFluxRemainderDerivativeValue_fluxExpansion
    (H : EliminatedFluxDerivativeExpansionBounds)
    {uStar qStar w wx z1x z1xx z2x z2xx qDiff qx zx zxx : ℝ}
    (hw : |w| ≤ H.M) (hwx : |wx| ≤ H.M)
    (hu : |uStar + w| ≤ H.U)
    (hz1x : |z1x| ≤ H.Cz1x * H.L)
    (hz2x : |z2x| ≤ H.Cz2x * H.M * H.L)
    (hqDiff : |qDiff| ≤ H.Cq * H.L)
    (hqx : |qx| ≤ H.Cqx * H.L)
    (hzx : |zx| ≤ H.Czx * H.L) :
    |paper3EliminatedFluxRemainderDerivativeValue
        uStar qStar w wx z1x z1xx z2x z2xx qDiff qx zx zxx| ≤
      eliminatedFluxDerivativeExpansionConstant H qStar * H.M * H.L +
        |qStar| * H.M * |z1xx| +
        H.U * |qStar| * |z2xx| +
        H.U * H.Cq * H.L * |zxx| := by
  have hM0 := H.M_nonneg
  have hL0 := H.L_nonneg
  have hU0 := H.U_nonneg
  have hz1c0 := H.Cz1x_nonneg
  have hz2c0 := H.Cz2x_nonneg
  have hq0 := H.Cq_nonneg
  have hqx0 := H.Cqx_nonneg
  have hzx0 := H.Czx_nonneg
  have hL1 : H.L ≤ 1 := H.L_le_M.trans H.M_le_one
  have hMM : H.M * H.M ≤ H.M := by
    calc
      H.M * H.M ≤ H.M * 1 :=
        mul_le_mul_of_nonneg_left H.M_le_one H.M_nonneg
      _ = H.M := mul_one _
  have hLL : H.L * H.L ≤ H.M * H.L :=
    mul_le_mul_of_nonneg_right H.L_le_M H.L_nonneg
  have hMLL : H.M * H.L * H.L ≤ H.M * H.L := by
    nlinarith [mul_nonneg H.M_nonneg H.L_nonneg]
  have h1 : |wx * qStar * z1x| ≤
      (|qStar| * H.Cz1x) * H.M * H.L := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ H.M * |qStar| * (H.Cz1x * H.L) := by gcongr
      _ = _ := by ring
  have h2 : |w * qStar * z1xx| ≤ |qStar| * H.M * |z1xx| := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ H.M * |qStar| * |z1xx| := by gcongr
      _ = _ := by ring
  have h3 : |wx * qStar * z2x| ≤
      (|qStar| * H.Cz2x) * H.M * H.L := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ H.M * |qStar| * (H.Cz2x * H.M * H.L) := by gcongr
      _ = (|qStar| * H.Cz2x) * (H.M * H.M) * H.L := by ring
      _ ≤ (|qStar| * H.Cz2x) * H.M * H.L := by
        gcongr
  have h4 : |(uStar + w) * qStar * z2xx| ≤
      H.U * |qStar| * |z2xx| := by
    rw [abs_mul, abs_mul]
    gcongr
  have h5 : |wx * qDiff * zx| ≤
      (H.Cq * H.Czx) * H.M * H.L := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ H.M * (H.Cq * H.L) * (H.Czx * H.L) := by gcongr
      _ = (H.Cq * H.Czx) * (H.M * H.L * H.L) := by ring
      _ ≤ (H.Cq * H.Czx) * (H.M * H.L) :=
        mul_le_mul_of_nonneg_left hMLL
          (mul_nonneg H.Cq_nonneg H.Czx_nonneg)
      _ = _ := by ring
  have h6 : |(uStar + w) * qx * zx| ≤
      (H.U * H.Cqx * H.Czx) * H.M * H.L := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ H.U * (H.Cqx * H.L) * (H.Czx * H.L) := by gcongr
      _ = (H.U * H.Cqx * H.Czx) * (H.L * H.L) := by ring
      _ ≤ (H.U * H.Cqx * H.Czx) * (H.M * H.L) :=
        mul_le_mul_of_nonneg_left hLL
          (mul_nonneg (mul_nonneg H.U_nonneg H.Cqx_nonneg) H.Czx_nonneg)
      _ = _ := by ring
  have h7 : |(uStar + w) * qDiff * zxx| ≤
      H.U * H.Cq * H.L * |zxx| := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ H.U * (H.Cq * H.L) * |zxx| := by gcongr
      _ = _ := by ring
  unfold paper3EliminatedFluxRemainderDerivativeValue
  have hsum := abs_seven_sum_le
    (wx * qStar * z1x) (w * qStar * z1xx)
    (wx * qStar * z2x) ((uStar + w) * qStar * z2xx)
    (wx * qDiff * zx) ((uStar + w) * qx * zx)
    ((uStar + w) * qDiff * zxx)
  unfold eliminatedFluxDerivativeExpansionConstant
  linarith




end

end Chemotaxis.Paper3
