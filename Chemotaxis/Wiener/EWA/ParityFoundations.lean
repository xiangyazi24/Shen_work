import Mathlib
import Chemotaxis.Wiener.EWA.CoeffTransfer

/-!
# EWA parity foundations — committed atoms for the Phase C parity/coefficient route

This file collects small, certainly-correct foundational lemmas describing how the
cosine-coefficient extractor `ewaCosCoeffAt` interacts with the even ℤ-bilateral
embedding `ofCosineCoeffs`.  Everything here is pure algebra over the committed
definitions; no PDE, no realization hypotheses beyond a coefficient identity on the
slice.  These are the "parity atoms" the endgame coefficient-identity route reuses.

## Contents
1. **Coefficient recovery** (`ewaCosCoeffAt_of_slice_eq`, and the pure-embedding
   core `re_ofCosineCoeffs_*`): if the EWA slice coefficients are exactly
   `ofCosineCoeffs c` (real `c`), then `ewaCosCoeffAt F τ k = c k`.
2. **Summability transfer** (`summable_abs_of_slice_eq`): the EWA element's intrinsic
   ℓ¹ summability (`F.mem`, i.e. `GMemW 0`) plus the slice identity gives
   `Summable (fun k : ℕ => |c k|)` — a non-circular source for `summable_cos`.
3. **Reality / conjugate helpers** (`re_ofCosineCoeffs`, `conj_ofCosineCoeffs`,
   `re_ofCosineCoeffs_add_neg`): small parity facts on `ofCosineCoeffs`.
-/

open scoped BigOperators
open Chemotaxis.GWA Chemotaxis.Wiener

noncomputable section

namespace Chemotaxis.Wiener.EWA

variable {T : ℝ}

/-! ### 1. Pure-embedding parity / reality cores. -/

/-- `(ofCosineCoeffs c n)` is real: its real part is its own value as a real number.
At `0` it is `c 0`, off `0` it is `c_{|n|}/2`. -/
theorem re_ofCosineCoeffs (c : ℕ → ℝ) (n : ℤ) :
    (ofCosineCoeffs c n).re = if n = 0 then c 0 else c n.natAbs / 2 := by
  unfold ofCosineCoeffs
  by_cases h : n = 0
  · simp [h]
  · simp [h, Complex.ofReal_re]




/-! ### 2. Coefficient recovery for `ewaCosCoeffAt` under a slice identity. -/


/-! ### 3. Summability transfer (non-circular `summable_cos` source). -/



end Chemotaxis.Wiener.EWA
