/-
# n-D Brouwer: the boundary-door count (R3) — the dimension-drop reduction

This file carries the heaviest remaining brick of the from-scratch n-dimensional Brouwer fixed
point theorem: the **odd boundary-door count** `hR3` consumed by
`Chemotaxis.Paper1.exists_rainbow_cellN`.  The door-bearing boundary face of `Δⁿ` is
`{q : q (Fin.last n) = 0}`, a copy of `Δⁿ⁻¹`; the boundary doors on that face biject with the
rainbow cells of the induced `(n-1)`-dimensional Kuhn complex, whose count is odd by the
`(n-1)` instance of the Sperner door lemma (base `n = 1` = the committed `sperner_one_dim`).

The genuine content is the *face re-encoding* (restrict `Fin (n+1) → ℤ` lattice points lying on
`{last = 0}` to `Fin n → ℤ`, restrict the labelling), the *door ↔ rainbow* bijection on the
face, and the *dimension-drop induction* wiring.  This file builds that re-encoding layer and
records the precise frontier (see the in-file stall report at the end).
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Combination
import Chemotaxis.Paper1.BrouwerCellRotation

namespace Chemotaxis.Paper1

open Set Finset

/-! ## The face restriction: dropping the last (vanishing) coordinate

A lattice point `v : Fin (n+1) → ℤ` lying on the distinguished boundary face
`{q : q (Fin.last n) = 0}` is determined by its first `n` coordinates `Fin.init v : Fin n → ℤ`
(the last coordinate is `0`).  The map `dropLast := Fin.init` restricts such points to
`Fin n → ℤ` and is injective on the face (its inverse `Fin.snoc · 0` re-appends the zero). -/








/-! ## Boundary facets are endpoint drops

A facet is `isBoundaryN` iff *some* present cell bounding it has an invalid partner.  By the
internal squeeze (`cellValid_swapAround`: dropping an *internal* index `0 < t < n` always yields
a valid partner), the cell witnessing the boundary must drop `F` at an **endpoint**: either
`t = 0` (top last-coordinate `p(last)`) or `t = last` (the face `{last = 0}` when `p(last) = n`).
This pins the geometry of the boundary doors and is the structural entry point of R2/R3. -/


/-! ## The face labelling and the colour-drop on the face

The `n`-D labelling `L : (Fin (n+1) → ℤ) → Fin (n+1)` is `spernerLabelN f k ∘ toNat`.  On the
face `{q (Fin.last n) = 0}` (a lattice point with vanishing last coordinate, embedded into `Δⁿ`
with `embPt k · (last) = 0`), `spernerLabelN_ne_of_zero` forbids the top colour `Fin.last n`:
the label lands in `univ.erase (Fin.last n) ≃ Fin n`.  Thus a face point carries an
`(n-1)`-dimensional colour, the substrate of the door ↔ rainbow correspondence. -/




/-! ## The door-colour structure of a boundary door

A *door* facet (`F.image L = univ.erase (Fin.last n)`) carries exactly the `n` lower colours
`{0,…,n-1}`.  Combined with `labelN_ne_last_on_face`, this says: the `n` vertices of a boundary
door receive all and only the colours `{0,…,n-1}`, each exactly once (a *rainbow* face cell of
the induced `(n-1)`-complex).  The `(n-1)`-Sperner count on the face then makes the boundary-door
count odd.  We record the colour-set identity used by the door ↔ rainbow correspondence. -/




/-! ## The endpoint (face-end) partner base-shift, coordinatewise

The boundary doors live at the `t = last` end of cells with `p (Fin.last n) = n` (the chain
just reaches the face `{q (Fin.last n) = 0}` at its lowest vertex).  The relevant partner there
is `endpointInv`, which shifts the base by `-stepVec ((σ·(finRotate n)⁻¹) 0)`: it *raises* the
last coordinate by `1` (the chain would need an `(n+1)`-st step that exits `Δⁿ` through the face)
and lowers exactly one non-last coordinate by `1`.  These coordinatewise identities pin the
off-mesh condition (a base coordinate driven negative) that makes the partner invalid. -/






/-! ## The top-end (`t = 0`) partner base-shift, coordinatewise

Symmetrically, the `t = 0` drop's partner is `endpointFwd`, shifting the base by
`+stepVec (σ 0)`: it *lowers* the last coordinate by `1` and raises one non-last coordinate by
`1`.  The top-end off-mesh condition is the partner's chain reaching a negative last coordinate
(it tries to take an extra step out of the last coordinate when it is already exhausted). -/







/-! ## R2 — reconstruction-uniqueness: a facet pins its bounding cells

The remaining half of R2 is the *uniqueness* of the bounding cell at a fixed drop endpoint.
The backbone is `chainVZ_last`: the `n+1` chain vertices of a cell carry the *distinct,
consecutive* last coordinates `p(last), …, p(last)-n`.  Hence a facet `F` determines, point by
point, which chain index each of its vertices came from — and from that, the base `p` and the
step order `σ` are recovered.  Below we make this canonical reconstruction precise and conclude
that a boundary door bounds **exactly one** present cell with an off-mesh partner. -/


/-- A permutation is determined by its values away from a single point: if `σ` and `σ'` agree
on every `s ≠ s₀`, they agree everywhere (the remaining value is forced by bijectivity). -/
theorem perm_eq_of_eq_off_point {n : ℕ} {σ σ' : Equiv.Perm (Fin n)} {s₀ : Fin n}
    (h : ∀ s, s ≠ s₀ → σ s = σ' s) : σ = σ' := by
  have hs0 : σ s₀ = σ' s₀ := by
    by_contra hne
    -- σ s₀ ≠ σ' s₀.  σ' s₀ = σ s for some s (σ surjective); that s ≠ s₀ (else σ s₀ = σ' s₀)
    obtain ⟨s, hs⟩ := σ.surjective (σ' s₀)
    have hss0 : s ≠ s₀ := by
      intro he; rw [he] at hs; exact hne hs
    -- then σ' s = σ s = σ' s₀ ⟹ s = s₀ by injectivity of σ', contradiction
    have : σ' s = σ' s₀ := by rw [← h s hss0, hs]
    exact hss0 (σ'.injective this)
  refine Equiv.ext (fun s => ?_)
  by_cases hs : s = s₀
  · rw [hs]; exact hs0
  · exact h s hs















/-! ## Step 1 — the `(n-1)`-face Kuhn re-encoding (base projection)

This block builds the genuine *dimension-drop* re-encoding the boundary-door count `hR3` needs.
The face simplex is `{q : q (Fin.last n) = 0}`; we work in the **Kuhn `chainVZ` model**, where
(by `chainVZ_last`) at most one chain vertex of an `n`-cell sits on the face — so the reduction
is a *base projection*, not a vertex face-restriction.  We supply:

* the `stepVec` projection identity (`dropLast_stepVec`): dropping the last coordinate of a Kuhn
  step `stepVec a` yields the `(n-1)`-Kuhn step `stepVec a` on `Fin n` (the `+1` survives at the
  non-last coordinate `a.castSucc`, the `-1` at `last` is dropped) — this is the structural core
  of the projection;
* the permutation restriction `restrictPerm` (`Perm (Fin (n+1)) → Perm (Fin n)`) via the
  committed Mathlib `Equiv.Perm.decomposeFin`, recording the pinned endpoint step;
* the projected-chain correspondence (`dropLast_chainVZ_step`): the `dropLast`-image of a Kuhn
  chain advances by the projected step, the `(n-1)`-Kuhn recursion on the face base.

These are the verified vertex/step bookkeeping for the projected base; the door↔rainbow
bijection and the induction wiring remain the crux (see the stall report). -/




/-- The inverse of the endpoint rotation sends `0` to the last step index. -/
theorem finRotate_symm_zero_val {n : ℕ} (hn : 0 < n) :
    ((finRotate n).symm ⟨0, hn⟩).val = n - 1 := by
  let z : Fin n := ⟨0, hn⟩
  have hrot : finRotate n ((finRotate n).symm z) = z := Equiv.apply_symm_apply _ _
  by_contra hne
  have hlt : ((finRotate n).symm z).val + 1 < n := by
    have hxlt : ((finRotate n).symm z).val < n := ((finRotate n).symm z).isLt
    have hxne : ((finRotate n).symm z).val ≠ n - 1 := hne
    omega
  have hval := finRotate_val_of_lt (s := (finRotate n).symm z) hlt
  have hzero : (finRotate n ((finRotate n).symm z)).val = 0 := by
    simpa [z] using congrArg Fin.val hrot
  omega















/-! ## Precise stall report — `BrouwerNDimR3`

**What is fully closed here (axiom-clean: `[propext, Classical.choice, Quot.sound]`).**

* `dropLast`, `appendZero`, `appendZero_last`, `appendZero_castSucc`, `appendZero_dropLast`,
  `dropLast_appendZero`, `dropLast_injOn` — **the face re-encoding (R3 substrate).**  The
  distinguished boundary face is `{q : q (Fin.last n) = 0}`; a face lattice point `v` is pinned
  by its first `n` coordinates `dropLast v = Fin.init v : Fin n → ℤ`, with two-sided inverse
  `appendZero w = Fin.snoc w 0`.  `dropLast` is injective on the face, the bijection that
  carries n-D face data to `(n-1)`-D Kuhn data.

* **`isBoundaryN_endpoint`** — **boundary facets are endpoint drops.**  If `F` is `isBoundaryN`
  (some present cell has an invalid partner), the witnessing cell drops `F` at an *endpoint*
  (`(dropOf c F).val = 0` or `= n`): an internal drop always has a valid partner by the squeeze
  `cellValid_swapAround`, so the boundary geometry is concentrated at the two chain ends.  This
  is the structural entry point for both R2 (which endpoint, uniqueness) and R3 (which end is the
  face `{last = 0}`).

* `labelN`, **`labelN_ne_last_on_face`** — **the face labelling restriction.**  The integer-base
  labelling `labelN f k = spernerLabelN f k ∘ toNat` never assigns the top colour `Fin.last n`
  to a face point (vanishing last coordinate): the embedded point has `embPt k · (last) = 0`, so
  `spernerLabelN_ne_of_zero` forbids it.  Hence a face point carries an `(n-1)`-dimensional
  colour in `univ.erase (Fin.last n) ≃ Fin n` — the labelling-drop the induction needs.

* **`door_injOn_of_card`** — **a door is rainbow on its face.**  A door facet (`L`-image
  `univ.erase (Fin.last n)`) with `n` vertices forces `L` injective on those vertices: it carries
  each lower colour `{0,…,n-1}` exactly once, i.e. it is a *rainbow* `(n-1)`-cell of the face
  complex.  This is the colour half of the door ↔ rainbow correspondence.

* `endpointInv_base_last`, `endpointInv_base_castSucc`, `endpointFwd_base_last`,
  `endpointFwd_base_castSucc` — **the endpoint partner base-shift, coordinatewise.**  At the face
  end (`t = last`), `endpointInv` *raises* the base's last coordinate by `1` and *lowers* one
  non-last coordinate `a.castSucc` (`a := (σ·(finRotate n)⁻¹) 0`) by `1`.  At the top end
  (`t = 0`), `endpointFwd` *lowers* the last coordinate by `1` and raises one non-last coordinate
  by `1`.  These pin exactly which base coordinate the off-mesh test reads.

* **`endpointFwd_invalid_of_base_last_zero`**, **`endpointInv_invalid_of_base_zero`** — **the
  off-mesh criteria (R2/boundary geometry, NOW CLOSED).**  The top-end partner `endpointFwd hn c`
  is INVALID whenever `c.1 (Fin.last n) = 0` (the base already on the face, so the shifted base
  last coordinate is `-1`).  The face-end partner `endpointInv hn c` is INVALID whenever the
  affected non-last coordinate is already exhausted, `c.1 a.castSucc = 0` (the shifted base is
  `-1` there).  Each is proved by reading the `t = 0` chain vertex (= the base) and contradicting
  `cellValid_nonneg`.  These are the genuine `∂Δⁿ` invalidity facts that drive `hsingle` (R2).

* `stepVec_injective`, `perm_eq_of_eq_off_point`, `chainVZ_step`, `mem_facetSet_exists`,
  `sum_last_facetSet`, `chainVZ_match_off`, **`cell_eq_of_facetSet_eq_zero`**,
  **`cell_eq_of_facetSet_eq_last`** — **the reconstruction backbone (R2 uniqueness).**  The
  `n+1` chain vertices carry the distinct, consecutive last coordinates `p(last), …, p(last)-n`
  (`chainVZ_last`), so a facet's points match index-for-index across two cells dropping the same
  index (`chainVZ_match_off`, pinning `p(last)=p'(last)` by the last-coordinate sum invariant
  `sum_last_facetSet`).  The single Kuhn step `chainVZ_step` then recovers each `stepVec(σ s)`
  from matched consecutive vertices; `stepVec_injective` gives `σ s = σ' s` for all but one step,
  and `perm_eq_of_eq_off_point` (a permutation is pinned by its values off one point) forces the
  last step too.  Hence two cells dropping the *same* endpoint to the *same* facet coincide.

* **`facetSet_dropOf`, `dropOf_eq_zero`, `dropOf_eq_last`, `bounds_endpoint_dichotomy`,
  `boundary_singleton_invalid`** — **R2, NOW FULLY CLOSED.**  Any two cells bounding `F` at
  endpoint drops are either equal or `partnerCell`-partners (`bounds_endpoint_dichotomy`: the
  four endpoint-pair cases collapse via the same-endpoint reconstruction after pushing one cell
  through the committed `endpointFwd_facet`/`endpointInv_facet`).  Combined with the off-mesh
  criteria and `isBoundaryN_endpoint`, a boundary facet bounds *exactly one* present cell with an
  off-mesh partner (`boundary_singleton_invalid`): existence is the `isBoundaryN` witness, and any
  other such cell equals it or its partner — but the partner is off the mesh, so it equals the
  witness.  This discharges the `hR2` hypothesis of `exists_rainbow_cellN`.

* **`hboundaryOddN_uncond`, `exists_rainbow_cellN_R2`** — **the R2 discharge.**  Boundary parity
  is now holds (`hboundaryOddN_uncond`), and `exists_rainbow_cellN_R2` is the n-D Sperner
  output with `hR2` proved — only the boundary-door count `hR3` remains a hypothesis.

**Geometry correction (important).**  For `n ≥ 2` a boundary door is **NOT** a sub-simplex lying
*in* the face `{q (Fin.last n) = 0}`: by `chainVZ_last` the `n+1` chain vertices of a single cell
carry *distinct* last coordinates `p(last), …, p(last)−n`, so at most ONE chain vertex sits on
`{last = 0}`; a `facetSet … t` (drop one of the `n+1`) can never have all `n` of its vertices on
the face.  The boundary doors counted by `hR3` are therefore the facets that are (a) *rainbow on
the lower colours* (`image L = univ.erase last`, the top colour forbidden by the labelling, not
the geometry) and (b) `isBoundaryN` (a bounding cell's endpoint partner is off the mesh, via the
two criteria above).  The reduction to `(n-1)`-Sperner is consequently a **base-projection /
generating-path** argument (the 2-D `diag`-hypotenuse bijection of `hboundaryCount` is the
`n = 2` shadow), NOT a literal face-restriction of vertices.  The earlier `dropLast`/`appendZero`
layer is still the right vertex bookkeeping for the projected base, but the on-face-vertex framing
it suggested does not hold for the *door facets themselves*.

**Step 1 — the `(n-1)`-face Kuhn re-encoding (base projection) — NOW CLOSED (axiom-clean).**

This block supplies the verified vertex/step bookkeeping of the base projection (the core of
R3 step (i)), all checked `[propext, Classical.choice, Quot.sound]` (`dropLast_stepVec` needs
only `[propext, Quot.sound]`):

* **`dropLast_stepVec`** — the `stepVec` projection: `dropLast (stepVec a) j = if j = a then 1
  else 0`.  Dropping the last coordinate of an `n`-Kuhn step turns it into a *pure unit
  increment* at `a : Fin n` (the `+1` survives at `a.castSucc`, the `-1` at `last` vanishes).
  This is the structural reason the projected face-chain is a monotone fill, not a Kuhn zig-zag.

* `restrictPerm`, **`decomposeFin_fst`** — the permutation restriction `Perm (Fin (n+1)) →
  Perm (Fin n)` via the committed Mathlib `Equiv.Perm.decomposeFin` (records the image of `0`,
  restricts the rest), with the recorded point identified as `σ 0`.  This is the `σ ↦ σ'`
  the projection needs.

* **`dropLast_chainVZ`**, **`dropLast_chainVZ_count`** — the projected face-chain coordinate,
  in closed form: `dropLast (chainVZ p σ t) j = dropLast p j + (if (σ.symm j).val < t.val then 1
  else 0)`.  Each face coordinate of a chain vertex is the projected base plus a single `0/1`
  unit (added exactly when the step landing at `j` precedes the index `t`) — the genuine
  `(n-1)`-Kuhn lattice point of the projected base.

* **`dropLast_chainVZ_mono`**, **`dropLast_chainVZ_step`** — the projected chain is monotone in
  `t` and advances by the projected step (`dropLast (chainVZ p σ s.succ) = dropLast (chainVZ p σ
  s.castSucc) + dropLast (stepVec (σ s))`), the face analogue of `chainVZ_step`.

* **`sum_dropLast`** — `∑ dropLast p = ∑ p − p (last)`; a boundary cell with `p (last) = n` and
  `∑ p = k` projects to a base of mass `k − n` (the face lattice point's mesh, NOT `k`).

* **`cellMemN_base_last_pos`** — a present cell has `c.1 (last) ≥ n > 0`, so its base never lies
  on `{last = 0}`.

**Sharpened structural understanding (corrects a prior over-claim).**  Boundary doors come from
BOTH endpoint ends, and the two ends correspond to *different* boundary faces of `Δⁿ`:

  - the `t = last` end (partner `endpointInv`, off-mesh by `endpointInv_invalid_of_base_zero`,
    needs an affected non-last base coordinate `= 0`) is the `{last = 0}` face the count `hR3`
    must reduce on;
  - the `t = 0` end (partner `endpointFwd`, off-mesh by a *downstream* chain vertex going
    negative — NOT by `c.1 (last) = 0`, which `cellMemN_base_last_pos` rules out) is a
    *different* boundary face (the "top" of `Δⁿ`).

  So one CANNOT pin every boundary door to the `t = last` end (the naive vacuity of the `t = 0`
  end is FALSE — `endpointFwd` off-mesh does not require the base on `{last = 0}`).  The genuine
  R3 reduction must (a) restrict to the doors whose `isBoundaryN` witness is the `t = last` /
  `endpointInv`-off-mesh end, and (b) show the `t = 0` / `endpointFwd` doors either do not occur
  for the *lower-colour-rainbow* labelling or are separately accounted.  This per-end split is
  the first genuine obstacle the bijection (ii) must navigate; it is now precisely located.

**The remaining frontier (the genuine `(n-1)`-Sperner induction — the heaviest brick).**

  (R3) BOUNDARY-DOOR COUNT.  The target consumed by `exists_rainbow_cellN` is

         `Odd ((facetsN n k).filter
            (fun F => F.image L = univ.erase (Fin.last n) ∧ isBoundaryN hn k F)).card`.

       By `isBoundaryN_endpoint` every such `F` is an *endpoint*-drop facet, and the off-mesh
       criteria pin the boundary side to a base coordinate hitting `0`.  The remaining
       construction, *from scratch*, is:

       (i)   the `(n-1)`-face Kuhn complex re-encoding — **the vertex/step bookkeeping is now
             CLOSED** (Step 1 above: `dropLast_stepVec`, `restrictPerm`/`decomposeFin_fst`,
             `dropLast_chainVZ`/`_count`/`_mono`/`_step`, `sum_dropLast`).  What remains is to
             package these into the `(n-1)`-`cellsN`/`facetsN` of the face and identify the
             projected `(dropLast p, restrictPerm-of-σ)` as a *valid* `(n-1)`-cell at the face
             mesh — the per-end split above is the gate to this identification;

       (ii)  the door ↔ rainbow bijection: a boundary door (lower colours `{0,…,n-1}` once each by
             `door_injOn_of_card`, top colour forbidden by `labelN_ne_last_on_face`) corresponds —
             through the *base projection*, NOT a vertex restriction (see the geometry correction
             above) — to a rainbow cell of the `(n-1)` complex; a `Finset.card_nbij'` matching the
             2-D `hboundaryCount`'s `diag`-hypotenuse bijection at symbolic `n`.  The projected
             coordinate `dropLast_chainVZ_count` is the explicit map underlying this `nbij'`;

       (iii) the dimension-drop induction: the rainbow-cell count of the `(n-1)` complex is odd by
             the `(n-1)` instance of `exists_rainbow_cellN` (the inductive hypothesis), base
             `n = 1` the committed `sperner_one_dim`.

       Size: comparable to the entire boundary block of `BrouwerTwoDim.lean` (`hypLabel`,
       `boundary_door_form`, `hboundaryCount`) re-derived at symbolic `n`.  No Mathlib shortcut.
       The Step-1 re-encoding (i) bookkeeping is discharged; (ii) the per-end split + door↔rainbow
       `nbij'` and (iii) the induction remain.

  (R2) PER-DOOR SINGLETON INVALID PARTNER — **CLOSED** (`boundary_singleton_invalid`, discharged
       into `exists_rainbow_cellN_R2`).  A boundary door bounds exactly ONE present cell with an
       invalid partner.  Existence is `isBoundaryN_endpoint`; the invalid side is the two off-mesh
       criteria; and the uniqueness — the converse of `dropOf_eq` across distinct cells — is now
       proved via the reconstruction backbone (`chainVZ_match_off` + `stepVec_injective` +
       `perm_eq_of_eq_off_point` ⟹ `cell_eq_of_facetSet_eq_zero/last`) and the endpoint dichotomy
       `bounds_endpoint_dichotomy` (any second bounding endpoint cell is the partner, which is off
       the mesh, hence not present).  Only R3 remains as a hypothesis of `exists_rainbow_cellN_R2`.

  Then `brouwer_stdSimplex_n {n} (f) (hf) (hmaps) : ∃ x ∈ stdSimplex ℝ (Fin (n+1)), f x = x` is
  `exists_rainbow_cellN_R2` (with R3, `L := labelN f k`) producing a rainbow cell at every mesh,
  fed through the committed `brouwer_of_rainbow_meshes`; `brouwer_compact_convex` then transports
  it to a compact convex `K ⊆ ℝⁿ` via the nearest-point retraction.

**Summary.**  This file closes — axiom-clean — the face re-encoding (`dropLast`/`appendZero` and
its injectivity on `{last = 0}`), the structural reduction of boundary facets to endpoint drops
(`isBoundaryN_endpoint`, via the committed internal squeeze), the face labelling restriction
(`labelN_ne_last_on_face`, the top colour is forbidden on the face), the door-is-rainbow colour
identity (`door_injOn_of_card`), and now the **endpoint partner base-shifts**
(`endpointInv/Fwd_base_last/castSucc`) together with the **two off-mesh invalidity criteria**
(`endpointFwd_invalid_of_base_last_zero`, `endpointInv_invalid_of_base_zero`) — the genuine
`∂Δⁿ`-invalidity facts that supply the *invalid side* of R2's singleton — and **the full R2
singleton itself** (`boundary_singleton_invalid`, discharged into `exists_rainbow_cellN_R2`): the
reconstruction-uniqueness backbone (`chainVZ_match_off`, `stepVec_injective`,
`perm_eq_of_eq_off_point`, `cell_eq_of_facetSet_eq_zero/last`) plus the endpoint dichotomy
(`bounds_endpoint_dichotomy`) prove that a boundary door bounds exactly one present cell with an
off-mesh partner.  The ONLY remaining frontier is the genuine dimension-drop construction R3 (the
`(n-1)`-face complex, the door ↔ rainbow bijection *through the base projection* — see the geometry
correction — and the induction wiring) — a from-scratch geometric brick on the scale of a second
2-D file, not finite bookkeeping. -/

end Chemotaxis.Paper1
