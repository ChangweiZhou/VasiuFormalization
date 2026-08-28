import RequestProject.Verified.TwoGroupTower
import Mathlib

/-!
# Stage rings, adjacent maps and stage sections of the `2`-group tower
(protocol §3–§5, Phase I)

This file turns the *verified* invariant-ring tower `TwoGroupTower` of
`RequestProject/Verified/TwoGroupTower.lean` into an actual chain of ring
extensions with compatible maps, as required by Phase I of the going-up program
(`Va2_2003.tex` §6.8 / `GST_src/ST.tex` §8.2).

The earlier `TwoGroupTower.invRing i : Subring B` records the stage as a subring
only.  Here we provide:

* `StageRing T i` (protocol §3) — a name for the `i`-th stage `A_i = B^{H_i}`.
* `stageIncl T i : A_i →+* B` — the inclusion of a stage into `B`.
* `adjacentHom T hi : A_i →+* A_{i+1}` (protocol §3) — the adjacent inclusion,
  built from the *derived* monotonicity `T.invRing_mono`, **not** stored as an
  unexplained field.
* `stageIncl_comp_adjacentHom` (protocol §3) — compatibility of the two
  inclusions into `B`: `A_i → A_{i+1} → B` equals `A_i → B`.
* `lastEquiv T : A_n ≃+* B` and `zeroEquiv T : A_0 ≃+* B^G` (protocol §4) — the
  tower endpoints as ring equivalences (avoiding awkward subtype equalities).
* `stageSection sec T i : A_i →+* V` (protocol §5) — the restriction of a global
  section `sec : B →+* V` to each stage, and `stageSection_comp_adjacentHom`, the
  compatibility `s_{i+1}|_{A_i} = s_i`.

Everything here is derived; no conclusion is stored as a structure field.
-/

namespace VasiuICM.Verified

namespace TwoGroupTower

variable {B G : Type*} [CommRing B] [Group G] [Finite G] [MulSemiringAction G B]

/-- **The `i`-th stage ring** `A_i = B^{H_i}` (protocol §3).

A name for the invariant subring `T.invRing i`, viewed as the carrier of the
`i`-th stage of Vasiu's tower.  Being an `abbrev`, it is definitionally the
subring `T.invRing i`, so all subring API applies. -/
abbrev StageRing (T : TwoGroupTower B G) (i : ℕ) : Subring B := T.invRing i

/-- **Inclusion of a stage into `B`**: `A_i ↪ B` (protocol §3).

The canonical subring inclusion `B^{H_i} → B`. -/
def stageIncl (T : TwoGroupTower B G) (i : ℕ) : StageRing T i →+* B :=
  (T.invRing i).subtype

/-- **The adjacent stage map** `A_i → A_{i+1}` (protocol §3).

The inclusion of the smaller invariant ring `A_i = B^{H_i}` into the larger
`A_{i+1} = B^{H_{i+1}}`, built from the *derived* monotonicity theorem
`T.invRing_mono` (itself from `H_{i+1} ≤ H_i`).  This is the actual algebra map
of the tower, not a stored field. -/
def adjacentHom (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n) :
    StageRing T i →+* StageRing T (i + 1) :=
  Subring.inclusion (T.invRing_mono hi)

/-- **Compatibility of the stage inclusions into `B`** (protocol §3).

The composite `A_i → A_{i+1} → B` equals the direct inclusion `A_i → B`: both are
the underlying subring inclusion. -/
theorem stageIncl_comp_adjacentHom (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n) :
    (stageIncl T (i + 1)).comp (adjacentHom T hi) = stageIncl T i := by
  ext x; rfl

@[simp]
theorem stageIncl_adjacentHom_apply (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    (x : StageRing T i) :
    stageIncl T (i + 1) (adjacentHom T hi x) = stageIncl T i x := rfl

/-- **Bottom endpoint as an equivalence** `A_n ≃+* B` (protocol §4).

Since `H_n = ⊥`, the top stage `A_n = B^{H_n}` is all of `B`; we package this as a
ring equivalence rather than forcing a subtype equality. -/
def lastEquiv (T : TwoGroupTower B G) : StageRing T T.n ≃+* B :=
  (RingEquiv.subringCongr T.invRing_last).trans Subring.topEquiv

/-- **Top endpoint as an equivalence** `A_0 ≃+* B^G` (protocol §4).

Since `H_0 = ⊤`, the base stage `A_0 = B^{H_0}` coincides with the invariant base
`B^G`; packaged as a ring equivalence. -/
def zeroEquiv (T : TwoGroupTower B G) :
    StageRing T 0 ≃+* FixedPoints.subring B G :=
  RingEquiv.subringCongr T.invRing_zero

@[simp]
theorem lastEquiv_apply (T : TwoGroupTower B G) (x : StageRing T T.n) :
    (lastEquiv T x : B) = stageIncl T T.n x := rfl

section StageSection

variable {V : Type*} [CommRing V]

/-- **Restriction of a global section to a stage** `s_i : A_i →+* V` (protocol §5).

Given a global section `sec : B →+* V` (e.g. selecting the Witt branch), its
restriction to the `i`-th stage `A_i = B^{H_i}` is the composite with the stage
inclusion. -/
def stageSection (sec : B →+* V) (T : TwoGroupTower B G) (i : ℕ) :
    StageRing T i →+* V :=
  sec.comp (stageIncl T i)

/-- **Compatibility of stage sections** `s_{i+1}|_{A_i} = s_i` (protocol §5).

Restricting the `(i+1)`-st stage section along the adjacent map `A_i → A_{i+1}`
recovers the `i`-th stage section. -/
theorem stageSection_comp_adjacentHom (sec : B →+* V) (T : TwoGroupTower B G)
    {i : ℕ} (hi : i < T.n) :
    (stageSection sec T (i + 1)).comp (adjacentHom T hi) = stageSection sec T i := by
  ext x; rfl

@[simp]
theorem stageSection_adjacentHom_apply (sec : B →+* V) (T : TwoGroupTower B G)
    {i : ℕ} (hi : i < T.n) (x : StageRing T i) :
    stageSection sec T (i + 1) (adjacentHom T hi x) = stageSection sec T i x := rfl

/-- **The top stage section is the global section** (protocol §5).

Under the endpoint equivalence `A_n ≃+* B`, the top stage section `s_n` agrees
with the original global section `sec`. -/
theorem stageSection_last (sec : B →+* V) (T : TwoGroupTower B G) :
    stageSection sec T T.n = sec.comp (lastEquiv T : StageRing T T.n →+* B) := by
  ext x; rfl

end StageSection

end TwoGroupTower

end VasiuICM.Verified
