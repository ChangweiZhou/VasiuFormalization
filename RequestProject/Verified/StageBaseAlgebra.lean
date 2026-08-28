import RequestProject.Verified.TwoGroupTowerAlgebra

/-!
# Base-algebra structure on invariant stages (new-prompt Prompt 4, foundational)

The canonical raw completed stage family of Prompt 4 is built by base-changing
each global invariant stage `A_i = B^{H_i}` along `A → A_p → R`.  For the
inner base change `A_p ⊗_A A_i` even to be typed we need `A_i` to be an
`A`-algebra.  This module supplies exactly that structure, canonically:

* `TwoGroupTower.algebraMap_mem_stage` — the image of `A` in `B` lands in every
  invariant subring `B^{H_i}` (because the `G`-action commutes with the
  `A`-scalar action, `SMulCommClass G A B`, hence fixes the image of `A`);
* `TwoGroupTower.stageBaseHom` / `TwoGroupTower.stageBaseAlgebra` — the induced
  `A`-algebra structure on `StageRing T i`;
* `TwoGroupTower.stageIncl_isScalarTower` — `A → A_i → B` is a scalar tower, i.e.
  the stage inclusion is `A`-linear;
* `TwoGroupTower.stageBaseHom_comp_adjacentHom` — the adjacent stage map is an
  `A`-algebra map (it commutes with the base structure).

This resolves the interface flagged as the potential Prompt 4 §9 blocker
("no canonical inclusion of a global invariant stage compatible with the base
`A`"): the inclusion `stageIncl` exists, and `SMulCommClass G A B` upgrades it to
a genuine `A`-algebra inclusion, so the canonical stage tensor products of
Prompt 4 are well typed.
-/

namespace VasiuICM.Verified

namespace TwoGroupTower

variable {A B G : Type*} [CommRing A] [CommRing B] [Group G] [Finite G]
  [MulSemiringAction G B] [Algebra A B] [SMulCommClass G A B]

/-- **The base uniformizer's image lands in every invariant stage.**  For any
`a : A`, the element `algebraMap A B a` is fixed by the whole group action
(because `SMulCommClass G A B` forces `g • algebraMap A B a = algebraMap A B a`),
hence lies in `B^{H_i} = StageRing T i`. -/
theorem algebraMap_mem_stage (T : TwoGroupTower B G) (i : ℕ) (a : A) :
    algebraMap A B a ∈ StageRing T i := by
  intro g
  show g • (algebraMap A B a) = algebraMap A B a
  simp [Algebra.smul_def]

/-- **Base ring hom `A → A_i`.**  The corestriction of `algebraMap A B` to the
invariant subring `StageRing T i`. -/
def stageBaseHom (T : TwoGroupTower B G) (i : ℕ) : A →+* StageRing T i :=
  (algebraMap A B).codRestrict (StageRing T i) (algebraMap_mem_stage T i)

@[simp] theorem stageBaseHom_coe (T : TwoGroupTower B G) (i : ℕ) (a : A) :
    (stageBaseHom T i a : B) = algebraMap A B a := rfl

/-- **Canonical `A`-algebra structure on the invariant stage `A_i`.** -/
noncomputable def stageBaseAlgebra (T : TwoGroupTower B G) (i : ℕ) :
    Algebra A (StageRing T i) :=
  (stageBaseHom T i).toAlgebra

/-- **The stage inclusion is `A`-linear:** `A → A_i → B` is a scalar tower,
where `A_i → B` is the stage inclusion and `A → A_i` is `stageBaseAlgebra`. -/
theorem stageIncl_isScalarTower (T : TwoGroupTower B G) (i : ℕ) :
    letI := stageBaseAlgebra (A := A) T i
    letI : Algebra (StageRing T i) B := (stageIncl T i).toAlgebra
    IsScalarTower A (StageRing T i) B := by
  letI := stageBaseAlgebra (A := A) T i
  letI : Algebra (StageRing T i) B := (stageIncl T i).toAlgebra
  refine IsScalarTower.of_algebraMap_eq (fun a => ?_)
  rfl

/-- **The adjacent stage map commutes with the base structure.**  Restricting
`stageBaseHom` at level `i+1` along the adjacent inclusion recovers the base hom
at level `i`; equivalently, `adjacentHom` is an `A`-algebra map. -/
theorem stageBaseHom_comp_adjacentHom (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n) :
    (adjacentHom T hi).comp (stageBaseHom (A := A) T i) = stageBaseHom (A := A) T (i + 1) := by
  refine RingHom.ext (fun a => Subtype.ext ?_)
  show (stageIncl T (i + 1)) (adjacentHom T hi (stageBaseHom T i a)) = algebraMap A B a
  rw [stageIncl_adjacentHom_apply]
  rfl

end TwoGroupTower

end VasiuICM.Verified
