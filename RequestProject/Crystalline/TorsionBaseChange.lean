import RequestProject.Crystalline.AbelianPDivisibleGroup

/-!
# Base change of the torsion schemes and of the `p`-divisible group

Va3, §5.3–§5.4 uses the compatibility of `A[p^∞]` with base change: for
`g : T ⟶ S` the `p`-divisible group of the base changed abelian scheme is the
base change of the `p`-divisible group.  This module proves that compatibility
at the level supported by the current API, namely **stage by stage and as an
actual isomorphism of actual schemes**:

```text
(G ×_S T)[n]  ≅  G[n] ×_S T
```

where the right-hand side is the actual fibre product of the actual structure
morphism `G[n] ⟶ S` with `g`, and the isomorphism is the canonical morphism
`torsionBaseChange` of `RequestProject/Crystalline/TorsionScheme.lean`.  The
isomorphism is compatible with the inclusions into `G ×_S T`, with the structure
morphisms to `T` and with the transition morphisms of the torsion tower, so it
identifies the whole tower of the base change with the base changed tower.

## Main declarations

* `VasiuICM.CommGroupSchemeOver.torsion_hom_ext` — the universal property of the
  actual torsion scheme in folded form.
* `VasiuICM.CommGroupSchemeOver.torsionBaseChangeIso` — the actual isomorphism
  `(G ×_S T)[n] ≅ G[n] ×_S T`.
* `VasiuICM.CommGroupSchemeOver.isIso_torsionBaseChangeLift`
* `VasiuICM.CommGroupSchemeOver.torsionBaseChangeIso_comp_transition` —
  compatibility with the transitions `G[m] ⟶ G[m']`.
* `VasiuICM.AbelianSchemeCore.pDivisibleGroupBaseChangeIso` — the stagewise
  form for the `p`-divisible group of an abelian scheme.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace VasiuICM

namespace CommGroupSchemeOver

variable {S T : Scheme.{u}} (G : CommGroupSchemeOver S) (n : ℕ) (g : T ⟶ S)

/-- **The universal property of the actual torsion scheme**, in the folded form
used throughout: two morphisms into `G[n]` agree as soon as they agree after the
inclusion into `G` and after the structure morphism to `S`. -/
lemma torsion_hom_ext {W : Scheme.{u}} {a b : W ⟶ G.torsionCarrier n}
    (h₁ : a ≫ G.torsionIncl n = b ≫ G.torsionIncl n)
    (h₂ : a ≫ G.torsionStruct n = b ≫ G.torsionStruct n) : a = b :=
  pullback.hom_ext h₁ h₂

/-- The actual morphism `G[n] ×_S T ⟶ G ×_S T` induced by the inclusion
`G[n] ⟶ G`. -/
def torsionBaseChangeAmbient :
    Limits.pullback (G.torsionStruct n) g ⟶ Limits.pullback G.hom g :=
  pullback.lift (pullback.fst (G.torsionStruct n) g ≫ G.torsionIncl n)
    (pullback.snd (G.torsionStruct n) g)
    (by rw [Category.assoc, G.torsionIncl_comp_hom]; exact pullback.condition)

@[simp] lemma torsionBaseChangeAmbient_comp_fst :
    G.torsionBaseChangeAmbient n g ≫ pullback.fst G.hom g
      = pullback.fst (G.torsionStruct n) g ≫ G.torsionIncl n :=
  pullback.lift_fst _ _ _

@[simp] lemma torsionBaseChangeAmbient_comp_snd :
    G.torsionBaseChangeAmbient n g ≫ pullback.snd G.hom g
      = pullback.snd (G.torsionStruct n) g :=
  pullback.lift_snd _ _ _

/-- **The actual comparison morphism `(G ×_S T)[n] ⟶ G[n] ×_S T`**, built from
the canonical morphism `torsionBaseChange` and the structure morphism to `T`. -/
def torsionBaseChangeLift :
    (G.baseChange g).torsionCarrier n ⟶ Limits.pullback (G.torsionStruct n) g :=
  pullback.lift (G.torsionBaseChange n g) ((G.baseChange g).torsionStruct n)
    (G.torsionBaseChange_comp_struct n g)

@[simp] lemma torsionBaseChangeLift_comp_fst :
    G.torsionBaseChangeLift n g ≫ pullback.fst (G.torsionStruct n) g
      = G.torsionBaseChange n g :=
  pullback.lift_fst _ _ _

@[simp] lemma torsionBaseChangeLift_comp_snd :
    G.torsionBaseChangeLift n g ≫ pullback.snd (G.torsionStruct n) g
      = (G.baseChange g).torsionStruct n :=
  pullback.lift_snd _ _ _

/-- The actual defining condition of the inverse comparison morphism: the
composite `G[n] ×_S T ⟶ G ×_S T` is killed by `[n]`. -/
lemma torsionBaseChangeAmbient_mulByN :
    G.torsionBaseChangeAmbient n g ≫ (G.baseChange g).mulByN n
      = pullback.snd (G.torsionStruct n) g ≫ (G.baseChange g).one := by
  refine pullback.hom_ext ?_ ?_
  · have e1 : (G.torsionBaseChangeAmbient n g ≫ (G.baseChange g).mulByN n)
        ≫ pullback.fst G.hom g
        = (pullback.fst (G.torsionStruct n) g ≫ G.torsionIncl n) ≫ G.mulByN n := by
      rw [Category.assoc, G.mulByN_baseChange g n, ← Category.assoc,
        torsionBaseChangeAmbient_comp_fst]
    have e2 : (pullback.snd (G.torsionStruct n) g ≫ (G.baseChange g).one)
        ≫ pullback.fst G.hom g
        = (pullback.snd (G.torsionStruct n) g ≫ g) ≫ G.one := by
      rw [Category.assoc, G.baseChange_one_comp_fst g, Category.assoc]
    rw [e1, e2, Category.assoc, G.torsionIncl_comp_mulByN n, ← Category.assoc,
      pullback.condition]
  · show (G.torsionBaseChangeAmbient n g ≫ (G.baseChange g).mulByN n)
        ≫ (G.baseChange g).hom
      = (pullback.snd (G.torsionStruct n) g ≫ (G.baseChange g).one)
        ≫ (G.baseChange g).hom
    rw [Category.assoc, (G.baseChange g).mulByN_comp_hom n, Category.assoc,
      (G.baseChange g).one_hom, Category.comp_id]
    exact torsionBaseChangeAmbient_comp_snd G n g

/-- **The actual inverse comparison morphism `G[n] ×_S T ⟶ (G ×_S T)[n]`.**

A point of `G[n] ×_S T` is a point of `G` killed by `[n]` together with a
compatible point of `T`, hence a point of `G ×_S T` killed by `[n]`; the
verification is done here with the actual universal properties of the actual
fibre products. -/
def torsionBaseChangeDescend :
    Limits.pullback (G.torsionStruct n) g ⟶ (G.baseChange g).torsionCarrier n :=
  pullback.lift (G.torsionBaseChangeAmbient n g) (pullback.snd (G.torsionStruct n) g)
    (G.torsionBaseChangeAmbient_mulByN n g)

@[simp] lemma torsionBaseChangeDescend_comp_incl :
    G.torsionBaseChangeDescend n g ≫ (G.baseChange g).torsionIncl n
      = G.torsionBaseChangeAmbient n g :=
  pullback.lift_fst _ _ _

@[simp] lemma torsionBaseChangeDescend_comp_struct :
    G.torsionBaseChangeDescend n g ≫ (G.baseChange g).torsionStruct n
      = pullback.snd (G.torsionStruct n) g :=
  pullback.lift_snd _ _ _

/-- **The torsion schemes commute with base change**: the actual scheme
`(G ×_S T)[n]` is actually isomorphic to the actual fibre product
`G[n] ×_S T`, by the canonical comparison morphism. -/
def torsionBaseChangeIso :
    (G.baseChange g).torsionCarrier n ≅ Limits.pullback (G.torsionStruct n) g where
  hom := G.torsionBaseChangeLift n g
  inv := G.torsionBaseChangeDescend n g
  hom_inv_id := by
    refine (G.baseChange g).torsion_hom_ext n ?_ ?_
    · rw [Category.assoc, torsionBaseChangeDescend_comp_incl, Category.id_comp]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, torsionBaseChangeAmbient_comp_fst, ← Category.assoc,
          torsionBaseChangeLift_comp_fst, G.torsionBaseChange_comp_incl n g]
      · rw [Category.assoc, torsionBaseChangeAmbient_comp_snd,
          torsionBaseChangeLift_comp_snd]
        exact ((G.baseChange g).torsionIncl_comp_hom n).symm
    · rw [Category.assoc, torsionBaseChangeDescend_comp_struct,
        torsionBaseChangeLift_comp_snd, Category.id_comp]
  inv_hom_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, torsionBaseChangeLift_comp_fst, Category.id_comp]
      refine G.torsion_hom_ext n ?_ ?_
      · rw [Category.assoc, G.torsionBaseChange_comp_incl n g, ← Category.assoc,
          torsionBaseChangeDescend_comp_incl, torsionBaseChangeAmbient_comp_fst]
      · rw [Category.assoc, G.torsionBaseChange_comp_struct n g, ← Category.assoc,
          torsionBaseChangeDescend_comp_struct]
        exact pullback.condition.symm
    · rw [Category.assoc, torsionBaseChangeLift_comp_snd,
        torsionBaseChangeDescend_comp_struct, Category.id_comp]

@[simp] lemma torsionBaseChangeIso_hom :
    (G.torsionBaseChangeIso n g).hom = G.torsionBaseChangeLift n g := rfl

/-- The canonical comparison morphism `(G ×_S T)[n] ⟶ G[n] ×_S T` is an actual
isomorphism of schemes. -/
instance isIso_torsionBaseChangeLift : IsIso (G.torsionBaseChangeLift n g) :=
  inferInstanceAs (IsIso (G.torsionBaseChangeIso n g).hom)

/-- The base-change isomorphism is compatible with the actual transition
morphisms of the torsion tower: for `m ∣ m'` the square

```text
(G ×_S T)[m]  ≅  G[m] ×_S T
      ↓                ↓
(G ×_S T)[m'] ≅  G[m'] ×_S T
```

actually commutes. -/
lemma torsionBaseChangeIso_comp_transition {m m' : ℕ} (h : m ∣ m') :
    (G.baseChange g).torsionMap h ≫ G.torsionBaseChangeLift m' g
      = G.torsionBaseChangeLift m g
          ≫ pullback.map (G.torsionStruct m) g (G.torsionStruct m') g
              (G.torsionMap h) (𝟙 T) (𝟙 S) (by simp) (by simp) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, torsionBaseChangeLift_comp_fst,
      pullback.lift_fst, ← Category.assoc, torsionBaseChangeLift_comp_fst]
    refine G.torsion_hom_ext m' ?_ ?_
    · rw [Category.assoc, G.torsionBaseChange_comp_incl m' g, ← Category.assoc,
        (G.baseChange g).torsionMap_comp_incl h, Category.assoc,
        G.torsionMap_comp_incl h, G.torsionBaseChange_comp_incl m g]
    · rw [Category.assoc, G.torsionBaseChange_comp_struct m' g, ← Category.assoc,
        (G.baseChange g).torsionMap_comp_struct h, Category.assoc,
        G.torsionMap_comp_struct h, G.torsionBaseChange_comp_struct m g]
  · rw [Category.assoc, Category.assoc, torsionBaseChangeLift_comp_snd,
      pullback.lift_snd, Category.comp_id,
      (G.baseChange g).torsionMap_comp_struct h, torsionBaseChangeLift_comp_snd]

end CommGroupSchemeOver

namespace AbelianSchemeCore

variable {S T : Scheme.{u}} (A : AbelianSchemeCore S) (p : ℕ) (g : T ⟶ S)

/-- **Base change of the `p`-divisible group of an abelian scheme, stage by
stage**: the `n`-th stage of the `p`-divisible group of the base changed group
scheme `A ×_S T` is actually isomorphic to the base change `A[p^n] ×_S T` of the
`n`-th stage.

This is the compatibility used in Va3, §5.3–§5.4; it is proved here for the
actual schemes, and it is compatible with the actual transition morphisms by
`pDivisibleGroupBaseChangeIso_comp_transition`. -/
def pDivisibleGroupBaseChangeIso (n : ℕ) :
    (A.toCommGroupSchemeOver.baseChange g).torsionCarrier (p ^ n)
      ≅ Limits.pullback (A.torsionStage p n).hom g :=
  A.toCommGroupSchemeOver.torsionBaseChangeIso (p ^ n) g

/-- The stagewise base-change isomorphism commutes with the actual transitions
of the tower. -/
lemma pDivisibleGroupBaseChangeIso_comp_transition (n : ℕ) :
    (A.toCommGroupSchemeOver.baseChange g).torsionMap
        (pow_dvd_pow p n.le_succ)
        ≫ A.toCommGroupSchemeOver.torsionBaseChangeLift (p ^ (n + 1)) g
      = A.toCommGroupSchemeOver.torsionBaseChangeLift (p ^ n) g
          ≫ pullback.map (A.toCommGroupSchemeOver.torsionStruct (p ^ n)) g
              (A.toCommGroupSchemeOver.torsionStruct (p ^ (n + 1))) g
              (A.torsionTransition p n) (𝟙 T) (𝟙 S)
              (A.toCommGroupSchemeOver.torsionMap_comp_struct _).symm
              (Category.id_comp g).symm :=
  A.toCommGroupSchemeOver.torsionBaseChangeIso_comp_transition g _

end AbelianSchemeCore

end VasiuICM
