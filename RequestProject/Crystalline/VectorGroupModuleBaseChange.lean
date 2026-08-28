import RequestProject.Crystalline.VectorGroupModule
import RequestProject.Crystalline.VectorGroupPredicate
import RequestProject.Crystalline.MultiplicationByN

/-!
# Base change of vector groups and of linear morphisms (round M-CRYS 6D, §4)

Informal source reference.

* B. Mazur and W. Messing, *Universal extensions and one dimensional
  crystalline cohomology*, LNM 370, Ch. I §1: the category of vector groups
  (`O_S`-modules) over `S` and its `O_S`-linear morphisms; the formation of
  vector groups and of linear maps commutes with base change `T → S`.

## Contents

* `VasiuICM.ScalarActionData.baseChange` — the base change of an actual scalar
  action `A¹_S ×_S G → G` along `g : T ⟶ S`, built from the actual fibre
  products;
* `VasiuICM.VectorGroupSchemeOver.baseChange` — the base change of a vector
  group, with all five module laws proved;
* `VasiuICM.LinearVectorGroupHomOver.baseChange` — the base change of a linear
  morphism of vector groups (the plain group-scheme base change
  `VasiuICM.GroupSchemeHomOver.baseChangeHom` is *not* linear in general, see
  `RequestProject/Crystalline/VectorGroupFrobeniusTest.lean`);
* `VasiuICM.VectorGroup.stdVectorGroupBaseChangeIso` — `V(O_T^n)` is the base
  change of `V(O_S^n)` *as a vector group*, i.e. by an actual linear
  isomorphism.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AffineSpace
open scoped MonObj

noncomputable section

namespace VasiuICM

variable {S T : Scheme.{u}}


/-! ## 0. Two helpers for the actual fibre product `G ×_S T` -/

/-- Morphisms into a base change are equal as soon as their two components
are. -/
lemma bcHomExt {G : CommGroupSchemeOver S} {g : T ⟶ S} {X : Scheme.{u}}
    {k l : X ⟶ (G.baseChange g).carrier}
    (h1 : k ≫ pullback.fst G.hom g = l ≫ pullback.fst G.hom g)
    (h2 : k ≫ pullback.snd G.hom g = l ≫ pullback.snd G.hom g) : k = l :=
  pullback.hom_ext h1 h2

/-- A scalar and a point of a base change lie over the same point of `S` after
composing with the projections. -/
lemma bcScalarCond {G : CommGroupSchemeOver S} (g : T ⟶ S) {X : Scheme.{u}}
    (a : X ⟶ VectorGroup.line T) (x : X ⟶ (G.baseChange g).carrier)
    (h : a ≫ VectorGroup.proj VectorGroup.lineIdx.{u} T = x ≫ (G.baseChange g).hom) :
    (a ≫ AffineSpace.map VectorGroup.lineIdx.{u} g)
        ≫ VectorGroup.proj VectorGroup.lineIdx.{u} S
      = (x ≫ pullback.fst G.hom g) ≫ G.hom := by
  have h2 : pullback.fst G.hom g ≫ G.hom = pullback.snd G.hom g ≫ g := pullback.condition
  rw [Category.assoc, AffineSpace.map_over, ← Category.assoc, h, Category.assoc,
    Category.assoc, h2]
  rfl

/-- The two components of a point of a base change lie over the same point of
`S`. -/
lemma bcPointCond {G : CommGroupSchemeOver S} (g : T ⟶ S) {X : Scheme.{u}}
    (x : X ⟶ (G.baseChange g).carrier) :
    (x ≫ pullback.fst G.hom g) ≫ G.hom = (x ≫ (G.baseChange g).hom) ≫ g := by
  rw [Category.assoc, Category.assoc, pullback.condition]
  rfl

/-! ## 1. Base change of a scalar action -/

namespace ScalarActionData

/-- The comparison morphism `A¹_T ×_T (G ×_S T) ⟶ A¹_S ×_S G` used to define
the base change of a scalar action. -/
def bcCompare (G : CommGroupSchemeOver S) (g : T ⟶ S) :
    Limits.pullback (VectorGroup.proj VectorGroup.lineIdx.{u} T) (G.baseChange g).hom ⟶
      Limits.pullback (VectorGroup.proj VectorGroup.lineIdx.{u} S) G.hom :=
  pullback.lift
    (pullback.fst (VectorGroup.proj VectorGroup.lineIdx.{u} T) (G.baseChange g).hom
      ≫ AffineSpace.map VectorGroup.lineIdx.{u} g)
    (pullback.snd (VectorGroup.proj VectorGroup.lineIdx.{u} T) (G.baseChange g).hom
      ≫ pullback.fst G.hom g)
    (by
      have h1 : pullback.fst (VectorGroup.proj VectorGroup.lineIdx.{u} T)
            (G.baseChange g).hom ≫ VectorGroup.proj VectorGroup.lineIdx.{u} T
          = pullback.snd (VectorGroup.proj VectorGroup.lineIdx.{u} T)
            (G.baseChange g).hom ≫ (G.baseChange g).hom := pullback.condition
      have h2 : pullback.fst G.hom g ≫ G.hom = pullback.snd G.hom g ≫ g :=
        pullback.condition
      rw [Category.assoc, Category.assoc, AffineSpace.map_over, ← Category.assoc, h1,
        h2, ← Category.assoc]
      rfl)

@[reassoc (attr := simp)]
lemma bcCompare_fst (G : CommGroupSchemeOver S) (g : T ⟶ S) :
    bcCompare G g ≫ pullback.fst (VectorGroup.proj VectorGroup.lineIdx.{u} S) G.hom
      = pullback.fst (VectorGroup.proj VectorGroup.lineIdx.{u} T) (G.baseChange g).hom
        ≫ AffineSpace.map VectorGroup.lineIdx.{u} g :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma bcCompare_snd (G : CommGroupSchemeOver S) (g : T ⟶ S) :
    bcCompare G g ≫ pullback.snd (VectorGroup.proj VectorGroup.lineIdx.{u} S) G.hom
      = pullback.snd (VectorGroup.proj VectorGroup.lineIdx.{u} T) (G.baseChange g).hom
        ≫ pullback.fst G.hom g :=
  pullback.lift_snd _ _ _

/-- **The base change of an actual scalar action.**  On the actual fibre
products, `a • x` is computed in `G` on the first factor and is the identity on
the base coordinate. -/
def baseChange {G : CommGroupSchemeOver S} (D : ScalarActionData G) (g : T ⟶ S) :
    ScalarActionData (G.baseChange g) where
  act :=
    pullback.lift (bcCompare G g ≫ D.act)
      (pullback.snd (VectorGroup.proj VectorGroup.lineIdx.{u} T) (G.baseChange g).hom
        ≫ (G.baseChange g).hom)
      (by
        rw [Category.assoc, D.act_hom, ← Category.assoc, bcCompare_snd, Category.assoc,
          pullback.condition, ← Category.assoc]
        rfl)
  act_hom := by
    show pullback.lift _ _ _ ≫ pullback.snd G.hom g = _
    rw [pullback.lift_snd]

@[reassoc (attr := simp)]
lemma baseChange_act_fst {G : CommGroupSchemeOver S} (D : ScalarActionData G) (g : T ⟶ S) :
    (D.baseChange g).act ≫ pullback.fst G.hom g = bcCompare G g ≫ D.act :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma baseChange_act_snd {G : CommGroupSchemeOver S} (D : ScalarActionData G) (g : T ⟶ S) :
    (D.baseChange g).act ≫ pullback.snd G.hom g
      = pullback.snd (VectorGroup.proj VectorGroup.lineIdx.{u} T) (G.baseChange g).hom
        ≫ (G.baseChange g).hom :=
  pullback.lift_snd _ _ _

variable {X : Scheme.{u}}

/-- The first coordinate of a base-changed scalar multiple of points. -/
lemma baseChange_ptSmul_comp_fst {G : CommGroupSchemeOver S} (D : ScalarActionData G)
    (g : T ⟶ S) (a : X ⟶ VectorGroup.line T) (x : X ⟶ (G.baseChange g).carrier)
    (h : a ≫ VectorGroup.proj VectorGroup.lineIdx.{u} T = x ≫ (G.baseChange g).hom) :
    (D.baseChange g).ptSmul a x h ≫ pullback.fst G.hom g
      = D.ptSmul (a ≫ AffineSpace.map VectorGroup.lineIdx.{u} g) (x ≫ pullback.fst G.hom g)
        (bcScalarCond g a x h) := by
  rw [ScalarActionData.ptSmul, Category.assoc, baseChange_act_fst, ScalarActionData.ptSmul,
    ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp [bcCompare]

/-- The base coordinate of a base-changed scalar multiple of points. -/
lemma baseChange_ptSmul_comp_snd {G : CommGroupSchemeOver S} (D : ScalarActionData G)
    (g : T ⟶ S) (a : X ⟶ VectorGroup.line T) (x : X ⟶ (G.baseChange g).carrier)
    (h : a ≫ VectorGroup.proj VectorGroup.lineIdx.{u} T = x ≫ (G.baseChange g).hom) :
    (D.baseChange g).ptSmul a x h ≫ pullback.snd G.hom g = x ≫ pullback.snd G.hom g := by
  rw [ScalarActionData.ptSmul, Category.assoc, baseChange_act_snd, ← Category.assoc,
    pullback.lift_snd]
  rfl

end ScalarActionData

/-! ## 2. Base change of the group operations on points -/

namespace CommGroupSchemeOver

variable {X : Scheme.{u}} {G : CommGroupSchemeOver S}

/-- The first coordinate of the sum of two points of a base change. -/
lemma baseChange_ptMul_comp_fst (g : T ⟶ S) (x y : X ⟶ (G.baseChange g).carrier)
    (h : x ≫ (G.baseChange g).hom = y ≫ (G.baseChange g).hom) :
    (G.baseChange g).ptMul x y h ≫ pullback.fst G.hom g
      = G.ptMul (x ≫ pullback.fst G.hom g) (y ≫ pullback.fst G.hom g)
        (by
          have h2 : pullback.fst G.hom g ≫ G.hom = pullback.snd G.hom g ≫ g :=
            pullback.condition
          have h3 : x ≫ pullback.snd G.hom g = y ≫ pullback.snd G.hom g := h
          simp only [Category.assoc, h2]
          rw [← Category.assoc, h3, Category.assoc]) := by
  rw [ptMul, Category.assoc, baseChange_mul_comp_fst, ptMul, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

/-- The base coordinate of the sum of two points of a base change. -/
lemma baseChange_ptMul_comp_snd (g : T ⟶ S) (x y : X ⟶ (G.baseChange g).carrier)
    (h : x ≫ (G.baseChange g).hom = y ≫ (G.baseChange g).hom) :
    (G.baseChange g).ptMul x y h ≫ pullback.snd G.hom g = x ≫ pullback.snd G.hom g :=
  (G.baseChange g).ptMul_hom x y h

/-- The first coordinate of the zero point of a base change. -/
lemma baseChange_ptOne_comp_fst (g : T ⟶ S) (pi : X ⟶ T) :
    (G.baseChange g).ptOne pi ≫ pullback.fst G.hom g = G.ptOne (pi ≫ g) := by
  rw [ptOne, ptOne, Category.assoc, baseChange_one_comp_fst, ← Category.assoc]

/-- The base coordinate of the zero point of a base change. -/
lemma baseChange_ptOne_comp_snd (g : T ⟶ S) (pi : X ⟶ T) :
    (G.baseChange g).ptOne pi ≫ pullback.snd G.hom g = pi :=
  (G.baseChange g).ptOne_hom pi

end CommGroupSchemeOver

/-! ## 3. Compatibility of the scalar operations of the affine line with base
change -/

namespace VectorGroup

variable {X : Scheme.{u}}

/-- The unit scalar is compatible with base change. -/
lemma lineOne_comp_map (g : T ⟶ S) :
    lineOne T ≫ AffineSpace.map lineIdx.{u} g = g ≫ lineOne S := by
  refine hom_ext ?_ ?_
  · rw [Category.assoc, AffineSpace.map_over, ← Category.assoc, lineOne_proj,
      Category.id_comp, Category.assoc, lineOne_proj, Category.comp_id]
  · intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
      lineOne_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      lineOne_appTop_coord, map_one]

/-- The product of scalars is compatible with base change. -/
lemma ptScalarMul_comp_map (g : T ⟶ S) (a b : X ⟶ line T)
    (h : a ≫ proj lineIdx.{u} T = b ≫ proj lineIdx.{u} T) :
    ptScalarMul a b h ≫ AffineSpace.map lineIdx.{u} g
      = ptScalarMul (a ≫ AffineSpace.map lineIdx.{u} g) (b ≫ AffineSpace.map lineIdx.{u} g)
        (by rw [Category.assoc, Category.assoc, AffineSpace.map_over, ← Category.assoc,
          ← Category.assoc, h]) := by
  refine hom_ext ?_ ?_
  · simp
  · intro i
    simp

/-- The sum of scalars is compatible with base change. -/
lemma ptAdd_comp_map (g : T ⟶ S) {a b : X ⟶ line T}
    (h : a ≫ proj lineIdx.{u} T = b ≫ proj lineIdx.{u} T) :
    ptAdd h ≫ AffineSpace.map lineIdx.{u} g
      = ptAdd (f := a ≫ AffineSpace.map lineIdx.{u} g)
        (g := b ≫ AffineSpace.map lineIdx.{u} g)
        (by rw [Category.assoc, Category.assoc, AffineSpace.map_over, ← Category.assoc,
          ← Category.assoc, h]) := by
  refine hom_ext ?_ ?_
  · simp
    rw [← Category.assoc, ptAdd_proj, Category.assoc]
  · intro i
    simp

/-- The zero scalar is compatible with base change. -/
lemma zero_comp_map' (g : T ⟶ S) :
    zero lineIdx.{u} T ≫ AffineSpace.map lineIdx.{u} g = g ≫ zero lineIdx.{u} S :=
  zero_comp_map lineIdx.{u} g

end VectorGroup

/-! ## 4. Base change of a vector group -/

/-- **The base change of a vector group along `g : T ⟶ S`** (round M-CRYS 6D,
§4): the base-changed group scheme with the base-changed scalar action; all
five module laws are proved on the actual fibre products. -/
def VectorGroupSchemeOver.baseChange (V : VectorGroupSchemeOver S) (g : T ⟶ S) :
    VectorGroupSchemeOver T where
  toCommGroupSchemeOver := V.toCommGroupSchemeOver.baseChange g
  action := V.action.baseChange g
  one_smul x := by
    refine bcHomExt ?_ ?_
    · rw [ScalarActionData.baseChange_ptSmul_comp_fst]
      have hx : (x ≫ (V.toCommGroupSchemeOver.baseChange g).hom ≫ VectorGroup.lineOne T)
          ≫ AffineSpace.map VectorGroup.lineIdx.{u} g
          = (x ≫ pullback.fst V.toCommGroupSchemeOver.hom g)
            ≫ V.toCommGroupSchemeOver.hom ≫ VectorGroup.lineOne S := by
        rw [Category.assoc, Category.assoc, VectorGroup.lineOne_comp_map,
          ← Category.assoc, ← Category.assoc, ← bcPointCond g x, Category.assoc]
      rw [V.action.ptSmul_congr hx rfl]
      exact V.one_smul _
    · rw [ScalarActionData.baseChange_ptSmul_comp_snd]
  mul_smul a b x ha hb := by
    have ha' := bcScalarCond g a x ha
    have hb' := bcScalarCond g b x hb
    refine bcHomExt ?_ ?_
    · rw [ScalarActionData.baseChange_ptSmul_comp_fst,
        ScalarActionData.baseChange_ptSmul_comp_fst,
        V.action.ptSmul_congr (VectorGroup.ptScalarMul_comp_map g a b (by rw [ha, hb])) rfl,
        V.mul_smul (a ≫ AffineSpace.map VectorGroup.lineIdx.{u} g)
          (b ≫ AffineSpace.map VectorGroup.lineIdx.{u} g)
          (x ≫ pullback.fst V.toCommGroupSchemeOver.hom g) ha' hb']
      exact V.action.ptSmul_congr rfl
        (ScalarActionData.baseChange_ptSmul_comp_fst V.action g b x hb).symm
      rw [VectorGroup.ptScalarMul_proj]
      exact hb'
    · rw [ScalarActionData.baseChange_ptSmul_comp_snd,
        ScalarActionData.baseChange_ptSmul_comp_snd,
        ScalarActionData.baseChange_ptSmul_comp_snd]
  zero_smul x := by
    refine bcHomExt ?_ ?_
    · rw [ScalarActionData.baseChange_ptSmul_comp_fst,
        CommGroupSchemeOver.baseChange_ptOne_comp_fst]
      have hx : (x ≫ (V.toCommGroupSchemeOver.baseChange g).hom
            ≫ VectorGroup.zero VectorGroup.lineIdx.{u} T)
          ≫ AffineSpace.map VectorGroup.lineIdx.{u} g
          = (x ≫ pullback.fst V.toCommGroupSchemeOver.hom g)
            ≫ V.toCommGroupSchemeOver.hom ≫ VectorGroup.zero VectorGroup.lineIdx.{u} S := by
        rw [Category.assoc, Category.assoc, VectorGroup.zero_comp_map',
          ← Category.assoc, ← Category.assoc, ← bcPointCond g x, Category.assoc]
      rw [V.action.ptSmul_congr hx rfl, V.zero_smul (x ≫ pullback.fst _ g),
        CommGroupSchemeOver.ptOne, CommGroupSchemeOver.ptOne, bcPointCond g x]
      simp
    · rw [ScalarActionData.baseChange_ptSmul_comp_snd,
        CommGroupSchemeOver.baseChange_ptOne_comp_snd]
      rfl
  add_smul a b x ha hb := by
    have ha' := bcScalarCond g a x ha
    have hb' := bcScalarCond g b x hb
    refine bcHomExt ?_ ?_
    · rw [CommGroupSchemeOver.baseChange_ptMul_comp_fst]
      simp only [ScalarActionData.baseChange_ptSmul_comp_fst]
      rw [V.action.ptSmul_congr (VectorGroup.ptAdd_comp_map g (by rw [ha, hb])) rfl]
      exact V.add_smul _ _ _ ha' hb'
    · rw [ScalarActionData.baseChange_ptSmul_comp_snd,
        CommGroupSchemeOver.baseChange_ptMul_comp_snd,
        ScalarActionData.baseChange_ptSmul_comp_snd]
  smul_add a x y ha hxy := by
    have ha' := bcScalarCond g a x ha
    refine bcHomExt ?_ ?_
    · rw [CommGroupSchemeOver.baseChange_ptMul_comp_fst]
      simp only [ScalarActionData.baseChange_ptSmul_comp_fst,
        CommGroupSchemeOver.baseChange_ptMul_comp_fst]
      exact V.smul_add _ _ _ ha' _
    · rw [ScalarActionData.baseChange_ptSmul_comp_snd,
        CommGroupSchemeOver.baseChange_ptMul_comp_snd,
        CommGroupSchemeOver.baseChange_ptMul_comp_snd,
        ScalarActionData.baseChange_ptSmul_comp_snd]

@[simp] lemma VectorGroupSchemeOver.baseChange_toCommGroupSchemeOver
    (V : VectorGroupSchemeOver S) (g : T ⟶ S) :
    (V.baseChange g).toCommGroupSchemeOver = V.toCommGroupSchemeOver.baseChange g := rfl

@[simp] lemma VectorGroupSchemeOver.baseChange_action
    (V : VectorGroupSchemeOver S) (g : T ⟶ S) :
    (V.baseChange g).action = V.action.baseChange g := rfl

/-! ## 5. Base change of a linear morphism -/

/-- **The base change of a linear morphism of vector groups** (round M-CRYS 6D,
§4).  Linearity is preserved: the base-changed scalar-action square is the base
change of the original one. -/
def LinearVectorGroupHomOver.baseChange {V W : VectorGroupSchemeOver S}
    (f : LinearVectorGroupHomOver V W) (g : T ⟶ S) :
    LinearVectorGroupHomOver (V.baseChange g) (W.baseChange g) :=
  LinearVectorGroupHomOver.ofPtSmul (f.toGroupSchemeHomOver.baseChangeHom g) (by
    intro X a x hax
    have hfst : (f.toGroupSchemeHomOver.baseChangeHom g).toHom
          ≫ pullback.fst W.toCommGroupSchemeOver.hom g
        = pullback.fst V.toCommGroupSchemeOver.hom g ≫ f.toHom := by
      show pullback.lift _ _ _ ≫ _ = _
      rw [pullback.lift_fst]
    have hsnd : (f.toGroupSchemeHomOver.baseChangeHom g).toHom
          ≫ pullback.snd W.toCommGroupSchemeOver.hom g
        = pullback.snd V.toCommGroupSchemeOver.hom g := by
      show pullback.lift _ _ _ ≫ _ = _
      rw [pullback.lift_snd, Category.comp_id]
    simp only [VectorGroupSchemeOver.baseChange_action]
    refine bcHomExt ?_ ?_
    · rw [Category.assoc, hfst, ← Category.assoc,
        ScalarActionData.baseChange_ptSmul_comp_fst,
        ScalarActionData.baseChange_ptSmul_comp_fst, f.ptSmul_comp]
      exact W.action.ptSmul_congr rfl (by simp only [Category.assoc, hfst])
    · rw [Category.assoc, hsnd, ScalarActionData.baseChange_ptSmul_comp_snd,
        ScalarActionData.baseChange_ptSmul_comp_snd, Category.assoc, hsnd])

@[simp] lemma LinearVectorGroupHomOver.baseChange_toHom {V W : VectorGroupSchemeOver S}
    (f : LinearVectorGroupHomOver V W) (g : T ⟶ S) :
    (f.baseChange g).toHom = (f.toGroupSchemeHomOver.baseChangeHom g).toHom := rfl

/-- **The base change of a linear isomorphism of vector groups.** -/
def LinearVectorGroupIsoOver.baseChange {V W : VectorGroupSchemeOver S}
    (e : LinearVectorGroupIsoOver V W) (g : T ⟶ S) :
    LinearVectorGroupIsoOver (V.baseChange g) (W.baseChange g) where
  toLinearVectorGroupHomOver := e.toLinearVectorGroupHomOver.baseChange g
  isIso_toHom := by
    let e' : GroupSchemeIsoOver V.toCommGroupSchemeOver W.toCommGroupSchemeOver :=
      { toGroupSchemeHomOver := e.toGroupSchemeHomOver
        isIso_toHom := e.isIso_toHom }
    have h : IsIso (e'.baseChangeIso g).toHom := inferInstance
    exact h

end VasiuICM
