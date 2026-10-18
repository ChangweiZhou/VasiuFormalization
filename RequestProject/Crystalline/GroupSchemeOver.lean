import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp_

/-!
# Actual group schemes over a base scheme

This module is the first carrier of the crystalline/deformation program
(`M-CRYS 1`).  Vasiu's formal-smoothness engine (Va3, §5.1.2 → §5.2 → §5.3 →
§5.4) consumes, in this order,

```text
abelian schemes → p-divisible groups → Dieudonné/crystalline realisations
  → Grothendieck–Messing deformation → formal smoothness
```

and the project so far has no carrier for the first two objects.  This file
supplies the bottom layer: an **actual group object in the category of
`S`-schemes**, given by actual scheme morphisms on actual fibre products
`A ×_S A = Limits.pullback f f`.

## Design

* `VasiuICM.GroupSchemeOver S` is a structure whose data are a carrier scheme,
  a structure morphism to `S`, a multiplication defined on the *actual*
  fibre product, an identity section and an inversion, together with actual
  equalities of scheme morphisms for the group axioms and for compatibility
  over `S`.  No `Points : A → Group` stand-in occurs anywhere.
* The group axioms are *equivalent* to Mathlib's `CategoryTheory.GrpObj`
  structure on the object `Over.mk hom` of `Over S` (Mathlib endows `Over S`
  with the cartesian monoidal structure given by `Limits.pullback`, see
  `AlgebraicGeometry.instCartesianMonoidalCategoryOver`).  Both directions of
  that bridge are proved here, which is what makes the downstream
  constructions (multiplication by `n`, torsion kernels, the `p`-divisible
  tower) actual scheme constructions rather than re-proved bureaucracy.
* Commutativity is the actual equality `(pullbackSymmetry _ _).hom ≫ mul = mul`
  of scheme morphisms on the actual fibre product.

## Main declarations

* `VasiuICM.GroupSchemeOver` — group scheme over a base scheme.
* `VasiuICM.GroupSchemeOver.grpObj` / `ofOver` — the two directions of the
  bridge with `CategoryTheory.GrpObj (X : Over S)`.
* `VasiuICM.CommGroupSchemeOver` — commutative group scheme over `S`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry

noncomputable section

namespace VasiuICM

/-! ### Helper morphisms on the double and triple fibre products -/

variable {S A : Scheme.{u}}

/-- The actual fibre product `A ×_S A` of `f : A ⟶ S` with itself. -/
abbrev sqOver (f : A ⟶ S) : Scheme.{u} := Limits.pullback f f

/-- The actual triple fibre product `(A ×_S A) ×_S A`. -/
abbrev cubeOver (f : A ⟶ S) : Scheme.{u} :=
  Limits.pullback (pullback.fst f f ≫ f) f

/-- The morphism `(a, b, c) ↦ (a·b, c)` of actual fibre products, used to state
associativity of the multiplication of a group scheme. -/
def mulFirstTwo (f : A ⟶ S) (m : sqOver f ⟶ A)
    (hm : m ≫ f = pullback.fst f f ≫ f) : cubeOver f ⟶ sqOver f :=
  pullback.lift (pullback.fst _ _ ≫ m) (pullback.snd _ _)
    (by rw [Category.assoc, hm]; exact pullback.condition)

/-- The morphism `(a, b, c) ↦ (a, b·c)` of actual fibre products, used to state
associativity of the multiplication of a group scheme. -/
def mulLastTwo (f : A ⟶ S) (m : sqOver f ⟶ A)
    (hm : m ≫ f = pullback.fst f f ≫ f) : cubeOver f ⟶ sqOver f :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst f f)
    (pullback.lift (pullback.fst _ _ ≫ pullback.snd f f) (pullback.snd _ _)
      (by
        have h1 : pullback.fst (pullback.fst f f ≫ f) f ≫ (pullback.fst f f ≫ f)
            = pullback.snd (pullback.fst f f ≫ f) f ≫ f := pullback.condition
        have h2 : pullback.fst f f ≫ f = pullback.snd f f ≫ f := pullback.condition
        rw [Category.assoc, ← h2]
        exact h1) ≫ m)
    (by
      have h2 : pullback.fst f f ≫ f = pullback.snd f f ≫ f := pullback.condition
      simp only [Category.assoc]
      rw [hm, ← Category.assoc (pullback.lift _ _ _), pullback.lift_fst]
      simp only [Category.assoc]
      exact congrArg (pullback.fst (pullback.fst f f ≫ f) f ≫ ·) h2)

/-- The graph `a ↦ (e(π a), a)` of the identity section, an actual morphism
`A ⟶ A ×_S A`. -/
def oneSectionLift (f : A ⟶ S) (e : S ⟶ A) (he : e ≫ f = 𝟙 S) : A ⟶ sqOver f :=
  pullback.lift (f ≫ e) (𝟙 A)
    (by rw [Category.assoc, he, Category.comp_id, Category.id_comp])

/-- The graph `a ↦ (a, e(π a))` of the identity section, an actual morphism
`A ⟶ A ×_S A`. -/
def sectionOneLift (f : A ⟶ S) (e : S ⟶ A) (he : e ≫ f = 𝟙 S) : A ⟶ sqOver f :=
  pullback.lift (𝟙 A) (f ≫ e)
    (by rw [Category.assoc, he, Category.comp_id, Category.id_comp])

/-- The graph `a ↦ (a⁻¹, a)` of inversion, an actual morphism `A ⟶ A ×_S A`. -/
def invLeftLift (f : A ⟶ S) (i : A ⟶ A) (hi : i ≫ f = f) : A ⟶ sqOver f :=
  pullback.lift i (𝟙 A) (by rw [hi, Category.id_comp])

/-- The graph `a ↦ (a, a⁻¹)` of inversion, an actual morphism `A ⟶ A ×_S A`. -/
def invRightLift (f : A ⟶ S) (i : A ⟶ A) (hi : i ≫ f = f) : A ⟶ sqOver f :=
  pullback.lift (𝟙 A) i (by rw [hi, Category.id_comp])

/-! ### Group schemes over a base -/

/-- **Actual group scheme over a base scheme `S`.**

The data are a carrier scheme, its structure morphism to `S`, a multiplication
`A ×_S A ⟶ A` on the actual fibre product, an identity section `S ⟶ A` and an
inversion `A ⟶ A`; the axioms are actual equalities of scheme morphisms.

This is the geometric object consumed by Va3, §5.1.2 (`(A, p_A)` over `V`),
§5.2.2 (its `p`-divisible group) and §5.4 (deformations). -/
structure GroupSchemeOver (S : Scheme.{u}) where
  /-- The underlying scheme of the group scheme. -/
  carrier : Scheme.{u}
  /-- The structure morphism to the base. -/
  hom : carrier ⟶ S
  /-- Multiplication, defined on the actual fibre product `carrier ×_S carrier`. -/
  mul : sqOver hom ⟶ carrier
  /-- The identity section. -/
  one : S ⟶ carrier
  /-- Inversion. -/
  inv : carrier ⟶ carrier
  /-- Multiplication is a morphism over `S`. -/
  mul_hom : mul ≫ hom = pullback.fst hom hom ≫ hom
  /-- The identity is a section of the structure morphism. -/
  one_hom : one ≫ hom = 𝟙 S
  /-- Inversion is a morphism over `S`. -/
  inv_hom : inv ≫ hom = hom
  /-- Left identity law. -/
  one_mul : oneSectionLift hom one one_hom ≫ mul = 𝟙 carrier
  /-- Right identity law. -/
  mul_one : sectionOneLift hom one one_hom ≫ mul = 𝟙 carrier
  /-- Associativity, as an actual equality of morphisms on the triple fibre product. -/
  mul_assoc : mulFirstTwo hom mul mul_hom ≫ mul = mulLastTwo hom mul mul_hom ≫ mul
  /-- Left inverse law. -/
  inv_mul_cancel : invLeftLift hom inv inv_hom ≫ mul = hom ≫ one
  /-- Right inverse law. -/
  mul_inv_cancel : invRightLift hom inv inv_hom ≫ mul = hom ≫ one

namespace GroupSchemeOver

variable {S : Scheme.{u}}

/-- The carrier of a group scheme, viewed as an object of the category of
`S`-schemes `Over S`. -/
abbrev overObj (G : GroupSchemeOver S) : Over S := Over.mk G.hom

/-! ### Translation between the monoidal and the fibre-product presentations

Mathlib's cartesian monoidal structure on `Over S` is *given by* the actual
fibre product (`AlgebraicGeometry.instCartesianMonoidalCategoryOver`), so the
whiskerings and the associator translate into the explicit lifts used in the
axioms of `GroupSchemeOver`. -/

/-! ### Translation between the monoidal and the fibre-product presentations

Mathlib's cartesian monoidal structure on `Over S` is *given by* the actual
fibre product (`AlgebraicGeometry.instCartesianMonoidalCategoryOver`), so the
whiskerings and the associator translate into the explicit lifts appearing in
the axioms of `GroupSchemeOver`. -/

section Translation

variable (X : Over S)

/-- `(e ▷ X).left` is the identity-section graph, precomposed with the projection
identifying `1 ×_S X` with `X`. -/
lemma whiskerRight_one_left (e : 𝟙_ (Over S) ⟶ X) :
    (e ▷ X).left =
      pullback.snd (𝟙 S) X.hom ≫ oneSectionLift X.hom e.left (Over.w e) := by
  have hcond : pullback.fst (𝟙 S) X.hom = pullback.snd (𝟙 S) X.hom ≫ X.hom := by
    have h : pullback.fst (𝟙 S) X.hom ≫ 𝟙 S = pullback.snd (𝟙 S) X.hom ≫ X.hom :=
      pullback.condition
    simpa using h
  apply pullback.hom_ext
  · rw [Over.whiskerRight_left_fst (R := X) (f := e)]
    show pullback.fst (𝟙 S) X.hom ≫ e.left
        = pullback.snd (𝟙 S) X.hom ≫ oneSectionLift X.hom e.left (Over.w e)
          ≫ pullback.fst X.hom X.hom
    rw [hcond, Category.assoc]
    simp [oneSectionLift]
  · rw [Over.whiskerRight_left_snd (R := X) (f := e)]
    show pullback.snd (𝟙 S) X.hom
        = pullback.snd (𝟙 S) X.hom ≫ oneSectionLift X.hom e.left (Over.w e)
          ≫ pullback.snd X.hom X.hom
    simp [oneSectionLift]

/-- `(X ◁ e).left` is the identity-section graph, precomposed with the projection
identifying `X ×_S 1` with `X`. -/
lemma whiskerLeft_one_left (e : 𝟙_ (Over S) ⟶ X) :
    (X ◁ e).left =
      pullback.fst X.hom (𝟙 S) ≫ sectionOneLift X.hom e.left (Over.w e) := by
  have hcond : pullback.snd X.hom (𝟙 S) = pullback.fst X.hom (𝟙 S) ≫ X.hom := by
    have h : pullback.fst X.hom (𝟙 S) ≫ X.hom = pullback.snd X.hom (𝟙 S) ≫ 𝟙 S :=
      pullback.condition
    simpa using h.symm
  apply pullback.hom_ext
  · rw [Over.whiskerLeft_left_fst (R := X) (f := e)]
    show pullback.fst X.hom (𝟙 S)
        = pullback.fst X.hom (𝟙 S) ≫ sectionOneLift X.hom e.left (Over.w e)
          ≫ pullback.fst X.hom X.hom
    simp [sectionOneLift]
  · rw [Over.whiskerLeft_left_snd (R := X) (f := e)]
    show pullback.snd X.hom (𝟙 S) ≫ e.left
        = pullback.fst X.hom (𝟙 S) ≫ sectionOneLift X.hom e.left (Over.w e)
          ≫ pullback.snd X.hom X.hom
    rw [hcond, Category.assoc]
    simp [sectionOneLift]

/-- `(m ▷ X).left` is the morphism `(a, b, c) ↦ (a·b, c)`. -/
lemma whiskerRight_mul_left (m : X ⊗ X ⟶ X) :
    (m ▷ X).left = mulFirstTwo X.hom m.left (Over.w m) := by
  apply pullback.hom_ext
  · rw [Over.whiskerRight_left_fst (R := X) (f := m)]
    show pullback.fst (pullback.fst X.hom X.hom ≫ X.hom) X.hom ≫ m.left
        = mulFirstTwo X.hom m.left (Over.w m) ≫ pullback.fst X.hom X.hom
    simp [mulFirstTwo]
  · rw [Over.whiskerRight_left_snd (R := X) (f := m)]
    show pullback.snd (pullback.fst X.hom X.hom ≫ X.hom) X.hom
        = mulFirstTwo X.hom m.left (Over.w m) ≫ pullback.snd X.hom X.hom
    simp [mulFirstTwo]

/-- The associator followed by `(X ◁ m).left` is the morphism `(a, b, c) ↦ (a, b·c)`. -/
lemma assoc_whiskerLeft_mul_left (m : X ⊗ X ⟶ X) :
    (α_ X X X).hom.left ≫ (X ◁ m).left = mulLastTwo X.hom m.left (Over.w m) := by
  have key : (α_ X X X).hom.left ≫ pullback.snd X.hom (X ⊗ X).hom
      = pullback.lift (pullback.fst (pullback.fst X.hom X.hom ≫ X.hom) X.hom
            ≫ pullback.snd X.hom X.hom)
          (pullback.snd (pullback.fst X.hom X.hom ≫ X.hom) X.hom)
          (by
            have h1 : pullback.fst (pullback.fst X.hom X.hom ≫ X.hom) X.hom
                  ≫ (pullback.fst X.hom X.hom ≫ X.hom)
                = pullback.snd (pullback.fst X.hom X.hom ≫ X.hom) X.hom ≫ X.hom :=
              pullback.condition
            have h2 : pullback.fst X.hom X.hom ≫ X.hom
                = pullback.snd X.hom X.hom ≫ X.hom := pullback.condition
            rw [Category.assoc, ← h2]
            exact h1) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      exact Over.associator_hom_left_snd_fst X X X
    · rw [Category.assoc, pullback.lift_snd]
      exact Over.associator_hom_left_snd_snd X X X
  apply pullback.hom_ext
  · rw [Category.assoc, Over.whiskerLeft_left_fst (R := X) (f := m), mulLastTwo,
      pullback.lift_fst]
    exact Over.associator_hom_left_fst X X X
  · rw [Category.assoc, Over.whiskerLeft_left_snd (R := X) (f := m),
      ← Category.assoc, key, mulLastTwo, pullback.lift_snd]

end Translation

/-! ### The two presentations agree -/

section Presentation

variable {A : Scheme.{u}} {f : A ⟶ S} {e : S ⟶ A} {m : sqOver f ⟶ A} {i : A ⟶ A}

/-- The identity section of a group scheme, as a morphism `1 ⟶ A` of `Over S`. -/
def oneHomMk (he : e ≫ f = 𝟙 S) : 𝟙_ (Over S) ⟶ Over.mk f := Over.homMk e he

/-- The multiplication of a group scheme, as a morphism `A ⊗ A ⟶ A` of `Over S`. -/
def mulHomMk (hm : m ≫ f = pullback.fst f f ≫ f) :
    Over.mk f ⊗ Over.mk f ⟶ Over.mk f := Over.homMk m hm

/-- The inversion of a group scheme, as a morphism `A ⟶ A` of `Over S`. -/
def invHomMk (hi : i ≫ f = f) : Over.mk f ⟶ Over.mk f := Over.homMk i hi

@[simp] lemma oneHomMk_left (he : e ≫ f = 𝟙 S) : (oneHomMk he).left = e := rfl
@[simp] lemma mulHomMk_left (hm : m ≫ f = pullback.fst f f ≫ f) :
    (mulHomMk hm).left = m := rfl
@[simp] lemma invHomMk_left (hi : i ≫ f = f) : (invHomMk hi).left = i := rfl

/-- The left identity law in explicit form implies the monoidal left identity law
of a monoid object of `Over S`. -/
lemma one_mul_over (he : e ≫ f = 𝟙 S) (hm : m ≫ f = pullback.fst f f ≫ f)
    (h : oneSectionLift f e he ≫ m = 𝟙 A) :
    (oneHomMk he ▷ Over.mk f) ≫ mulHomMk hm = (λ_ (Over.mk f)).hom := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, whiskerRight_one_left (Over.mk f) (oneHomMk he)]
  simp only [Over.mk_hom, oneHomMk_left, mulHomMk_left, Category.assoc]
  rw [h]
  exact Category.comp_id _

/-- The right identity law in explicit form implies the monoidal right identity
law of a monoid object of `Over S`. -/
lemma mul_one_over (he : e ≫ f = 𝟙 S) (hm : m ≫ f = pullback.fst f f ≫ f)
    (h : sectionOneLift f e he ≫ m = 𝟙 A) :
    (Over.mk f ◁ oneHomMk he) ≫ mulHomMk hm = (ρ_ (Over.mk f)).hom := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, whiskerLeft_one_left (Over.mk f) (oneHomMk he)]
  simp only [Over.mk_hom, oneHomMk_left, mulHomMk_left, Category.assoc]
  rw [h]
  exact Category.comp_id _

/-- Associativity in explicit form implies the monoidal associativity law of a
monoid object of `Over S`. -/
lemma mul_assoc_over (hm : m ≫ f = pullback.fst f f ≫ f)
    (h : mulFirstTwo f m hm ≫ m = mulLastTwo f m hm ≫ m) :
    (mulHomMk hm ▷ Over.mk f) ≫ mulHomMk hm
      = (α_ (Over.mk f) (Over.mk f) (Over.mk f)).hom
        ≫ (Over.mk f ◁ mulHomMk hm) ≫ mulHomMk hm := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.comp_left, Over.comp_left, ← Category.assoc,
    whiskerRight_mul_left (Over.mk f) (mulHomMk hm),
    assoc_whiskerLeft_mul_left (Over.mk f) (mulHomMk hm)]
  exact h

end Presentation

/-- **The group scheme axioms are the axioms of a group object in `Over S`.**

Every `GroupSchemeOver S` is an actual group object of the category of
`S`-schemes in Mathlib's sense, for the cartesian monoidal structure given by
the actual fibre product. -/
instance grpObj (G : GroupSchemeOver S) : GrpObj G.overObj where
  one := oneHomMk G.one_hom
  mul := mulHomMk G.mul_hom
  inv := invHomMk G.inv_hom
  one_mul := one_mul_over G.one_hom G.mul_hom G.one_mul
  mul_one := mul_one_over G.one_hom G.mul_hom G.mul_one
  mul_assoc := mul_assoc_over G.mul_hom G.mul_assoc
  left_inv := Over.OverMorphism.ext G.inv_mul_cancel
  right_inv := Over.OverMorphism.ext G.mul_inv_cancel

@[simp] lemma grpObj_one (G : GroupSchemeOver S) : η[G.overObj].left = G.one := rfl
@[simp] lemma grpObj_mul (G : GroupSchemeOver S) : μ[G.overObj].left = G.mul := rfl
@[simp] lemma grpObj_inv (G : GroupSchemeOver S) : ι[G.overObj].left = G.inv := rfl

/-- **Every group object of `Over S` is a group scheme over `S`.**

The converse direction of `GroupSchemeOver.grpObj`: the two presentations carry
the same data. -/
def ofOver (X : Over S) [GrpObj X] : GroupSchemeOver S where
  carrier := X.left
  hom := X.hom
  mul := μ[X].left
  one := η[X].left
  inv := ι[X].left
  mul_hom := Over.w μ[X]
  one_hom := Over.w η[X]
  inv_hom := Over.w ι[X]
  one_mul := by
    have h : ((λ_ X).inv ≫ (η[X] ▷ X) ≫ μ[X]) = 𝟙 X := by
      rw [MonObj.one_mul]; simp
    have h' := congrArg CommaMorphism.left h
    simp only [Over.comp_left, Over.id_left, whiskerRight_one_left X η[X],
      ← Category.assoc, Over.leftUnitor_inv_left_snd, Category.id_comp] at h'
    exact h'
  mul_one := by
    have h : ((ρ_ X).inv ≫ (X ◁ η[X]) ≫ μ[X]) = 𝟙 X := by
      rw [MonObj.mul_one]; simp
    have h' := congrArg CommaMorphism.left h
    simp only [Over.comp_left, Over.id_left, whiskerLeft_one_left X η[X],
      ← Category.assoc, Over.rightUnitor_inv_left_fst, Category.id_comp] at h'
    exact h'
  mul_assoc := by
    have h := congrArg CommaMorphism.left (MonObj.mul_assoc X)
    rw [Over.comp_left, Over.comp_left, Over.comp_left,
      whiskerRight_mul_left X μ[X], ← Category.assoc,
      assoc_whiskerLeft_mul_left X μ[X]] at h
    exact h
  inv_mul_cancel := congrArg CommaMorphism.left (GrpObj.left_inv X)
  mul_inv_cancel := congrArg CommaMorphism.left (GrpObj.right_inv X)

end GroupSchemeOver

/-! ### Commutative group schemes -/

/-- **Actual commutative group scheme over `S`.**

Commutativity is the actual equality of scheme morphisms
`swap ≫ mul = mul` on the actual fibre product `A ×_S A`, where `swap` is the
canonical symmetry `pullbackSymmetry` of the fibre product. -/
structure CommGroupSchemeOver (S : Scheme.{u}) extends GroupSchemeOver S where
  /-- Commutativity: `m = swap ≫ m` on `A ×_S A`. -/
  mul_comm : (pullbackSymmetry hom hom).hom ≫ mul = mul

namespace CommGroupSchemeOver

variable {S T : Scheme.{u}}

/-- The carrier of a commutative group scheme, as an object of `Over S`. -/
abbrev overObj (G : CommGroupSchemeOver S) : Over S := G.toGroupSchemeOver.overObj

instance isCommMonObj (G : CommGroupSchemeOver S) : IsCommMonObj G.overObj where
  mul_comm := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.braiding_hom_left]
    exact G.mul_comm

/-- Every commutative group object of `Over S` is a commutative group scheme
over `S`. -/
def ofOverComm (X : Over S) [GrpObj X] [IsCommMonObj X] : CommGroupSchemeOver S where
  toGroupSchemeOver := GroupSchemeOver.ofOver X
  mul_comm := by
    have h := congrArg CommaMorphism.left (IsCommMonObj.mul_comm X)
    rw [Over.comp_left, Over.braiding_hom_left] at h
    exact h

@[simp] lemma ofOverComm_carrier (X : Over S) [GrpObj X] [IsCommMonObj X] :
    (ofOverComm X).carrier = X.left := rfl

@[simp] lemma ofOverComm_hom (X : Over S) [GrpObj X] [IsCommMonObj X] :
    (ofOverComm X).hom = X.hom := rfl

/-! #### The trivial group scheme -/

/-- The **trivial commutative group scheme** `S` over `S`, with carrier the base
itself and identity structure morphism. -/
def trivial (S : Scheme.{u}) : CommGroupSchemeOver S := ofOverComm (𝟙_ (Over S))

@[simp] lemma trivial_carrier : (trivial S).carrier = S := rfl
@[simp] lemma trivial_hom : (trivial S).hom = 𝟙 S := rfl

/-! #### Products -/

/-- The **product** `G ×_S H` of two commutative group schemes over `S`; the
carrier is the actual fibre product. -/
def prod (G H : CommGroupSchemeOver S) : CommGroupSchemeOver S :=
  ofOverComm (G.overObj ⊗ H.overObj)

@[simp] lemma prod_carrier (G H : CommGroupSchemeOver S) :
    (prod G H).carrier = Limits.pullback G.hom H.hom := rfl

@[simp] lemma prod_hom (G H : CommGroupSchemeOver S) :
    (prod G H).hom = pullback.fst G.hom H.hom ≫ G.hom := rfl

/-! #### Base change -/

/-- The **base change** `G ×_S T` of a commutative group scheme along
`g : T ⟶ S`; the carrier is the actual fibre product and the structure morphism
is the second projection. -/
def baseChange (G : CommGroupSchemeOver S) (g : T ⟶ S) : CommGroupSchemeOver T :=
  letI : GrpObj (Over.mk (pullback.snd G.hom g)) := Over.grpObjMkPullbackSnd
  haveI : IsCommMonObj (Over.mk (pullback.snd G.hom g)) :=
    Over.isCommMonObj_mk_pullbackSnd
  ofOverComm (Over.mk (pullback.snd G.hom g))

@[simp] lemma baseChange_carrier (G : CommGroupSchemeOver S) (g : T ⟶ S) :
    (G.baseChange g).carrier = Limits.pullback G.hom g := rfl

@[simp] lemma baseChange_hom (G : CommGroupSchemeOver S) (g : T ⟶ S) :
    (G.baseChange g).hom = pullback.snd G.hom g := rfl

end CommGroupSchemeOver

end VasiuICM
