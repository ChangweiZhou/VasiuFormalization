import Mathlib.AlgebraicGeometry.Morphisms.Separated
import RequestProject.Crystalline.MultiplicationByN
import RequestProject.Crystalline.KernelGroupObject

/-!
# The actual `n`-torsion scheme of a commutative group scheme

For an actual commutative group scheme `G/S` this file constructs the **actual
scheme**

```text
G[n] = G ×_{[n], G, e} S
```

as the actual fibre product of the actual scheme morphisms
`[n] : G ⟶ G` (see `RequestProject/Crystalline/MultiplicationByN.lean`) and the
identity section `e : S ⟶ G`, i.e. as the actual kernel of multiplication by
`n`.  It is endowed with an actual commutative group scheme structure over `S`
(through the kernel machinery of
`RequestProject/Crystalline/KernelGroupObject.lean`), an actual closed
immersion into `G` when the structure morphism is separated, and actual
base-change morphisms.

No predicate `IsNTorsion` and no auxiliary type `TorsionSubgroup` occurs: the
torsion object is an actual scheme, constructed by an actual limit.

This is the object required for `A[p^n]` in Va3, §5.2.2 (`p`-divisible group of
the abelian scheme `A`) and §5.4 (local deformation).

## Main declarations

* `VasiuICM.CommGroupSchemeOver.torsionCarrier` — the actual scheme `G[n]`.
* `VasiuICM.CommGroupSchemeOver.torsion` — `G[n]` as an actual commutative group
  scheme over `S`.
* `VasiuICM.CommGroupSchemeOver.isClosedImmersion_torsionIncl` — `G[n] ⟶ G` is
  an actual closed immersion when `G ⟶ S` is separated.
* `VasiuICM.CommGroupSchemeOver.torsionBaseChange` — actual base-change morphism
  `(G ×_S T)[n] ⟶ G[n]`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace VasiuICM

namespace CommGroupSchemeOver

variable {S T : Scheme.{u}} (G : CommGroupSchemeOver S) (n : ℕ)

/-- Multiplication by `n` is an actual homomorphism of group objects in the
category of `S`-schemes. -/
instance mulByNOver_isMonHom : IsMonHom (G.mulByNOver n) :=
  inferInstanceAs (IsMonHom ((𝟙 G.overObj) ^ n))

/-- The unit of the hom-group `Hom_{Over S}(Y, G)` is the composite of the
structure morphism of `Y` with the identity section of `G`. -/
lemma one_over_left (Y : Over S) :
    (1 : Y ⟶ G.overObj).left = Y.hom ≫ G.one := rfl

/-- **The actual `n`-torsion scheme** `G[n] = G ×_{[n], G, e} S`, the actual
fibre product of multiplication by `n` and the identity section. -/
def torsionCarrier : Scheme.{u} := Limits.pullback (G.mulByN n) G.one

/-- The actual morphism `G[n] ⟶ G`. -/
def torsionIncl : G.torsionCarrier n ⟶ G.carrier := pullback.fst _ _

/-- The actual structure morphism `G[n] ⟶ S`. -/
def torsionStruct : G.torsionCarrier n ⟶ S := pullback.snd _ _

/-- The defining equation of the actual fibre product `G[n]`. -/
lemma torsionIncl_comp_mulByN :
    G.torsionIncl n ≫ G.mulByN n = G.torsionStruct n ≫ G.one :=
  pullback.condition

/-- The inclusion `G[n] ⟶ G` is a morphism over `S`. -/
lemma torsionIncl_comp_hom : G.torsionIncl n ≫ G.hom = G.torsionStruct n := by
  have h : G.torsionIncl n ≫ G.mulByN n ≫ G.hom
      = G.torsionStruct n ≫ G.one ≫ G.hom := by
    rw [← Category.assoc, ← Category.assoc, torsionIncl_comp_mulByN]
  rwa [G.mulByN_comp_hom, G.one_hom, Category.comp_id] at h

/-- `G[n]`, as an object of the category of `S`-schemes. -/
abbrev torsionOver : Over S := Over.mk (G.torsionStruct n)

/-- **`G[n]` represents the kernel of multiplication by `n`** on the functor of
points of `G` in the category of `S`-schemes. -/
def torsionRepresentableBy :
    (kerFunctor (G.mulByNOver n) ⋙ forget _).RepresentableBy (G.torsionOver n) where
  homEquiv {Y} :=
    { toFun h := ⟨Over.homMk (h.left ≫ G.torsionIncl n)
        (by
          show h.left ≫ G.torsionIncl n ≫ G.hom = Y.hom
          rw [torsionIncl_comp_hom]
          exact Over.w h), by
          show (Over.homMk (h.left ≫ G.torsionIncl n) _ : Y ⟶ G.overObj)
            ≫ G.mulByNOver n = 1
          apply Over.OverMorphism.ext
          rw [Over.comp_left, one_over_left]
          show (h.left ≫ G.torsionIncl n) ≫ G.mulByN n = Y.hom ≫ G.one
          rw [Category.assoc, torsionIncl_comp_mulByN, ← Category.assoc]
          exact congrArg (· ≫ G.one) (Over.w h)⟩
      invFun a := Over.homMk
        (pullback.lift a.1.left Y.hom (by
          have h := congrArg CommaMorphism.left a.2
          rw [Over.comp_left, one_over_left] at h
          exact h))
        (by
          show pullback.lift a.1.left Y.hom _ ≫ pullback.snd _ _ = Y.hom
          exact pullback.lift_snd _ _ _)
      left_inv h := by
        apply Over.OverMorphism.ext
        show pullback.lift (h.left ≫ G.torsionIncl n) Y.hom _ = h.left
        apply pullback.hom_ext
        · exact pullback.lift_fst _ _ _
        · rw [pullback.lift_snd]
          exact (Over.w h).symm
      right_inv a := by
        apply Subtype.ext
        apply Over.OverMorphism.ext
        show pullback.lift a.1.left Y.hom _ ≫ G.torsionIncl n = a.1.left
        exact pullback.lift_fst _ _ _ }
  homEquiv_comp {Y Z} g h := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    exact (Category.assoc g.left h.left (G.torsionIncl n)).symm

/-- The actual group-object structure on `G[n]` in the category of `S`-schemes. -/
def torsionGrpObj : GrpObj (G.torsionOver n) :=
  grpObjOfKernelRepresentableBy _ _ (G.torsionRepresentableBy n)

/-- The group-object structure on `G[n]` is commutative. -/
lemma torsionIsCommMonObj :
    letI := G.torsionGrpObj n
    IsCommMonObj (G.torsionOver n) := by
  letI := G.torsionGrpObj n
  exact isCommMonObj_of_kernel_representableBy (G.torsionOver n) (G.mulByNOver n)
    (G.torsionRepresentableBy n)

/-- **The actual `n`-torsion commutative group scheme** `G[n]` over `S`. -/
def torsion : CommGroupSchemeOver S :=
  letI := G.torsionGrpObj n
  haveI := G.torsionIsCommMonObj n
  ofOverComm (G.torsionOver n)

@[simp] lemma torsion_carrier : (G.torsion n).carrier = G.torsionCarrier n := rfl

@[simp] lemma torsion_hom : (G.torsion n).hom = G.torsionStruct n := rfl

/-! ### The inclusion into `G` is a closed immersion -/

/-- The identity section of a group scheme with separated structure morphism is an
actual closed immersion. -/
instance isClosedImmersion_one [IsSeparated G.hom] : IsClosedImmersion G.one := by
  haveI : IsClosedImmersion (G.one ≫ G.hom) := by
    rw [G.one_hom]; infer_instance
  exact IsClosedImmersion.of_comp G.one G.hom

/-- **The actual inclusion `G[n] ⟶ G` is a closed immersion** whenever the
structure morphism of `G` is separated, since it is the base change of the
identity section along multiplication by `n`. -/
instance isClosedImmersion_torsionIncl [IsSeparated G.hom] :
    IsClosedImmersion (G.torsionIncl n) := by
  show IsClosedImmersion (pullback.fst (G.mulByN n) G.one)
  infer_instance

/-! ### Base change -/

variable (g : T ⟶ S)

/-- **The actual base-change morphism** `(G ×_S T)[n] ⟶ G[n]`. -/
def torsionBaseChange : (G.baseChange g).torsionCarrier n ⟶ G.torsionCarrier n :=
  pullback.lift ((G.baseChange g).torsionIncl n ≫ pullback.fst G.hom g)
    ((G.baseChange g).torsionStruct n ≫ g)
    (by
      have h1 : (G.baseChange g).torsionIncl n ≫ (G.baseChange g).mulByN n
          = (G.baseChange g).torsionStruct n ≫ (G.baseChange g).one :=
        (G.baseChange g).torsionIncl_comp_mulByN n
      calc ((G.baseChange g).torsionIncl n ≫ pullback.fst G.hom g) ≫ G.mulByN n
          = (G.baseChange g).torsionIncl n ≫ (G.baseChange g).mulByN n
              ≫ pullback.fst G.hom g := by
            rw [Category.assoc, ← G.mulByN_baseChange g n]
        _ = (G.baseChange g).torsionStruct n ≫ (G.baseChange g).one
              ≫ pullback.fst G.hom g := by rw [← Category.assoc, h1, Category.assoc]
        _ = ((G.baseChange g).torsionStruct n ≫ g) ≫ G.one := by
            rw [G.baseChange_one_comp_fst g, Category.assoc])

@[simp] lemma torsionBaseChange_comp_incl :
    G.torsionBaseChange n g ≫ G.torsionIncl n
      = (G.baseChange g).torsionIncl n ≫ pullback.fst G.hom g :=
  pullback.lift_fst _ _ _

@[simp] lemma torsionBaseChange_comp_struct :
    G.torsionBaseChange n g ≫ G.torsionStruct n
      = (G.baseChange g).torsionStruct n ≫ g :=
  pullback.lift_snd _ _ _

end CommGroupSchemeOver

end VasiuICM
