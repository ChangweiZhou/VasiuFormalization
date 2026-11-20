import RequestProject.Reuse.SquareZeroModuleNilEmbedding
import Mathlib.Algebra.Category.Grp.Basic

/-!
Status: accepted M1910–M1916 source; see
verification/publication-20261107-M1916/STATUS_ERRATUM.json. The original
drafting-status header was replaced comment-only after publication; the
recorded accepted_sha256 refers to the pre-edit bytes at commit de0c8c21.

An actual nil algebra whose native product is zero is isomorphic to the
existing square-zero wrapper on its native A-module. Both maps are identity
functions on elements. No instance on the original algebra is replaced.
The final additive equivalence uses only functor composition and identity.
-/
noncomputable section
open CategoryTheory

namespace VasiuICM.AugmentationNilAlgebra
universe uA uG
variable (A : Type uA) [CommRing A]
-- The common test/base universe is intentional throughout this bridge.
variable (X : AugmentationNilAlgebra.{uA,uA} A)
  (hmul : ∀ x y : X, x * y = 0)

/-- The identity function from the native algebra to the existing wrapper.
Only multiplicativity uses the supplied law on the native multiplication. -/
def toSquareZero : X →ₙₐ[A] squareZeroModuleNilObject A X where
  toFun := VasiuSquareZeroModule.ofModule X
  map_zero' := rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  map_mul' := by
    intro x y
    change VasiuSquareZeroModule.ofModule X (x * y) =
      (0 : VasiuSquareZeroModule.Carrier X)
    rw [hmul x y]
    rfl

/-- The reverse identity function lands in the original ring structure. -/
def fromSquareZero : squareZeroModuleNilObject A X →ₙₐ[A] X where
  toFun := VasiuSquareZeroModule.linearEquiv A X
  map_zero' := (VasiuSquareZeroModule.linearEquiv A X).map_zero
  map_add' := (VasiuSquareZeroModule.linearEquiv A X).map_add
  map_smul' := (VasiuSquareZeroModule.linearEquiv A X).map_smul
  map_mul' := by
    intro x y
    change (0 : X) =
      (VasiuSquareZeroModule.linearEquiv A X x) *
      (VasiuSquareZeroModule.linearEquiv A X y)
    exact (hmul _ _).symm

@[simp] theorem toSquareZero_apply (x : X) :
    toSquareZero A X hmul x = VasiuSquareZeroModule.ofModule X x := rfl

@[simp] theorem fromSquareZero_apply (x : squareZeroModuleNilObject A X) :
    fromSquareZero A X hmul x = VasiuSquareZeroModule.linearEquiv A X x := rfl

/-- Literal equality of the actual native nonunital algebra maps. -/
@[simp] theorem fromSquareZero_comp_toSquareZero :
    (fromSquareZero A X hmul).comp (toSquareZero A X hmul) =
      NonUnitalAlgHom.id A X := by
  ext x
  rfl

/-- Literal equality of the actual nonunital maps on the existing wrapper. -/
@[simp] theorem toSquareZero_comp_fromSquareZero :
    (toSquareZero A X hmul).comp (fromSquareZero A X hmul) =
      NonUnitalAlgHom.id A (squareZeroModuleNilObject A X) := by
  ext x
  rfl

/-- No equality of bundled objects or replacement of X's instances is used. -/
def squareZeroIso : X ≅ squareZeroModuleNilObject A X where
  hom := toSquareZero A X hmul
  inv := fromSquareZero A X hmul
  hom_inv_id := fromSquareZero_comp_toSquareZero A X hmul
  inv_hom_id := toSquareZero_comp_fromSquareZero A X hmul

variable (G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{uG})

/-- The forward and reverse functions are exactly the actual functor maps.
This uses no zero-map preservation or additivity on hom sets. -/
def squareZeroFunctorAddEquiv : G.obj X ≃+ G.obj (squareZeroModuleNilObject A X) where
  toFun := (G.map (X := X) (Y := squareZeroModuleNilObject A X)
    (toSquareZero A X hmul)).hom
  invFun := (G.map (X := squareZeroModuleNilObject A X) (Y := X)
    (fromSquareZero A X hmul)).hom
  left_inv := by
    intro z
    exact congrArg (fun f => f.hom z)
      (G.mapIso (squareZeroIso A X hmul)).hom_inv_id
  right_inv := by
    intro z
    exact congrArg (fun f => f.hom z)
      (G.mapIso (squareZeroIso A X hmul)).inv_hom_id
  map_add' := (G.map (X := X) (Y := squareZeroModuleNilObject A X)
    (toSquareZero A X hmul)).hom.map_add

@[simp] theorem squareZeroFunctorAddEquiv_toAddMonoidHom :
    (squareZeroFunctorAddEquiv A X hmul G).toAddMonoidHom =
      (G.map (X := X) (Y := squareZeroModuleNilObject A X)
    (toSquareZero A X hmul)).hom := rfl

@[simp] theorem squareZeroFunctorAddEquiv_symm_toAddMonoidHom :
    (squareZeroFunctorAddEquiv A X hmul G).symm.toAddMonoidHom =
      (G.map (X := squareZeroModuleNilObject A X) (Y := X)
    (fromSquareZero A X hmul)).hom := rfl

end VasiuICM.AugmentationNilAlgebra

-- Commands for later focused checking, not evidence of a run.
set_option pp.universes true
#check @VasiuICM.AugmentationNilAlgebra.toSquareZero
#print axioms VasiuICM.AugmentationNilAlgebra.toSquareZero
#check @VasiuICM.AugmentationNilAlgebra.fromSquareZero
#print axioms VasiuICM.AugmentationNilAlgebra.fromSquareZero
#check @VasiuICM.AugmentationNilAlgebra.toSquareZero_apply
#print axioms VasiuICM.AugmentationNilAlgebra.toSquareZero_apply
#check @VasiuICM.AugmentationNilAlgebra.fromSquareZero_apply
#print axioms VasiuICM.AugmentationNilAlgebra.fromSquareZero_apply
#check @VasiuICM.AugmentationNilAlgebra.fromSquareZero_comp_toSquareZero
#print axioms VasiuICM.AugmentationNilAlgebra.fromSquareZero_comp_toSquareZero
#check @VasiuICM.AugmentationNilAlgebra.toSquareZero_comp_fromSquareZero
#print axioms VasiuICM.AugmentationNilAlgebra.toSquareZero_comp_fromSquareZero
#check @VasiuICM.AugmentationNilAlgebra.squareZeroIso
#print axioms VasiuICM.AugmentationNilAlgebra.squareZeroIso
#check @VasiuICM.AugmentationNilAlgebra.squareZeroFunctorAddEquiv
#print axioms VasiuICM.AugmentationNilAlgebra.squareZeroFunctorAddEquiv
#check @VasiuICM.AugmentationNilAlgebra.squareZeroFunctorAddEquiv_toAddMonoidHom
#print axioms VasiuICM.AugmentationNilAlgebra.squareZeroFunctorAddEquiv_toAddMonoidHom
#check @VasiuICM.AugmentationNilAlgebra.squareZeroFunctorAddEquiv_symm_toAddMonoidHom
#print axioms VasiuICM.AugmentationNilAlgebra.squareZeroFunctorAddEquiv_symm_toAddMonoidHom
