import RequestProject.Reuse.NilpotentSplitTestMap
import Mathlib.CategoryTheory.ConcreteCategory.Basic
namespace VasiuICM
open CategoryTheory
universe uA uX
/-- Actual nonunital commutative A-algebras with nilpotent Unitization augmentation ideal. -/
structure AugmentationNilAlgebra (A : Type uA) [CommRing A] where
  carrier : Type uX
  [ringStructure : NonUnitalCommRing carrier]
  [moduleStructure : Module A carrier]
  [scalarTower : IsScalarTower A carrier carrier]
  [commutingScalars : SMulCommClass A carrier carrier]
  nilpotent : ∃ d : ℕ,
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A carrier)) ^ d = ⊥
attribute [instance] AugmentationNilAlgebra.ringStructure
  AugmentationNilAlgebra.moduleStructure AugmentationNilAlgebra.scalarTower
  AugmentationNilAlgebra.commutingScalars
instance augmentationNilCoeSort (A : Type uA) [CommRing A] :
    CoeSort (AugmentationNilAlgebra.{uA,uX} A) (Type uX) :=
  ⟨AugmentationNilAlgebra.carrier⟩
variable (A : Type uA) [CommRing A]
/-- Bundling retains the actual algebra, including its multiplication. -/
abbrev AugmentationNilAlgebra.of (X : Type uX) [NonUnitalCommRing X] [Module A X]
    [IsScalarTower A X X] [SMulCommClass A X X]
    (hNX : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ d = ⊥) :
    AugmentationNilAlgebra.{uA,uX} A where
  carrier := X
  ringStructure := inferInstance
  moduleStructure := inferInstance
  scalarTower := inferInstance
  commutingScalars := inferInstance
  nilpotent := hNX
/-- Morphisms are the actual nonunital algebra homomorphisms. -/
instance augmentationNilCategory : Category (AugmentationNilAlgebra.{uA,uX} A) where
  Hom X Y := X →ₙₐ[A] Y
  id X := NonUnitalAlgHom.id A X
  comp f g := g.comp f
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl
instance augmentationNilConcreteCategory :
    ConcreteCategory (AugmentationNilAlgebra.{uA,uX} A) (fun X Y => X →ₙₐ[A] Y) where
  hom f := f
  ofHom f := f
theorem augmentationNil_id_apply (X : AugmentationNilAlgebra.{uA,uX} A) (x : X) :
    (𝟙 X : X →ₙₐ[A] X) x = x := rfl
theorem augmentationNil_comp_apply (X Y Z : AugmentationNilAlgebra.{uA,uX} A)
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : (f ≫ g) x = g (f x) := rfl
end VasiuICM
