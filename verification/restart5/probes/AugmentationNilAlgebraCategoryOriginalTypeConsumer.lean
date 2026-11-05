import RequestProject.Reuse.AugmentationNilAlgebraCategory
open VasiuICM CategoryTheory
namespace AugmentationNilAlgebraCategoryOriginalConsumer
universe uA uX
variable (A : Type uA) [CommRing A]
abbrev carrierType : Type (max uA (uX+1)) := AugmentationNilAlgebra.{uA,uX} A
example (X : AugmentationNilAlgebra.{uA,uX} A) : Type uX := X.carrier
example (X : AugmentationNilAlgebra.{uA,uX} A) : NonUnitalCommRing X.carrier := X.ringStructure
example (X : AugmentationNilAlgebra.{uA,uX} A) : Module A X.carrier := X.moduleStructure
example (X : AugmentationNilAlgebra.{uA,uX} A) : IsScalarTower A X.carrier X.carrier := X.scalarTower
example (X : AugmentationNilAlgebra.{uA,uX} A) : SMulCommClass A X.carrier X.carrier := X.commutingScalars
example (X : AugmentationNilAlgebra.{uA,uX} A) :
    ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X.carrier)) ^ d = ⊥ := X.nilpotent
example : CoeSort (AugmentationNilAlgebra.{uA,uX} A) (Type uX) := VasiuICM.augmentationNilCoeSort A
example (X : Type uX) [NonUnitalCommRing X] [Module A X]
    [IsScalarTower A X X] [SMulCommClass A X X]
    (hNX : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ d = ⊥) :
    AugmentationNilAlgebra.{uA,uX} A := VasiuICM.AugmentationNilAlgebra.of A X hNX
example : Category (AugmentationNilAlgebra.{uA,uX} A) := VasiuICM.augmentationNilCategory A
example : ConcreteCategory (AugmentationNilAlgebra.{uA,uX} A) (fun X Y => X →ₙₐ[A] Y) := VasiuICM.augmentationNilConcreteCategory A
example (X : AugmentationNilAlgebra.{uA,uX} A) (x : X) :
    (𝟙 X : X →ₙₐ[A] X) x = x := VasiuICM.augmentationNil_id_apply A X x
example (X Y Z : AugmentationNilAlgebra.{uA,uX} A)
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : (f ≫ g) x = g (f x) :=
  VasiuICM.augmentationNil_comp_apply A X Y Z f g x
end AugmentationNilAlgebraCategoryOriginalConsumer
