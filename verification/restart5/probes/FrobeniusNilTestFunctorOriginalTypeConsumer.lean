import RequestProject.Reuse.FrobeniusNilTestFunctor
set_option pp.universes true
noncomputable section
namespace VasiuFrobeniusNilTest
open CategoryTheory VasiuICM
universe uA uX
variable (A : Type uA) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
def consume_twistFunctor : AugmentationNilAlgebra.{uA,uX} A ⥤ AugmentationNilAlgebra.{uA,uX} A := twistFunctor A p
example (X : AugmentationNilAlgebra.{uA,uX} A) : (twistFunctor A p).obj X = nilObject A p X X.nilpotent := rfl
example (X Y : AugmentationNilAlgebra.{uA,uX} A) (φ : X ⟶ Y) : (twistFunctor A p).map φ = twistHom A p X Y φ := rfl
example (X : AugmentationNilAlgebra.{uA,uX} A) : (twistFunctor A p).map (𝟙 X) = 𝟙 ((twistFunctor A p).obj X) := (twistFunctor A p).map_id X
example (X Y Z : AugmentationNilAlgebra.{uA,uX} A) (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (twistFunctor A p).map (φ ≫ ψ) = (twistFunctor A p).map φ ≫ (twistFunctor A p).map ψ := (twistFunctor A p).map_comp φ ψ

def consume_twistFunctor_constructor : AugmentationNilAlgebra.{uA,uX} A ⥤ AugmentationNilAlgebra.{uA,uX} A where
  obj := (twistFunctor A p).obj
  map := (twistFunctor A p).map
  map_id := (twistFunctor A p).map_id
  map_comp := (twistFunctor A p).map_comp
example : consume_twistFunctor_constructor A p = twistFunctor A p := rfl
example (X : AugmentationNilAlgebra.{uA,uX} A) : ((twistFunctor A p).obj X).carrier = Carrier A p X := rfl
example (X : AugmentationNilAlgebra.{uA,uX} A) : ((twistFunctor A p).obj X).nilpotent = augmentation_nilpotent A p X X.nilpotent := rfl
example (X : AugmentationNilAlgebra.{uA,uX} A) (a : A) (x : X) :
    a • (of A p X x : (twistFunctor A p).obj X) = of A p X ((frobenius A p) a • x) := rfl
example (X : AugmentationNilAlgebra.{uA,uX} A) (x y : X) :
    (of A p X x : (twistFunctor A p).obj X) * of A p X y = of A p X (x*y) := rfl
end VasiuFrobeniusNilTest
