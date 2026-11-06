import RequestProject.Reuse.FrobeniusNilTestNilpotence
import RequestProject.Reuse.FrobeniusNilTestMaps
import Mathlib.CategoryTheory.Functor.Basic
noncomputable section
namespace VasiuFrobeniusNilTest
open CategoryTheory VasiuICM
universe uA uX
variable (A : Type uA) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
def twistFunctor : AugmentationNilAlgebra.{uA,uX} A ⥤ AugmentationNilAlgebra.{uA,uX} A where
  obj X := nilObject A p X X.nilpotent
  map {X Y} φ := twistHom A p X Y φ
  map_id X := twistHom_id A p X
  map_comp {X Y Z} φ ψ := (twistHom_comp A p X Y φ Z ψ).symm

theorem twistFunctor_obj (X : AugmentationNilAlgebra.{uA,uX} A) :
    (twistFunctor A p).obj X = nilObject A p X X.nilpotent := rfl

theorem twistFunctor_map (X Y : AugmentationNilAlgebra.{uA,uX} A) (φ : X ⟶ Y) :
    (twistFunctor A p).map φ = twistHom A p X Y φ := rfl
end VasiuFrobeniusNilTest
set_option pp.universes true
#check @VasiuFrobeniusNilTest.twistFunctor
#print axioms VasiuFrobeniusNilTest.twistFunctor
#check @VasiuFrobeniusNilTest.twistFunctor_obj
#print axioms VasiuFrobeniusNilTest.twistFunctor_obj
#check @VasiuFrobeniusNilTest.twistFunctor_map
#print axioms VasiuFrobeniusNilTest.twistFunctor_map
