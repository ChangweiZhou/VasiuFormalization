import RequestProject.Reuse.FrobeniusNilTestFunctor
import Mathlib.CategoryTheory.NatTrans
noncomputable section
namespace VasiuFrobeniusNilTest
open CategoryTheory VasiuICM
universe uA uX
variable (A : Type uA) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
def frobeniusNatTrans : 𝟭 (AugmentationNilAlgebra.{uA,uX} A) ⟶ twistFunctor A p where
  app X := frobeniusHom A p X
  naturality {X Y} φ := (twistHom_frobenius A p X Y φ).symm

theorem frobeniusNatTrans_app (X : AugmentationNilAlgebra.{uA,uX} A) :
    (frobeniusNatTrans A p).app X = frobeniusHom A p X := rfl
end VasiuFrobeniusNilTest
set_option pp.universes true
#check @VasiuFrobeniusNilTest.frobeniusNatTrans
#print axioms VasiuFrobeniusNilTest.frobeniusNatTrans
#check @VasiuFrobeniusNilTest.frobeniusNatTrans_app
#print axioms VasiuFrobeniusNilTest.frobeniusNatTrans_app
