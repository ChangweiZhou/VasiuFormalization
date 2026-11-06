import RequestProject.Reuse.FrobeniusNilTestFrobeniusNatTrans
set_option pp.universes true
noncomputable section
namespace VasiuFrobeniusNilTest
open CategoryTheory VasiuICM
universe uA uX
variable (A : Type uA) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
def consume_frobeniusNatTrans : 𝟭 (AugmentationNilAlgebra.{uA,uX} A) ⟶ twistFunctor A p := frobeniusNatTrans A p
example (X : AugmentationNilAlgebra.{uA,uX} A) : (frobeniusNatTrans A p).app X = frobeniusHom A p X := rfl
example (X Y : AugmentationNilAlgebra.{uA,uX} A) (φ : X ⟶ Y) :
    φ ≫ (frobeniusNatTrans A p).app Y = (frobeniusNatTrans A p).app X ≫ (twistFunctor A p).map φ :=
  (frobeniusNatTrans A p).naturality φ

def consume_frobeniusNatTrans_constructor : 𝟭 (AugmentationNilAlgebra.{uA,uX} A) ⟶ twistFunctor A p where
  app := (frobeniusNatTrans A p).app
  naturality := (frobeniusNatTrans A p).naturality
example : consume_frobeniusNatTrans_constructor A p = frobeniusNatTrans A p := rfl
example (X : AugmentationNilAlgebra.{uA,uX} A) (x : X) :
    (frobeniusNatTrans A p).app X x = of A p X (frobeniusValue A p X x) := rfl
end VasiuFrobeniusNilTest
