import RequestProject.Reuse.FrobeniusNilTestTwist
set_option pp.universes true
noncomputable section
namespace VasiuFrobeniusNilTest
universe uA uX
namespace OriginalConsumer
def consume_Carrier (_A : Type uA) (_p : ℕ) (X : Type uX) : Type uX := VasiuFrobeniusNilTest.Carrier _A _p X

variable (A : Type uA) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [ht : IsScalarTower A X X] [hc : SMulCommClass A X X]
def consume_carrierRing : NonUnitalCommRing (Carrier A p X) := VasiuFrobeniusNilTest.carrierRing A p X

def consume_carrierModule : Module A (Carrier A p X) := VasiuFrobeniusNilTest.carrierModule A p X

def consume_carrierTower : IsScalarTower A (Carrier A p X) (Carrier A p X) := VasiuFrobeniusNilTest.carrierTower A p X

def consume_carrierSMulComm : SMulCommClass A (Carrier A p X) (Carrier A p X) := VasiuFrobeniusNilTest.carrierSMulComm A p X

def consume_of : X ≃+ Carrier A p X := VasiuFrobeniusNilTest.of A p X

def consume_of_mul (x y : X) : of A p X (x * y) = of A p X x * of A p X y := VasiuFrobeniusNilTest.of_mul A p X x y

def consume_smul_of (a : A) (x : X) : a • of A p X x = of A p X ((frobenius A p) a • x) := VasiuFrobeniusNilTest.smul_of A p X a x

local instance consumerUnitizationCharP : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
def consume_frobeniusValue (x : X) : X := VasiuFrobeniusNilTest.frobeniusValue A p X x

def consume_inr_frobeniusValue (x : X) : (frobeniusValue A p X x : Unitization A X) = frobenius (Unitization A X) p (x : Unitization A X) := VasiuFrobeniusNilTest.inr_frobeniusValue A p X x

def consume_frobeniusHom : X →ₙₐ[A] Carrier A p X := VasiuFrobeniusNilTest.frobeniusHom A p X

def consume_frobeniusHom_apply (x : X) : frobeniusHom A p X x = of A p X (frobeniusValue A p X x) := VasiuFrobeniusNilTest.frobeniusHom_apply A p X x

def consume_frobeniusHom_fields : X →ₙₐ[A] Carrier A p X :=
  { toFun := frobeniusHom A p X
    map_zero' := (frobeniusHom A p X).map_zero
    map_add' := (frobeniusHom A p X).map_add
    map_mul' := (frobeniusHom A p X).map_mul
    map_smul' := (frobeniusHom A p X).map_smul }
end OriginalConsumer
end VasiuFrobeniusNilTest
