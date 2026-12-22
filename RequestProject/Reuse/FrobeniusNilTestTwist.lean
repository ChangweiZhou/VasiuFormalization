import RequestProject.Reuse.NilpotentSplitTestMap
import Mathlib.Algebra.CharP.Frobenius
noncomputable section
namespace VasiuFrobeniusNilTest
universe uA uX
def Carrier (_A : Type uA) (_p : ℕ) (X : Type uX) : Type uX := by
  exact X

variable (A : Type uA) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [ht : IsScalarTower A X X] [hc : SMulCommClass A X X]
instance carrierRing : NonUnitalCommRing (Carrier A p X) := by
  exact inferInstanceAs (NonUnitalCommRing X)

instance carrierModule : Module A (Carrier A p X) := by
  exact Module.compHom X (frobenius A p)

instance carrierTower : IsScalarTower A (Carrier A p X) (Carrier A p X) := by
  refine ⟨fun a x y => ?_⟩
  simpa only [carrierModule, Module.compHom, Carrier, carrierRing] using! (ht.smul_assoc ((frobenius A p) a) x y)

instance carrierSMulComm : SMulCommClass A (Carrier A p X) (Carrier A p X) := by
  refine ⟨fun a x y => ?_⟩
  simpa only [carrierModule, Module.compHom, Carrier, carrierRing] using! (hc.smul_comm ((frobenius A p) a) x y)

def of : X ≃+ Carrier A p X := by
  exact AddEquiv.refl X

omit [CommRing A] [Fact p.Prime] [CharP A p] [Module A X] [IsScalarTower A X X] [SMulCommClass A X X] in
theorem of_mul (x y : X) : of A p X (x * y) = of A p X x * of A p X y := by
  rfl

omit [IsScalarTower A X X] [SMulCommClass A X X] in
theorem smul_of (a : A) (x : X) : a • of A p X x = of A p X ((frobenius A p) a • x) := by
  rfl

local instance originalUnitizationCharP : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
def frobeniusValue (x : X) : X := by
  exact (frobenius (Unitization A X) p (x : Unitization A X)).snd

theorem inr_frobeniusValue (x : X) : (frobeniusValue A p X x : Unitization A X) = frobenius (Unitization A X) p (x : Unitization A X) := by
  have hf : (frobenius (Unitization A X) p (x : Unitization A X)).fst = 0 := by
    change (VasiuNilpotentSplitTest.augmentation A X) (frobenius (Unitization A X) p (x : Unitization A X)) = 0
    rw [RingHom.map_frobenius]
    exact map_zero (frobenius A p)
  apply Unitization.ext
  · exact hf.symm
  · rfl

def frobeniusHom : X →ₙₐ[A] Carrier A p X := by
  refine { toFun := fun x => of A p X (frobeniusValue A p X x), map_zero' := ?_, map_add' := ?_, map_mul' := ?_, map_smul' := ?_ }
  · intro a x
    change frobeniusValue A p X (a • x) = (frobenius A p) a • frobeniusValue A p X x
    apply Unitization.inr_injective (R := A)
    simpa only [inr_frobeniusValue, Unitization.inr_smul] using!
      (LinearMap.frobenius A (Unitization A X) p).map_smulₛₗ a (x : Unitization A X)
  · change frobeniusValue A p X 0 = 0
    apply Unitization.inr_injective (R := A)
    simp only [inr_frobeniusValue, Unitization.inr_zero, map_zero]
  · intro x y
    change frobeniusValue A p X (x+y) = frobeniusValue A p X x + frobeniusValue A p X y
    apply Unitization.inr_injective (R := A)
    simp only [Unitization.inr_add, inr_frobeniusValue, map_add]
  · intro x y
    change frobeniusValue A p X (x*y) = frobeniusValue A p X x * frobeniusValue A p X y
    apply Unitization.inr_injective (R := A)
    simp only [Unitization.inr_mul, inr_frobeniusValue, map_mul]

theorem frobeniusHom_apply (x : X) : frobeniusHom A p X x = of A p X (frobeniusValue A p X x) := by
  rfl

end VasiuFrobeniusNilTest
set_option pp.universes true
#check @VasiuFrobeniusNilTest.Carrier
#print axioms VasiuFrobeniusNilTest.Carrier
#check @VasiuFrobeniusNilTest.carrierRing
#print axioms VasiuFrobeniusNilTest.carrierRing
#check @VasiuFrobeniusNilTest.carrierModule
#print axioms VasiuFrobeniusNilTest.carrierModule
#check @VasiuFrobeniusNilTest.carrierTower
#print axioms VasiuFrobeniusNilTest.carrierTower
#check @VasiuFrobeniusNilTest.carrierSMulComm
#print axioms VasiuFrobeniusNilTest.carrierSMulComm
#check @VasiuFrobeniusNilTest.of
#print axioms VasiuFrobeniusNilTest.of
#check @VasiuFrobeniusNilTest.of_mul
#print axioms VasiuFrobeniusNilTest.of_mul
#check @VasiuFrobeniusNilTest.smul_of
#print axioms VasiuFrobeniusNilTest.smul_of
#check @VasiuFrobeniusNilTest.frobeniusValue
#print axioms VasiuFrobeniusNilTest.frobeniusValue
#check @VasiuFrobeniusNilTest.inr_frobeniusValue
#print axioms VasiuFrobeniusNilTest.inr_frobeniusValue
#check @VasiuFrobeniusNilTest.frobeniusHom
#print axioms VasiuFrobeniusNilTest.frobeniusHom
#check @VasiuFrobeniusNilTest.frobeniusHom_apply
#print axioms VasiuFrobeniusNilTest.frobeniusHom_apply
