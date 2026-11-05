import RequestProject.Reuse.FrobeniusNilTestUnitization
set_option pp.universes true
noncomputable section
namespace VasiuFrobeniusNilTest
universe uA uX
variable (A : Type uA) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [ht : IsScalarTower A X X] [hc : SMulCommClass A X X]
local instance unitizationFactorConsumerCharP : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
namespace OriginalConsumer
def consume_theta : (Unitization A (Carrier A p X)) →+* (Unitization A X) := VasiuFrobeniusNilTest.theta A p X 

def consume_theta_fst (x : (Unitization A (Carrier A p X))) : (theta A p X x).fst = (frobenius A p) x.fst := VasiuFrobeniusNilTest.theta_fst A p X x

def consume_theta_snd (x : (Unitization A (Carrier A p X))) : (theta A p X x).snd = (of A p X).symm x.snd := VasiuFrobeniusNilTest.theta_snd A p X x

def consume_theta_inr (x : X) : theta A p X ((of A p X x) : (Unitization A (Carrier A p X))) = (x : (Unitization A X)) := VasiuFrobeniusNilTest.theta_inr A p X x

def consume_augmentation_theta : (VasiuNilpotentSplitTest.augmentation A X).comp (theta A p X) = (frobenius A p).comp (VasiuNilpotentSplitTest.augmentation A (Carrier A p X)) := VasiuFrobeniusNilTest.augmentation_theta A p X 

def consume_theta_section : (theta A p X).comp (VasiuNilpotentSplitTest.sectionMap A (Carrier A p X)) = (VasiuNilpotentSplitTest.sectionMap A X).comp (frobenius A p) := VasiuFrobeniusNilTest.theta_section A p X 

def consume_phi : (Unitization A X) →+* (Unitization A (Carrier A p X)) := VasiuFrobeniusNilTest.phi A p X 

def consume_phi_fst (x : (Unitization A X)) : (phi A p X x).fst = x.fst := VasiuFrobeniusNilTest.phi_fst A p X x

def consume_phi_snd (x : (Unitization A X)) : (phi A p X x).snd = of A p X (frobeniusValue A p X x.snd) := VasiuFrobeniusNilTest.phi_snd A p X x

def consume_augmentation_phi : (VasiuNilpotentSplitTest.augmentation A (Carrier A p X)).comp (phi A p X) = (VasiuNilpotentSplitTest.augmentation A X) := VasiuFrobeniusNilTest.augmentation_phi A p X 

def consume_phi_section : (phi A p X).comp (VasiuNilpotentSplitTest.sectionMap A X) = (VasiuNilpotentSplitTest.sectionMap A (Carrier A p X)) := VasiuFrobeniusNilTest.phi_section A p X 

def consume_theta_phi : (theta A p X).comp (phi A p X) = frobenius (Unitization A X) p := VasiuFrobeniusNilTest.theta_phi A p X 

def consume_theta_kernel_injective (x y : (Unitization A (Carrier A p X))) (hx : x ∈ RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X))) (hy : y ∈ RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X))) (hxy : theta A p X x = theta A p X y) : x = y := VasiuFrobeniusNilTest.theta_kernel_injective A p X x y hx hy hxy

def consume_theta_kernel_lift (y : (Unitization A X)) (hy : y ∈ RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) : ∃ x : (Unitization A (Carrier A p X)), x ∈ RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X)) ∧ theta A p X x = y := VasiuFrobeniusNilTest.theta_kernel_lift A p X y hy

def consume_theta_fields : (Unitization A (Carrier A p X)) →+* (Unitization A X) :=
  { toFun := theta A p X
    map_zero' := (theta A p X).map_zero
    map_one' := (theta A p X).map_one
    map_add' := (theta A p X).map_add
    map_mul' := (theta A p X).map_mul }
def consume_phi_fields : (Unitization A X) →+* (Unitization A (Carrier A p X)) :=
  { toFun := phi A p X
    map_zero' := (phi A p X).map_zero
    map_one' := (phi A p X).map_one
    map_add' := (phi A p X).map_add
    map_mul' := (phi A p X).map_mul }
end OriginalConsumer
end VasiuFrobeniusNilTest
