import RequestProject.Reuse.FrobeniusNilTestNilpotence
set_option pp.universes true
noncomputable section
namespace VasiuFrobeniusNilTest
universe uA uX
variable (A : Type uA) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [ht : IsScalarTower A X X] [hc : SMulCommClass A X X]
namespace OriginalConsumer
def consume_theta_augmentation_map_le : Ideal.map (theta A p X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X))) ≤ (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) := VasiuFrobeniusNilTest.theta_augmentation_map_le A p X 

def consume_augmentation_pow_eq_bot (d : ℕ) (hdpos : 0 < d) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥) : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X)))^d = ⊥ := VasiuFrobeniusNilTest.augmentation_pow_eq_bot A p X d hdpos hd

def consume_augmentation_pow_succ_eq_bot (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥) : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X)))^(d+1) = ⊥ := VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p X d hd

def consume_augmentation_nilpotent (hNX : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥) : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X)))^d = ⊥ := VasiuFrobeniusNilTest.augmentation_nilpotent A p X hNX

def consume_nilObject (hNX : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥) : VasiuICM.AugmentationNilAlgebra.{uA,uX} A := VasiuFrobeniusNilTest.nilObject A p X hNX

def consume_nilObject_fields (hNX : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥) : VasiuICM.AugmentationNilAlgebra.{uA,uX} A :=
  { carrier := (nilObject A p X hNX).carrier
    ringStructure := (nilObject A p X hNX).ringStructure
    moduleStructure := (nilObject A p X hNX).moduleStructure
    scalarTower := (nilObject A p X hNX).scalarTower
    commutingScalars := (nilObject A p X hNX).commutingScalars
    nilpotent := (nilObject A p X hNX).nilpotent }
end OriginalConsumer
end VasiuFrobeniusNilTest
