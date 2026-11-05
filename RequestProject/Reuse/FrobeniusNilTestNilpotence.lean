import RequestProject.Reuse.FrobeniusNilTestUnitization
import RequestProject.Reuse.IdealwiseInjectiveNilpotence
import RequestProject.Reuse.AugmentationNilAlgebraCategory
noncomputable section
namespace VasiuFrobeniusNilTest
universe uA uX
variable (A : Type uA) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [ht : IsScalarTower A X X] [hc : SMulCommClass A X X]
theorem theta_augmentation_map_le : Ideal.map (theta A p X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X))) ≤ (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change (theta A p X x).fst = 0
  rw [theta_fst, show x.fst = 0 from hx, map_zero]

theorem augmentation_pow_eq_bot (d : ℕ) (hdpos : 0 < d) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥) : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X)))^d = ⊥ := by
  exact VasiuICM.ideal_pow_eq_bot_of_injOn (Unitization A (Carrier A p X)) (Unitization A X) (theta A p X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X))) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) (theta_augmentation_map_le A p X) (fun x hx y hy hxy => theta_kernel_injective A p X x y hx hy hxy) d hdpos hd

theorem augmentation_pow_succ_eq_bot (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥) : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X)))^(d+1) = ⊥ := by
  exact VasiuICM.ideal_pow_succ_eq_bot_of_injOn (Unitization A (Carrier A p X)) (Unitization A X) (theta A p X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X))) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) (theta_augmentation_map_le A p X) (fun x hx y hy hxy => theta_kernel_injective A p X x y hx hy hxy) d hd

theorem augmentation_nilpotent (hNX : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥) : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X)))^d = ⊥ := by
  obtain ⟨d, hd⟩ := hNX
  exact ⟨d+1, augmentation_pow_succ_eq_bot A p X d hd⟩

def nilObject (hNX : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥) : VasiuICM.AugmentationNilAlgebra.{uA,uX} A := by
  exact VasiuICM.AugmentationNilAlgebra.of A (Carrier A p X) (augmentation_nilpotent A p X hNX)

end VasiuFrobeniusNilTest
set_option pp.universes true
#check @VasiuFrobeniusNilTest.theta_augmentation_map_le
#print axioms VasiuFrobeniusNilTest.theta_augmentation_map_le
#check @VasiuFrobeniusNilTest.augmentation_pow_eq_bot
#print axioms VasiuFrobeniusNilTest.augmentation_pow_eq_bot
#check @VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot
#print axioms VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot
#check @VasiuFrobeniusNilTest.augmentation_nilpotent
#print axioms VasiuFrobeniusNilTest.augmentation_nilpotent
#check @VasiuFrobeniusNilTest.nilObject
#print axioms VasiuFrobeniusNilTest.nilObject
