import RequestProject.Reuse.FrobeniusNilTestNilpotence
import RequestProject.Reuse.WittRestrictedCoefficientIdealwiseEquiv
noncomputable section
namespace VasiuFrobeniusNilTest
universe uA uX
variable (A : Type uA) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [ht : IsScalarTower A X X] [hc : SMulCommClass A X X]
def coefficientAddEquiv (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥) : (VasiuICM.wittRestrictedIdeal p (Unitization A (Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X)))) ≃+ (VasiuICM.wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) := by
  exact AddEquiv.ofBijective (VasiuICM.wittRestrictedCoefficientIdealMap p (Unitization A (Carrier A p X)) (Unitization A X) (theta A p X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X))) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) (theta_augmentation_map_le A p X)).toAddMonoidHom
    ⟨VasiuICM.wittRestrictedCoefficientIdealMap_injective_of_injOn p (Unitization A (Carrier A p X)) (Unitization A X) (theta A p X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X))) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) (theta_augmentation_map_le A p X) (fun x hx y hy hxy => theta_kernel_injective A p X x y hx hy hxy),
      VasiuICM.wittRestrictedCoefficientIdealMap_surjective p (Unitization A (Carrier A p X)) (Unitization A X) (theta A p X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X))) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) (theta_augmentation_map_le A p X) (theta_kernel_lift A p X) d hd⟩

theorem coefficientAddEquiv_coe (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥) (z : (VasiuICM.wittRestrictedIdeal p (Unitization A (Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X))))) : ((coefficientAddEquiv A p X d hd) z : (WittVector p (Unitization A X))) = WittVector.map (theta A p X) z := by
  rfl

theorem coefficientAddEquiv_coeff (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥) (z : (VasiuICM.wittRestrictedIdeal p (Unitization A (Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X))))) (i : ℕ) : ((coefficientAddEquiv A p X d hd) z : (WittVector p (Unitization A X))).coeff i = theta A p X ((z : (WittVector p (Unitization A (Carrier A p X)))).coeff i) := by
  rfl

theorem coefficientAddEquiv_coeff_snd (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥) (z : (VasiuICM.wittRestrictedIdeal p (Unitization A (Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X))))) (i : ℕ) : (((coefficientAddEquiv A p X d hd) z : (WittVector p (Unitization A X))).coeff i).snd = (of A p X).symm (((z : (WittVector p (Unitization A (Carrier A p X)))).coeff i).snd) := by
  rfl

theorem coefficientAddEquiv_symm_coe (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥) (z : (VasiuICM.wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)))) : WittVector.map (theta A p X) ((coefficientAddEquiv A p X d hd).symm z : (WittVector p (Unitization A (Carrier A p X)))) = (z : (WittVector p (Unitization A X))) := by
  have hh := congrArg (fun w : (VasiuICM.wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) => (w : (WittVector p (Unitization A X)))) ((coefficientAddEquiv A p X d hd).apply_symm_apply z)
  exact hh

end VasiuFrobeniusNilTest
set_option pp.universes true
#check @VasiuFrobeniusNilTest.coefficientAddEquiv
#print axioms VasiuFrobeniusNilTest.coefficientAddEquiv
#check @VasiuFrobeniusNilTest.coefficientAddEquiv_coe
#print axioms VasiuFrobeniusNilTest.coefficientAddEquiv_coe
#check @VasiuFrobeniusNilTest.coefficientAddEquiv_coeff
#print axioms VasiuFrobeniusNilTest.coefficientAddEquiv_coeff
#check @VasiuFrobeniusNilTest.coefficientAddEquiv_coeff_snd
#print axioms VasiuFrobeniusNilTest.coefficientAddEquiv_coeff_snd
#check @VasiuFrobeniusNilTest.coefficientAddEquiv_symm_coe
#print axioms VasiuFrobeniusNilTest.coefficientAddEquiv_symm_coe
