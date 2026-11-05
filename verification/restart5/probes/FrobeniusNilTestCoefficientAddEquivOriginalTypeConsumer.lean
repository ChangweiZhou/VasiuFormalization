import RequestProject.Reuse.FrobeniusNilTestCoefficientAddEquiv
set_option pp.universes true
noncomputable section
namespace VasiuFrobeniusNilTest
universe uA uX
variable (A : Type uA) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [ht : IsScalarTower A X X] [hc : SMulCommClass A X X]
namespace OriginalConsumer
def consume_coefficientAddEquiv (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥) : (VasiuICM.wittRestrictedIdeal p (Unitization A (Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X)))) ≃+ (VasiuICM.wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) := VasiuFrobeniusNilTest.coefficientAddEquiv A p X d hd

def consume_coefficientAddEquiv_coe (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥) (z : (VasiuICM.wittRestrictedIdeal p (Unitization A (Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X))))) : ((coefficientAddEquiv A p X d hd) z : (WittVector p (Unitization A X))) = WittVector.map (theta A p X) z := VasiuFrobeniusNilTest.coefficientAddEquiv_coe A p X d hd z

def consume_coefficientAddEquiv_coeff (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥) (z : (VasiuICM.wittRestrictedIdeal p (Unitization A (Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X))))) (i : ℕ) : ((coefficientAddEquiv A p X d hd) z : (WittVector p (Unitization A X))).coeff i = theta A p X ((z : (WittVector p (Unitization A (Carrier A p X)))).coeff i) := VasiuFrobeniusNilTest.coefficientAddEquiv_coeff A p X d hd z i

def consume_coefficientAddEquiv_coeff_snd (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥) (z : (VasiuICM.wittRestrictedIdeal p (Unitization A (Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier A p X))))) (i : ℕ) : (((coefficientAddEquiv A p X d hd) z : (WittVector p (Unitization A X))).coeff i).snd = (of A p X).symm (((z : (WittVector p (Unitization A (Carrier A p X)))).coeff i).snd) := VasiuFrobeniusNilTest.coefficientAddEquiv_coeff_snd A p X d hd z i

def consume_coefficientAddEquiv_symm_coe (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥) (z : (VasiuICM.wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)))) : WittVector.map (theta A p X) ((coefficientAddEquiv A p X d hd).symm z : (WittVector p (Unitization A (Carrier A p X)))) = (z : (WittVector p (Unitization A X))) := VasiuFrobeniusNilTest.coefficientAddEquiv_symm_coe A p X d hd z

end OriginalConsumer
end VasiuFrobeniusNilTest
