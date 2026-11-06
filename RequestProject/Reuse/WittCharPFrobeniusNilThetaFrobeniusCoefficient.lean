import RequestProject.Reuse.WittCharPFrobeniusNilThetaCoefficientNaturality
import RequestProject.Reuse.WittRestrictedIdealCharPOperators
noncomputable section
namespace VasiuICM
universe uA uK uX
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]

variable (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)

local instance thetaFrobeniusCoefficientOriginalCharP : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
local instance thetaFrobeniusCoefficientTwistedCharP : CharP (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) p := VasiuNilpotentSplitTest.characteristic A (VasiuFrobeniusNilTest.Carrier A p X) p


theorem wittCharPFrobeniusNilThetaLinearEquiv_frobeniusHom :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ z : (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))), (wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd) ((wittUnitizationRestrictedCoefficientMap p A X (VasiuFrobeniusNilTest.Carrier A p X) (VasiuFrobeniusNilTest.frobeniusHom A p X)) z) = wittRestrictedIdealCharPFrobenius p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) z := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
  intro z
  apply Subtype.ext
  change ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd) ((wittUnitizationRestrictedCoefficientMap p A X (VasiuFrobeniusNilTest.Carrier A p X) (VasiuFrobeniusNilTest.frobeniusHom A p X)) z) : WittVector p (Unitization A X)) = WittVector.frobenius (z : WittVector p (Unitization A X))
  rw [WittVector.frobenius_eq_map_frobenius]
  apply WittVector.ext
  intro i
  change VasiuFrobeniusNilTest.theta A p X (VasiuFrobeniusNilTest.phi A p X ((z : WittVector p (Unitization A X)).coeff i)) = frobenius (Unitization A X) p ((z : WittVector p (Unitization A X)).coeff i)
  exact RingHom.congr_fun (VasiuFrobeniusNilTest.theta_phi A p X) _

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_frobeniusHom
#print axioms VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_frobeniusHom
