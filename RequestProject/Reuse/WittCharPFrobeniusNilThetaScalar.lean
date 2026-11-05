import RequestProject.Reuse.FrobeniusNilTestNilpotence
import RequestProject.Reuse.WittCharPRestrictedOperators
import RequestProject.Reuse.WittRestrictedCoefficientIdealLinear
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

theorem wittCharPFrobeniusNilTheta_scalar_square :
    (WittVector.map (p := p) (VasiuFrobeniusNilTest.theta A p X)).comp ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype) = (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn)) := by
  apply RingHom.ext
  intro c
  change WittVector.map (VasiuFrobeniusNilTest.theta A p X) (WittVector.map (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X)) (c : WittVector p A)) =
    WittVector.map (VasiuNilpotentSplitTest.sectionMap A X) ((wittCharPRestrictedFrobenius p A k ρ hρ n hn) c : WittVector p A)
  rw [wittCharPRestrictedFrobenius_coe, WittVector.frobenius_eq_map_frobenius]
  apply WittVector.ext
  intro i
  exact RingHom.congr_fun (VasiuFrobeniusNilTest.theta_section A p X) ((c : WittVector p A).coeff i)

theorem wittCharPFrobeniusNilTheta_scalar_apply (c : (wittCharPRestrictedSubring p A k ρ hρ n hn)) :
    WittVector.map (VasiuFrobeniusNilTest.theta A p X) (WittVector.map (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X)) (c : WittVector p A)) =
      WittVector.map (VasiuNilpotentSplitTest.sectionMap A X) ((wittCharPRestrictedFrobenius p A k ρ hρ n hn) c : WittVector p A) := by
  exact RingHom.congr_fun (wittCharPFrobeniusNilTheta_scalar_square p A k ρ hρ n hn X) c

def wittCharPFrobeniusNilThetaLinearMap :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
  exact wittRestrictedCoefficientIdealLinearMap p (wittCharPRestrictedSubring p A k ρ hρ n hn) (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (Unitization A X) (VasiuFrobeniusNilTest.theta A p X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X))) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) (VasiuFrobeniusNilTest.theta_augmentation_map_le A p X) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn)) (wittCharPFrobeniusNilTheta_scalar_square p A k ρ hρ n hn X)

theorem wittCharPFrobeniusNilThetaLinearMap_coe (z : (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X))))) :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    (wittCharPFrobeniusNilThetaLinearMap p A k ρ hρ n hn X z : WittVector p (Unitization A X)) = WittVector.map (VasiuFrobeniusNilTest.theta A p X) z := by
  rfl

end VasiuICM
