import RequestProject.Reuse.FrobeniusNilTestMaps
import RequestProject.Reuse.WittCharPFrobeniusNilThetaLinearEquiv
noncomputable section
namespace VasiuICM
universe uA uK uX uY
def wittUnitizationRestrictedCoefficientMap (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A]
    (X : Type uX) [NonUnitalCommRing X] [Module A X]
    [IsScalarTower A X X] [SMulCommClass A X X]
    (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
    [IsScalarTower A Y Y] [SMulCommClass A Y Y] (φ : X →ₙₐ[A] Y) :
    (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) →ₛₗ[WittVector.map (p := p) (VasiuNilpotentSplitTest.map A X Y φ)] (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) := by
  exact wittRestrictedCoefficientIdealMap p (Unitization A X) (Unitization A Y) (VasiuNilpotentSplitTest.map A X Y φ) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y)) (by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    change VasiuNilpotentSplitTest.augmentation A Y (VasiuNilpotentSplitTest.map A X Y φ z) = 0
    exact (RingHom.congr_fun (VasiuNilpotentSplitTest.augmentation_map A X Y φ) z).trans hz)

theorem wittUnitizationRestrictedCoefficientMap_coe (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A]
    (X : Type uX) [NonUnitalCommRing X] [Module A X]
    [IsScalarTower A X X] [SMulCommClass A X X]
    (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
    [IsScalarTower A Y Y] [SMulCommClass A Y Y] (φ : X →ₙₐ[A] Y) (z : (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)))) :
    (wittUnitizationRestrictedCoefficientMap p A X Y φ z : WittVector p (Unitization A Y)) = WittVector.map (VasiuNilpotentSplitTest.map A X Y φ) (z : WittVector p (Unitization A X)) := rfl
end VasiuICM
noncomputable section
namespace VasiuICM
universe uA uK uX uY
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]

variable (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
variable (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
  [IsScalarTower A Y Y] [SMulCommClass A Y Y]
  (e : ℕ) (he : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))^e = ⊥)
  (φ : X →ₙₐ[A] Y)

theorem wittCharPFrobeniusNilThetaLinearEquiv_natural :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p Y)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p Y)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p Y))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A Y)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ z : (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))), (wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn Y e he) (wittUnitizationRestrictedCoefficientMap p A (VasiuFrobeniusNilTest.Carrier A p X) (VasiuFrobeniusNilTest.Carrier A p Y) (VasiuFrobeniusNilTest.twistHom A p X Y φ) z) = wittUnitizationRestrictedCoefficientMap p A X Y φ ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd) z) := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p Y)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p Y)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p Y))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A Y)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
  intro z
  apply Subtype.ext
  apply WittVector.ext
  intro i
  change VasiuFrobeniusNilTest.theta A p Y ((VasiuNilpotentSplitTest.map A (VasiuFrobeniusNilTest.Carrier A p X) (VasiuFrobeniusNilTest.Carrier A p Y) (VasiuFrobeniusNilTest.twistHom A p X Y φ)) ((z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))).coeff i)) = (VasiuNilpotentSplitTest.map A X Y φ) (VasiuFrobeniusNilTest.theta A p X ((z : WittVector p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X))).coeff i))
  exact RingHom.congr_fun (VasiuFrobeniusNilTest.theta_natural A p X Y φ) _

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittUnitizationRestrictedCoefficientMap
#print axioms VasiuICM.wittUnitizationRestrictedCoefficientMap
#check @VasiuICM.wittUnitizationRestrictedCoefficientMap_coe
#print axioms VasiuICM.wittUnitizationRestrictedCoefficientMap_coe
#check @VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_natural
#print axioms VasiuICM.wittCharPFrobeniusNilThetaLinearEquiv_natural
