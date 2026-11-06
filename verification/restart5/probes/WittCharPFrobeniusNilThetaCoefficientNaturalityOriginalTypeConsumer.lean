import RequestProject.Reuse.WittCharPFrobeniusNilThetaCoefficientNaturality
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uA uK uX uY
def consume_wittUnitizationRestrictedCoefficientMap (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A]
    (X : Type uX) [NonUnitalCommRing X] [Module A X]
    [IsScalarTower A X X] [SMulCommClass A X X]
    (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
    [IsScalarTower A Y Y] [SMulCommClass A Y Y] (φ : X →ₙₐ[A] Y) :
    (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) →ₛₗ[WittVector.map (p := p) (VasiuNilpotentSplitTest.map A X Y φ)] (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) := wittUnitizationRestrictedCoefficientMap p A X Y φ
theorem consume_wittUnitizationRestrictedCoefficientMap_coe (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A]
    (X : Type uX) [NonUnitalCommRing X] [Module A X]
    [IsScalarTower A X X] [SMulCommClass A X X]
    (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
    [IsScalarTower A Y Y] [SMulCommClass A Y Y] (φ : X →ₙₐ[A] Y) (z : (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)))) :
    (wittUnitizationRestrictedCoefficientMap p A X Y φ z : WittVector p (Unitization A Y)) = WittVector.map (VasiuNilpotentSplitTest.map A X Y φ) (z : WittVector p (Unitization A X)) := wittUnitizationRestrictedCoefficientMap_coe p A X Y φ z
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

def consume_wittCharPFrobeniusNilThetaLinearEquiv_natural :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p Y)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p Y)))) ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p Y))).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A Y)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn))
    ∀ z : (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))), (wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn Y e he) (wittUnitizationRestrictedCoefficientMap p A (VasiuFrobeniusNilTest.Carrier A p X) (VasiuFrobeniusNilTest.Carrier A p Y) (VasiuFrobeniusNilTest.twistHom A p X Y φ) z) = wittUnitizationRestrictedCoefficientMap p A X Y φ ((wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd) z) := wittCharPFrobeniusNilThetaLinearEquiv_natural p A k ρ hρ n hn X d hd Y e he φ
end VasiuICM
noncomputable section
namespace VasiuICM
universe uA uK uX uY
def consume_wittUnitizationRestrictedCoefficientMap_reconstruct (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A]
    (X : Type uX) [NonUnitalCommRing X] [Module A X]
    [IsScalarTower A X X] [SMulCommClass A X X]
    (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
    [IsScalarTower A Y Y] [SMulCommClass A Y Y] (φ : X →ₙₐ[A] Y) :
    (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) →ₛₗ[WittVector.map (p := p) (VasiuNilpotentSplitTest.map A X Y φ)] (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) := { toFun := wittUnitizationRestrictedCoefficientMap p A X Y φ, map_add' := (wittUnitizationRestrictedCoefficientMap p A X Y φ).map_add, map_smul' := (wittUnitizationRestrictedCoefficientMap p A X Y φ).map_smulₛₗ }
end VasiuICM
