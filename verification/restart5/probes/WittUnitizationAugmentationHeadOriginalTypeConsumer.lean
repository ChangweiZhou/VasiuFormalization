import RequestProject.Reuse.WittUnitizationAugmentationHead
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uR uA uN
variable (p : ℕ) [Fact p.Prime] (R : Type uR) [CommRing R]
  (A : Type uA) [CommRing A]
  (N : Type uN) [NonUnitalCommRing N] [Module A N]
  [IsScalarTower A N N] [SMulCommClass A N N]
  (s : R →+* WittVector p A)

def consume_wittUnitizationAugmentationHead :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A N) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N))) (RingHom.comp (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A N)) s);
  letI := Module.compHom N (RingHom.comp (WittVector.constantCoeff : WittVector p A →+* A) s);
  (wittRestrictedIdeal p (Unitization A N) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N))) →ₗ[R] N :=
  wittUnitizationAugmentationHead p R A N s

theorem consume_wittUnitizationAugmentationHead_apply (z : (wittRestrictedIdeal p (Unitization A N) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N)))) :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A N) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N))) (RingHom.comp (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A N)) s);
  letI := Module.compHom N (RingHom.comp (WittVector.constantCoeff : WittVector p A →+* A) s);
  wittUnitizationAugmentationHead p R A N s z = ((z : WittVector p (Unitization A N)).coeff 0).snd :=
  wittUnitizationAugmentationHead_apply p R A N s z

theorem consume_wittUnitizationAugmentationHead_surjective :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A N) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N))) (RingHom.comp (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A N)) s);
  letI := Module.compHom N (RingHom.comp (WittVector.constantCoeff : WittVector p A →+* A) s);
  Function.Surjective (wittUnitizationAugmentationHead p R A N s) :=
  wittUnitizationAugmentationHead_surjective p R A N s

theorem consume_wittUnitizationAugmentationHead_eq_zero_iff (z : (wittRestrictedIdeal p (Unitization A N) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N)))) :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A N) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N))) (RingHom.comp (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A N)) s);
  letI := Module.compHom N (RingHom.comp (WittVector.constantCoeff : WittVector p A →+* A) s);
  wittUnitizationAugmentationHead p R A N s z = 0 ↔ (z : WittVector p (Unitization A N)).coeff 0 = 0 :=
  wittUnitizationAugmentationHead_eq_zero_iff p R A N s z
end VasiuICM
