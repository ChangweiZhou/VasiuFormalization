import RequestProject.Reuse.NilpotentSplitTestAlgebra
import RequestProject.Reuse.WittRestrictedShiftFrobenius
noncomputable section
namespace VasiuICM
universe uR uA uN
variable (p : ℕ) [Fact p.Prime] (R : Type uR) [CommRing R]
  (A : Type uA) [CommRing A]
  (N : Type uN) [NonUnitalCommRing N] [Module A N]
  [IsScalarTower A N N] [SMulCommClass A N N]
  (s : R →+* WittVector p A)

def wittUnitizationAugmentationHead :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A N) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N))) (RingHom.comp (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A N)) s);
  letI := Module.compHom N (RingHom.comp (WittVector.constantCoeff : WittVector p A →+* A) s);
  (wittRestrictedIdeal p (Unitization A N) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N))) →ₗ[R] N := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A N) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N))) (RingHom.comp (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A N)) s)
  letI := Module.compHom N (RingHom.comp (WittVector.constantCoeff : WittVector p A →+* A) s)
  refine {
    toFun := fun z => ((z : WittVector p (Unitization A N)).coeff 0).snd
    map_add' := ?_
    map_smul' := ?_ }
  · intro x y
    change (((x : WittVector p (Unitization A N)) + (y : WittVector p (Unitization A N))).coeff 0).snd = _
    rw [WittVector.add_coeff_zero]
    rfl
  · intro r z
    change (((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A N) (s r)) *
      (z : WittVector p (Unitization A N))).coeff 0).snd =
      (s r).coeff 0 • ((z : WittVector p (Unitization A N)).coeff 0).snd
    rw [WittVector.mul_coeff_zero, WittVector.map_coeff]
    change ((Unitization.inl ((s r).coeff 0)) * (z : WittVector p (Unitization A N)).coeff 0).snd = _
    simp only [Unitization.snd_mul, Unitization.fst_inl, Unitization.snd_inl,
      smul_zero, zero_mul, add_zero]

theorem wittUnitizationAugmentationHead_apply (z : (wittRestrictedIdeal p (Unitization A N) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N)))) :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A N) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N))) (RingHom.comp (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A N)) s);
  letI := Module.compHom N (RingHom.comp (WittVector.constantCoeff : WittVector p A →+* A) s);
  wittUnitizationAugmentationHead p R A N s z = ((z : WittVector p (Unitization A N)).coeff 0).snd := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A N) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N))) (RingHom.comp (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A N)) s)
  letI := Module.compHom N (RingHom.comp (WittVector.constantCoeff : WittVector p A →+* A) s)
  rfl

theorem wittUnitizationAugmentationHead_surjective :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A N) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N))) (RingHom.comp (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A N)) s);
  letI := Module.compHom N (RingHom.comp (WittVector.constantCoeff : WittVector p A →+* A) s);
  Function.Surjective (wittUnitizationAugmentationHead p R A N s) := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A N) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N))) (RingHom.comp (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A N)) s)
  letI := Module.compHom N (RingHom.comp (WittVector.constantCoeff : WittVector p A →+* A) s)
  intro a
  let z : (wittRestrictedIdeal p (Unitization A N) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N))) := ⟨WittVector.teichmuller p (a : Unitization A N),
    wittIdealRestricted_teichmuller p (Unitization A N)
      (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N)) (a : Unitization A N) (by rfl)⟩
  refine ⟨z, ?_⟩
  change ((WittVector.teichmuller p (a : Unitization A N)).coeff 0).snd = a
  rw [WittVector.teichmuller_coeff_zero]
  rfl

theorem wittUnitizationAugmentationHead_eq_zero_iff (z : (wittRestrictedIdeal p (Unitization A N) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N)))) :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A N) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N))) (RingHom.comp (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A N)) s);
  letI := Module.compHom N (RingHom.comp (WittVector.constantCoeff : WittVector p A →+* A) s);
  wittUnitizationAugmentationHead p R A N s z = 0 ↔ (z : WittVector p (Unitization A N)).coeff 0 = 0 := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A N) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N))) (RingHom.comp (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A N)) s)
  letI := Module.compHom N (RingHom.comp (WittVector.constantCoeff : WittVector p A →+* A) s)
  constructor
  · intro hz
    apply Unitization.ext
    · exact z.property.1 0
    · exact hz
  · intro hz
    change ((z : WittVector p (Unitization A N)).coeff 0).snd = 0
    rw [hz]
    rfl

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittUnitizationAugmentationHead
#print axioms VasiuICM.wittUnitizationAugmentationHead
#check @VasiuICM.wittUnitizationAugmentationHead_apply
#print axioms VasiuICM.wittUnitizationAugmentationHead_apply
#check @VasiuICM.wittUnitizationAugmentationHead_surjective
#print axioms VasiuICM.wittUnitizationAugmentationHead_surjective
#check @VasiuICM.wittUnitizationAugmentationHead_eq_zero_iff
#print axioms VasiuICM.wittUnitizationAugmentationHead_eq_zero_iff
