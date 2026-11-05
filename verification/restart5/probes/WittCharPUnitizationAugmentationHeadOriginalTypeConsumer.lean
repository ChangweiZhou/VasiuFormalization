import RequestProject.Reuse.WittCharPUnitizationAugmentationHead
set_option pp.universes true
noncomputable section
open TensorProduct
namespace VasiuICM
universe uA uk uX uY uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
local instance charXAugmentationHeadConsumer : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p

def consume_wittCharPUnitizationAugmentationHead :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] X :=
  wittCharPUnitizationAugmentationHead p A k ρ hρ n hn X d hd

theorem consume_wittCharPUnitizationAugmentationHead_apply (z : (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)))) :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  wittCharPUnitizationAugmentationHead p A k ρ hρ n hn X d hd z = ((z : WittVector p (Unitization A X)).coeff 0).snd :=
  wittCharPUnitizationAugmentationHead_apply p A k ρ hρ n hn X d hd z

theorem consume_wittCharPUnitizationAugmentationHead_surjective :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  Function.Surjective (wittCharPUnitizationAugmentationHead p A k ρ hρ n hn X d hd) :=
  wittCharPUnitizationAugmentationHead_surjective p A k ρ hρ n hn X d hd

theorem consume_wittCharPUnitizationAugmentationHead_eq_zero_iff (z : (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)))) :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  wittCharPUnitizationAugmentationHead p A k ρ hρ n hn X d hd z = 0 ↔ (z : WittVector p (Unitization A X)).coeff 0 = 0 :=
  wittCharPUnitizationAugmentationHead_eq_zero_iff p A k ρ hρ n hn X d hd z
end VasiuICM
