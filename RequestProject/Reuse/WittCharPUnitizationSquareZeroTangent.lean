import RequestProject.Reuse.WittCharPUnitizationCorrectionCokernel
import RequestProject.Reuse.WittCharPUnitizationHodgeHeadQuotient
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
local instance charXSquareZeroTangent : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
variable (h2 : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^2 = ⊥)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)



def wittCharPUnitizationPureHead (a : X) : (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) := by
  exact ⟨WittVector.teichmuller p (a : (Unitization A X)),
    wittIdealRestricted_teichmuller p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) (a : (Unitization A X)) (by rfl)⟩

omit [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P] in
theorem wittCharPUnitizationRelativeTensorShift_pureHead :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  ∀ (a : X) (u : P), (wittCharPArbitraryRelativeTensorShift p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ) A (VasiuNilpotentSplitTest.augmentation A X) h2 P F) ((wittCharPUnitizationPureHead p A X a) ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] u) = 0 := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)
  intro a u
  rw [wittCharPArbitraryRelativeTensorShift_tmul]
  have ht : (wittCharPArbitraryRelativeTail p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ) A (VasiuNilpotentSplitTest.augmentation A X) h2) (wittCharPUnitizationPureHead p A X a) = 0 := by
    apply Subtype.ext
    apply WittVector.ext
    intro r
    rw [wittCharPArbitraryRelativeTail_coeff]
    change (WittVector.teichmuller p (a : (Unitization A X))).coeff (r+1) = (0 : WittVector p (Unitization A X)).coeff r
    rw [WittVector.teichmuller_coeff_pos p _ _ (Nat.succ_pos r), WittVector.zero_coeff]
  rw [ht, TensorProduct.zero_tmul]

include hact hD in
def wittCharPUnitizationSquareZeroTangentEquiv :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj) ≃+ X ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)
  exact (wittCharPUnitizationCorrectionCokernelEquiv p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD hproj).symm.trans (wittCharPUnitizationHodgeHeadQuotientEquiv p A k ρ hρ n hn X d hd P Q hIP hproj).toAddEquiv

include hact hD in
theorem wittCharPUnitizationSquareZeroTangentEquiv_pureHead :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  ∀ (a : X) (u : P), wittCharPUnitizationSquareZeroTangentEquiv p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD hproj ((wittCharPUnitizationRelativeCokernelMk p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj) ((wittCharPUnitizationPureHead p A X a) ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] u)) = a ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (Submodule.Quotient.mk u : P ⧸ Q) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)
  intro a u
  have hu := wittCharPUnitizationRelativeTensorShift_pureHead p A k ρ hρ n hn X d hd h2 P F a u
  have hc := wittCharPUnitizationCorrectionCokernelEquiv_mk p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD hproj ((wittCharPUnitizationPureHead p A X a) ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] u)
  rw [hu, sub_zero] at hc
  have hi := congrArg (wittCharPUnitizationCorrectionCokernelEquiv p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD hproj).symm hc
  rw [AddEquiv.symm_apply_apply] at hi
  change (wittCharPUnitizationHodgeHeadQuotientEquiv p A k ρ hρ n hn X d hd P Q hIP hproj) ((wittCharPUnitizationCorrectionCokernelEquiv p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD hproj).symm ((wittCharPUnitizationRelativeCokernelMk p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj) ((wittCharPUnitizationPureHead p A X a) ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] u))) = _
  rw [← hi]
  change (wittCharPUnitizationHodgeHeadQuotientEquiv p A k ρ hρ n hn X d hd P Q hIP hproj) (Submodule.Quotient.mk ((wittCharPUnitizationPureHead p A X a) ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] u)) = _
  rw [wittCharPUnitizationHodgeHeadQuotientEquiv_tmul]
  have hh : (wittCharPUnitizationAugmentationHead p A k ρ hρ n hn X d hd) (wittCharPUnitizationPureHead p A X a) = a := by
    change ((WittVector.teichmuller p (a : (Unitization A X))).coeff 0).snd = a
    rw [WittVector.teichmuller_coeff_zero]
    rfl
  rw [hh]

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPUnitizationPureHead
#print axioms VasiuICM.wittCharPUnitizationPureHead
#check @VasiuICM.wittCharPUnitizationRelativeTensorShift_pureHead
#print axioms VasiuICM.wittCharPUnitizationRelativeTensorShift_pureHead
#check @VasiuICM.wittCharPUnitizationSquareZeroTangentEquiv
#print axioms VasiuICM.wittCharPUnitizationSquareZeroTangentEquiv
#check @VasiuICM.wittCharPUnitizationSquareZeroTangentEquiv_pureHead
#print axioms VasiuICM.wittCharPUnitizationSquareZeroTangentEquiv_pureHead
