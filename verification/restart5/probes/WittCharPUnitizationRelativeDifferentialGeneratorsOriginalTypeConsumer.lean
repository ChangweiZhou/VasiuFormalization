import RequestProject.Reuse.WittCharPUnitizationRelativeDifferentialGenerators
noncomputable section
namespace VasiuICM
namespace WittCharPUnitizationRelativeDifferentialGeneratorsConsumer
open TensorProduct
universe uA uK uX uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
variable (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
  (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)
local instance unitizationDeltaGeneratorConsumerCharX : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p

include hact hD in
example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) ((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype.comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  ∀ (z : (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)))) (q : Q) (h : (wittCharPUnitizationRelativeHodge p A k ρ hρ n hn X d hd P Q)), (h : (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] P) = z ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (q:P) →
    (wittCharPRelativeDifferential p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ) A k ρ hρ n hn (VasiuNilpotentSplitTest.augmentation A X) (RingHom.id k) (unitization_augmentation_residue A k X ρ) P Q hIP D F hact hD hproj) h = (wittRestrictedIdealCharPFrobenius p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) z) ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] D q - z ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (q:P) := by
  exact wittCharPUnitizationRelativeDifferential_hodge_tmul p A k ρ hρ n hn X d hd P Q hIP D F hact hD

include hact hD in
example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) ((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype.comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  ∀ (z : (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)))) (h0 : (z : WittVector p (Unitization A X)).coeff 0 = 0) (v : P) (h : (wittCharPUnitizationRelativeHodge p A k ρ hρ n hn X d hd P Q)),
    (h : (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] P) = z ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] v →
    (wittCharPRelativeDifferential p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ) A k ρ hρ n hn (VasiuNilpotentSplitTest.augmentation A X) (RingHom.id k) (unitization_augmentation_residue A k X ρ) P Q hIP D F hact hD hproj) h = (wittRestrictedIdealZeroHeadDivided p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) z h0) ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] F v - z ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] v := by
  exact wittCharPUnitizationRelativeDifferential_zeroHead_tmul p A k ρ hρ n hn X d hd P Q hIP D F hact hD

end WittCharPUnitizationRelativeDifferentialGeneratorsConsumer
end VasiuICM
