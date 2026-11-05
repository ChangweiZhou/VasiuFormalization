import RequestProject.Reuse.WittCharPUnitizationKernelCokernelEquiv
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
local instance charXKernelCokerFactorization : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
variable (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
  [IsScalarTower A Y Y] [SMulCommClass A Y Y]
  (e : ℕ) (he : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))^e = ⊥)
  (φ : X →ₙₐ[A] Y)
local instance charYKernelCokerFactorization : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p
local instance charKKernelCokerFactorization : CharP (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) p := VasiuNilpotentSplitTest.characteristic A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) p

variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P)

variable
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)



include hact hD in
theorem wittCharPUnitizationKernelCokernelEquiv_factorization_mk :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)))) (((wittCharPRestrictedSubring p (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) k (VasiuNilpotentSplitTest.residue A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ n d hn (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ d hd))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ n d hn (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ d hd)) (VasiuNilpotentSplitTest.sectionMap A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) (RingHom.id k) (unitization_section_residue A k (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ)));
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.map A X Y φ))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  let CK := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) d (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ d hd) P Q hIP D F hact hD hproj);
  let CX := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj);
  let CQ := ((wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.map A X Y φ))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] P ⧸ (wittCharPRelativeDifferential p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ) (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.map A X Y φ) (RingHom.id k) (VasiuNilpotentSplitTest.map_residue A X Y φ k ρ) P Q hIP D F hact hD hproj).range);
  let equiv : CK → CQ := (wittCharPUnitizationKernelCokernelEquiv p A k ρ hρ n hn X d hd Y e he φ P Q hIP D F hact hD hproj);
  let nested : CQ → CX := (wittCharPUnitizationNestedCokernelMap p A k ρ hρ n hn X d hd Y e he φ P Q hIP D F hact hD hproj);
  let actual : CK → CX := (wittCharPUnitizationKernelCokernelMap p A k ρ hρ n hn X d hd Y φ P Q hIP D F hact hD hproj);
  let mk : ((wittRestrictedIdeal p (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] P) → CK := (wittCharPUnitizationRelativeCokernelMk p A k ρ hρ n hn (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) d (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ d hd) P Q hIP D F hact hD hproj);
  ∀ z, nested (equiv (mk z)) = actual (mk z) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)))) (((wittCharPRestrictedSubring p (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) k (VasiuNilpotentSplitTest.residue A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ n d hn (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ d hd))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ n d hn (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ d hd)) (VasiuNilpotentSplitTest.sectionMap A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) (RingHom.id k) (unitization_section_residue A k (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ)))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.map A X Y φ))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  intro CK CX CQ equiv nested actual mk z
  exact (congrArg (wittCharPUnitizationRelativeCokernelMk p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj) (congrArg (fun f => f z) (wittCharPUnitizationKernelTensorEquiv_factorization p A k ρ hρ n hn X d hd Y φ P))).trans
    (wittCharPUnitizationRelativeCokernelMap_mk p A k ρ hρ n hn (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) d (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ d hd) P Q hIP D F hact hD X d hd (NonUnitalSubalgebraClass.subtype (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) hproj z).symm

end VasiuICM
