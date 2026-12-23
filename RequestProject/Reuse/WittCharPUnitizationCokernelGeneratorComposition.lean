import RequestProject.Reuse.WittCharPUnitizationRelativeTensorCoherence
noncomputable section
open TensorProduct
namespace VasiuICM
universe uA uk uX uY uZ uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
local instance charXGeneratorComposition : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)


variable (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
  [IsScalarTower A Y Y] [SMulCommClass A Y Y]
  (e : ℕ) (he : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))^e = ⊥)
  (φ : X →ₙₐ[A] Y)
local instance charYGeneratorComposition : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p
variable (Z : Type uZ) [NonUnitalCommRing Z] [Module A Z]
  [IsScalarTower A Z Z] [SMulCommClass A Z Z]
  (j : ℕ) (hj : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Z))^j = ⊥)
  (ψ : Y →ₙₐ[A] Z)
local instance charZGeneratorComposition : CharP (Unitization A Z) p := VasiuNilpotentSplitTest.characteristic A Z p

include hact hD in
theorem wittCharPUnitizationRelativeCokernelMap_comp_mk :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (((wittCharPRestrictedSubring p (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ)));
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Z) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Z))) (((wittCharPRestrictedSubring p (Unitization A Z) k (VasiuNilpotentSplitTest.residue A Z ρ) (VasiuNilpotentSplitTest.residue_surjective A Z ρ hρ) (n*j) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Z ρ n j hn hj)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Z) k ρ hρ (VasiuNilpotentSplitTest.residue A Z ρ) (VasiuNilpotentSplitTest.residue_surjective A Z ρ hρ) n (n*j) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Z ρ n j hn hj) (VasiuNilpotentSplitTest.sectionMap A Z) (RingHom.id k) (unitization_section_residue A k Z ρ)));
  let CX := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj);
  let CY := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn Y e he P Q hIP D F hact hD hproj);
  let CZ := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn Z j hj P Q hIP D F hact hD hproj);
  let f1 : CX → CY := (wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD Y e he φ hproj);
  let f2 : CY → CZ := (wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn Y e he P Q hIP D F hact hD Z j hj ψ hproj);
  let f3 : CX → CZ := (wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD Z j hj (ψ.comp φ) hproj);
  let mk : ((wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] P) → CX := (wittCharPUnitizationRelativeCokernelMk p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj);
  ∀ x, f2 (f1 (mk x)) = f3 (mk x) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (((wittCharPRestrictedSubring p (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ)))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Z) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Z))) (((wittCharPRestrictedSubring p (Unitization A Z) k (VasiuNilpotentSplitTest.residue A Z ρ) (VasiuNilpotentSplitTest.residue_surjective A Z ρ hρ) (n*j) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Z ρ n j hn hj)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Z) k ρ hρ (VasiuNilpotentSplitTest.residue A Z ρ) (VasiuNilpotentSplitTest.residue_surjective A Z ρ hρ) n (n*j) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Z ρ n j hn hj) (VasiuNilpotentSplitTest.sectionMap A Z) (RingHom.id k) (unitization_section_residue A k Z ρ)))
  intro CX CY CZ f1 f2 f3 mk x
  exact (congrArg f2 (wittCharPUnitizationRelativeCokernelMap_mk p A k ρ hρ n hn X d hd P Q hIP D F hact hD Y e he φ hproj x)).trans
    ((wittCharPUnitizationRelativeCokernelMap_mk p A k ρ hρ n hn Y e he P Q hIP D F hact hD Z j hj ψ hproj ((wittCharPUnitizationRelativeTensorMap p A k ρ hρ n hn X d hd P Y e he φ) x)).trans
      ((congrArg (wittCharPUnitizationRelativeCokernelMk p A k ρ hρ n hn Z j hj P Q hIP D F hact hD hproj) (congrArg (fun f => f x) (wittCharPUnitizationRelativeTensorMap_comp p A k ρ hρ n hn X d hd P Y e he φ Z j hj ψ))).trans
        (wittCharPUnitizationRelativeCokernelMap_mk p A k ρ hρ n hn X d hd P Q hIP D F hact hD Z j hj (ψ.comp φ) hproj x).symm))

include hact hD in
theorem wittCharPUnitizationRelativeCokernelMap_comp :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (((wittCharPRestrictedSubring p (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ)));
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Z) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Z))) (((wittCharPRestrictedSubring p (Unitization A Z) k (VasiuNilpotentSplitTest.residue A Z ρ) (VasiuNilpotentSplitTest.residue_surjective A Z ρ hρ) (n*j) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Z ρ n j hn hj)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Z) k ρ hρ (VasiuNilpotentSplitTest.residue A Z ρ) (VasiuNilpotentSplitTest.residue_surjective A Z ρ hρ) n (n*j) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Z ρ n j hn hj) (VasiuNilpotentSplitTest.sectionMap A Z) (RingHom.id k) (unitization_section_residue A k Z ρ)));
  let CX := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj);
  let CY := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn Y e he P Q hIP D F hact hD hproj);
  let CZ := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn Z j hj P Q hIP D F hact hD hproj);
  let f1 : CX → CY := (wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD Y e he φ hproj);
  let f2 : CY → CZ := (wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn Y e he P Q hIP D F hact hD Z j hj ψ hproj);
  let f3 : CX → CZ := (wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD Z j hj (ψ.comp φ) hproj);
  ∀ x, f2 (f1 x) = f3 x := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (((wittCharPRestrictedSubring p (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ)))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Z) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Z))) (((wittCharPRestrictedSubring p (Unitization A Z) k (VasiuNilpotentSplitTest.residue A Z ρ) (VasiuNilpotentSplitTest.residue_surjective A Z ρ hρ) (n*j) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Z ρ n j hn hj)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Z) k ρ hρ (VasiuNilpotentSplitTest.residue A Z ρ) (VasiuNilpotentSplitTest.residue_surjective A Z ρ hρ) n (n*j) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Z ρ n j hn hj) (VasiuNilpotentSplitTest.sectionMap A Z) (RingHom.id k) (unitization_section_residue A k Z ρ)))
  intro CX CY CZ f1 f2 f3
  exact (QuotientAddGroup.mk'_surjective (@AddMonoidHom.range (wittCharPRelativeDifferentialDomain p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ) A k ρ hρ n hn (VasiuNilpotentSplitTest.augmentation A X) (RingHom.id k) (unitization_augmentation_residue A k X ρ) P Q hIP D F hact hD hproj) (wittCharPRelativeDifferentialDomainAddCommGroup p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ) A k ρ hρ n hn (VasiuNilpotentSplitTest.augmentation A X) (RingHom.id k) (unitization_augmentation_residue A k X ρ) P Q hIP D F hact hD hproj).toAddGroup _ _ (wittCharPRelativeDifferential p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ) A k ρ hρ n hn (VasiuNilpotentSplitTest.augmentation A X) (RingHom.id k) (unitization_augmentation_residue A k X ρ) P Q hIP D F hact hD hproj))).forall.mpr
    (wittCharPUnitizationRelativeCokernelMap_comp_mk p A k ρ hρ n hn X d hd P Q hIP D F hact hD Y e he φ Z j hj ψ hproj)

end VasiuICM
