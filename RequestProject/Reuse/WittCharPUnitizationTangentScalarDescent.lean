import RequestProject.Reuse.RingHomTensorScalarDescent
import RequestProject.Reuse.WittCharPUnitizationTangentNaturality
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
local instance charXTangentScalarDescent : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
variable (h2 : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^2 = ⊥)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)


variable (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
  [IsScalarTower A Y Y] [SMulCommClass A Y Y]
  (e : ℕ) (he : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))^e = ⊥)
  (h2Y : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))^2 = ⊥)
  (φ : X →ₙₐ[A] Y)
local instance charYTangentScalarDescent : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p

include hact hD in
def wittCharPUnitizationSquareZeroATangentEquiv :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  letI := ringHomCompModuleTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) X;
  (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj) ≃+ X ⊗[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)
  letI := ringHomCompModuleTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) X
  exact (wittCharPUnitizationSquareZeroTangentEquiv p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD hproj).trans (ringHomTensorScalarDescent (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) X (P ⧸ Q)).toAddEquiv

include hact hD in
theorem wittCharPUnitizationSquareZeroATangentEquiv_pureHead :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  letI := ringHomCompModuleTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) X;
  ∀ (a : X) (u : P), wittCharPUnitizationSquareZeroATangentEquiv p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD hproj ((wittCharPUnitizationRelativeCokernelMk p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj) ((wittCharPUnitizationPureHead p A X a) ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] u)) = a ⊗ₜ[A] ((1 : A) ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (Submodule.Quotient.mk u : P ⧸ Q)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)
  letI := ringHomCompModuleTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) X
  intro a u
  exact congrArg (ringHomTensorScalarDescent (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) X (P ⧸ Q)) (wittCharPUnitizationSquareZeroTangentEquiv_pureHead p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD hproj a u)

include hact hD in
theorem wittCharPUnitizationSquareZeroATangentEquiv_natural :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  letI := ringHomCompModuleTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) X;
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (((wittCharPRestrictedSubring p (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ)));
  letI := Module.compHom Y (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  letI := ringHomCompModuleTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) Y;
  ∀ z : (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj), (wittCharPUnitizationSquareZeroATangentEquiv p A k ρ hρ n hn Y e he h2Y P Q hIP D F hact hD hproj) ((wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD Y e he φ hproj) z) = (TensorProduct.map ({ toFun := φ, map_add' := φ.map_add, map_smul' := φ.map_smul } : X →ₗ[A] Y) (LinearMap.id : (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) →ₗ[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)))) ((wittCharPUnitizationSquareZeroATangentEquiv p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD hproj) z) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)
  letI := ringHomCompModuleTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) X
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (((wittCharPRestrictedSubring p (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ)))
  letI := Module.compHom Y (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)
  letI := ringHomCompModuleTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) Y
  intro z
  have hnat := wittCharPUnitizationSquareZeroTangentEquiv_natural p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD Y e he h2Y φ hproj z
  have hdescent := ringHomTensorScalarDescent_natural (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) X (P ⧸ Q) Y ({ toFun := φ, map_add' := φ.map_add, map_smul' := φ.map_smul } : X →ₗ[A] Y) ((wittCharPUnitizationSquareZeroTangentEquiv p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD hproj) z)
  exact (congrArg (ringHomTensorScalarDescent (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) Y (P ⧸ Q)) hnat).trans hdescent

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPUnitizationSquareZeroATangentEquiv
#print axioms VasiuICM.wittCharPUnitizationSquareZeroATangentEquiv
#check @VasiuICM.wittCharPUnitizationSquareZeroATangentEquiv_pureHead
#print axioms VasiuICM.wittCharPUnitizationSquareZeroATangentEquiv_pureHead
#check @VasiuICM.wittCharPUnitizationSquareZeroATangentEquiv_natural
#print axioms VasiuICM.wittCharPUnitizationSquareZeroATangentEquiv_natural
