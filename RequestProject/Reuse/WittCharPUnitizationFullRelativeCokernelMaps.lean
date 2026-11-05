import RequestProject.Reuse.WittCharPUnitizationTest
import RequestProject.Reuse.NilpotentSplitTestMap
import RequestProject.Reuse.WittCharPFullCompatibleRelativeNormalized
import RequestProject.Reuse.WittCharPUnitizationFullRelativeCokernel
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
local instance WittCharPUnitizationFullRelativeCokernelMapsCharX : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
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
local instance WittCharPUnitizationFullRelativeCokernelMapsCharY : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p
include hact hD in
def wittCharPUnitizationFullRelativeTensorMap :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPFullCoefficientInclusion p A k ρ hρ n hn).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X));
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A Y));
  ((wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) ⊗[(WittVector p A)] (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)) →ₗ[(WittVector p A)] ((wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) ⊗[(WittVector p A)] (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPFullCoefficientInclusion p A k ρ hρ n hn).toAlgebra
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X))
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A Y))
  exact wittCharPFullCompatibleRelativeTensorMapNormalized p A k (Unitization A X) k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) n hn (VasiuNilpotentSplitTest.map A X Y φ) (RingHom.id k) (VasiuNilpotentSplitTest.augmentation A X) (VasiuNilpotentSplitTest.augmentation A Y) (VasiuNilpotentSplitTest.augmentation_map A X Y φ) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) P Q hIP (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ) (VasiuNilpotentSplitTest.map_section A X Y φ) (RingHom.id_comp (RingHom.id k)) hproj

include hact hD in
def wittCharPUnitizationFullRelativeCokernelMap :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPFullCoefficientInclusion p A k ρ hρ n hn).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X));
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A Y));
  (wittCharPFullRelativeCokernel p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ) A k ρ hρ n hn (VasiuNilpotentSplitTest.augmentation A X) (RingHom.id k) (unitization_augmentation_residue A k X ρ) P Q hIP D F hact hD hproj) →+ (wittCharPFullRelativeCokernel p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ) A k ρ hρ n hn (VasiuNilpotentSplitTest.augmentation A Y) (RingHom.id k) (unitization_augmentation_residue A k Y ρ) P Q hIP D F hact hD hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPFullCoefficientInclusion p A k ρ hρ n hn).toAlgebra
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X))
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A Y))
  exact wittCharPFullCompatibleRelativeCokernelMapNormalized p A k (Unitization A X) k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*d) (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.map A X Y φ) (RingHom.id k) (VasiuNilpotentSplitTest.map_residue A X Y φ k ρ) (VasiuNilpotentSplitTest.augmentation A X) (RingHom.id k) (unitization_augmentation_residue A k X ρ) (VasiuNilpotentSplitTest.augmentation A Y) (RingHom.id k) (unitization_augmentation_residue A k Y ρ) (VasiuNilpotentSplitTest.augmentation_map A X Y φ) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ) P Q hIP D F hact hD (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ) (VasiuNilpotentSplitTest.map_section A X Y φ) (RingHom.id_comp (RingHom.id k)) hproj

include hact hD in
theorem wittCharPUnitizationFullRelativeCokernelMap_mk :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPFullCoefficientInclusion p A k ρ hρ n hn).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X));
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A Y));
  ∀ z : ((wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) ⊗[(WittVector p A)] (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)), wittCharPUnitizationFullRelativeCokernelMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD Y e he φ hproj ((wittCharPFullRelativeCokernelMk p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ) A k ρ hρ n hn (VasiuNilpotentSplitTest.augmentation A X) (RingHom.id k) (unitization_augmentation_residue A k X ρ) P Q hIP D F hact hD hproj) z) = (wittCharPFullRelativeCokernelMk p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ) A k ρ hρ n hn (VasiuNilpotentSplitTest.augmentation A Y) (RingHom.id k) (unitization_augmentation_residue A k Y ρ) P Q hIP D F hact hD hproj) (wittCharPUnitizationFullRelativeTensorMap p A k ρ hρ n hn X P Q hIP Y φ hproj z) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPFullCoefficientInclusion p A k ρ hρ n hn).toAlgebra
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X))
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A Y))
  intro z
  exact wittCharPFullCompatibleRelativeCokernelMapNormalized_mk p A k (Unitization A X) k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*d) (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.map A X Y φ) (RingHom.id k) (VasiuNilpotentSplitTest.map_residue A X Y φ k ρ) (VasiuNilpotentSplitTest.augmentation A X) (RingHom.id k) (unitization_augmentation_residue A k X ρ) (VasiuNilpotentSplitTest.augmentation A Y) (RingHom.id k) (unitization_augmentation_residue A k Y ρ) (VasiuNilpotentSplitTest.augmentation_map A X Y φ) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ) P Q hIP D F hact hD (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ) (VasiuNilpotentSplitTest.map_section A X Y φ) (RingHom.id_comp (RingHom.id k)) hproj z
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPUnitizationFullRelativeTensorMap
#print axioms VasiuICM.wittCharPUnitizationFullRelativeTensorMap
#check @VasiuICM.wittCharPUnitizationFullRelativeCokernelMap
#print axioms VasiuICM.wittCharPUnitizationFullRelativeCokernelMap
#check @VasiuICM.wittCharPUnitizationFullRelativeCokernelMap_mk
#print axioms VasiuICM.wittCharPUnitizationFullRelativeCokernelMap_mk
