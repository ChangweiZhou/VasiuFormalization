import RequestProject.Reuse.WittCharPModuleTangentMaps
import RequestProject.Reuse.WittCharPUnitizationActualScalarAction
import RequestProject.Reuse.WittCharPOriginalTangentTargetComparisons
noncomputable section
open TensorProduct
namespace VasiuICM
universe uA uk uM uN uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)


variable (M : Type uM) [AddCommGroup M] [Module A M]
local instance charMFixedTangentLinear : CharP (Unitization A (VasiuSquareZeroModule.Carrier M)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier M) p

include hact hD in
def wittCharPModuleTangentModule :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  Module A (wittCharPModuleTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  exact wittCharPUnitizationSquareZeroCokernelModule p A k ρ hρ n hn (VasiuSquareZeroModule.Carrier M) 2 (VasiuSquareZeroModule.augmentation_square_zero A M) (VasiuSquareZeroModule.augmentation_square_zero A M) P Q hIP D F hact hD hproj

include hact hD in
theorem wittCharPModuleTangentModule_smul :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPModuleTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj);
  ∀ (a : A) (z : (wittCharPModuleTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj)), a • z = wittCharPModuleTangentMap p A k ρ hρ n hn P Q hIP D F hact hD M M (a • (LinearMap.id : M →ₗ[A] M)) hproj z := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPModuleTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj)
  intro a z
  have hf : VasiuSquareZeroModule.map A M M (a • (LinearMap.id : M →ₗ[A] M)) = VasiuNilpotentSplitTest.squareZeroScalarMap A (VasiuSquareZeroModule.Carrier M) (VasiuSquareZeroModule.augmentation_square_zero A M) a := by
    ext x
    rfl
  have hs := wittCharPUnitizationSquareZeroCokernelModule_smul p A k ρ hρ n hn (VasiuSquareZeroModule.Carrier M) 2 (VasiuSquareZeroModule.augmentation_square_zero A M) (VasiuSquareZeroModule.augmentation_square_zero A M) P Q hIP D F hact hD hproj a z
  exact hs.trans (congrArg (fun f => wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn (VasiuSquareZeroModule.Carrier M) 2 (VasiuSquareZeroModule.augmentation_square_zero A M) P Q hIP D F hact hD (VasiuSquareZeroModule.Carrier M) 2 (VasiuSquareZeroModule.augmentation_square_zero A M) f hproj z) hf.symm)

include hact hD in
def wittCharPModuleTangentLinearEquiv :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPModuleTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj);
  (wittCharPModuleTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj) ≃ₗ[A] M ⊗[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPModuleTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj)
  refine { (wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj) with map_smul' := ?_ }
  intro a z
  have hh := wittCharPModuleTangentEquiv_natural p A k ρ hρ n hn P Q hIP D F hact hD M M (a • (LinearMap.id : M →ₗ[A] M)) hproj z
  have hs := wittCharPModuleTangentModule_smul p A k ρ hρ n hn P Q hIP D F hact hD M hproj a z
  exact (congrArg (wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj) hs).trans (hh.trans (by
    simp only [TensorProduct.map_smul_left, TensorProduct.map_id, LinearMap.smul_apply, LinearMap.id_apply]
    rfl))

include hact hD in
theorem wittCharPModuleTangentLinearEquiv_apply :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPModuleTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj);
  ∀ z : (wittCharPModuleTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj), wittCharPModuleTangentLinearEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj z = (wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj) z := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPModuleTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj)
  intro z
  rfl

include hact hD in
def wittCharPModuleTangentAtBaseEquiv :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPModuleTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj);
  (wittCharPModuleTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj) ≃ₗ[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPModuleTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj)
  exact (wittCharPModuleTangentLinearEquiv p A k ρ hρ n hn P Q hIP D F hact hD A hproj).trans (tensorTargetUnit A (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)))

include hact hD in
theorem wittCharPModuleTangentAtBase_finite_projective :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPModuleTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj);
  Module.Finite A (wittCharPModuleTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj) ∧ Module.Projective A (wittCharPModuleTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPModuleTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj)
  letI : Module.Finite A (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := wittCharPOriginalTangent_finite p A k ρ hρ n hn P Q hIP
  letI : Module.Projective A (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := wittCharPOriginalTangent_projective p A k ρ hρ n hn P Q hIP hproj
  exact ⟨Module.Finite.equiv (wittCharPModuleTangentAtBaseEquiv p A k ρ hρ n hn P Q hIP D F hact hD hproj).symm,
    Module.Projective.of_equiv (wittCharPModuleTangentAtBaseEquiv p A k ρ hρ n hn P Q hIP D F hact hD hproj).symm⟩

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPModuleTangentModule
#print axioms VasiuICM.wittCharPModuleTangentModule
#check @VasiuICM.wittCharPModuleTangentModule_smul
#print axioms VasiuICM.wittCharPModuleTangentModule_smul
#check @VasiuICM.wittCharPModuleTangentLinearEquiv
#print axioms VasiuICM.wittCharPModuleTangentLinearEquiv
#check @VasiuICM.wittCharPModuleTangentLinearEquiv_apply
#print axioms VasiuICM.wittCharPModuleTangentLinearEquiv_apply
#check @VasiuICM.wittCharPModuleTangentAtBaseEquiv
#print axioms VasiuICM.wittCharPModuleTangentAtBaseEquiv
#check @VasiuICM.wittCharPModuleTangentAtBase_finite_projective
#print axioms VasiuICM.wittCharPModuleTangentAtBase_finite_projective
