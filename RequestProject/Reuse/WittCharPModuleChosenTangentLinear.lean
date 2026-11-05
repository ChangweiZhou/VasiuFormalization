import RequestProject.Reuse.WittCharPModuleChosenTangent
import RequestProject.Reuse.AddEquivTransportLinear
import RequestProject.Reuse.AddEquivTransportScalar
noncomputable section
open TensorProduct CategoryTheory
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
local instance charMChosenTangentLinear : CharP (Unitization A (VasiuSquareZeroModule.Carrier M)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier M) p

include hact hD in
def wittCharPModuleChosenTangentModule :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  Module A (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  exact ((wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj).trans (wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj)).module A

include hact hD in
theorem wittCharPModuleChosenTangentModule_smul :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj);
  ∀ (a : A) (z : (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj)), a • z = wittCharPModuleChosenTangentMap p A k ρ hρ n hn P Q hIP D F hact hD M M (a • (LinearMap.id : M →ₗ[A] M)) hproj z := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj)
  intro a z
  have hb := wittCharPModuleChosenTangentEquiv_natural p A k ρ hρ n hn P Q hIP D F hact hD M M (a • (LinearMap.id : M →ₗ[A] M)) hproj z
  have hf := wittCharPModuleTangentEquiv_natural p A k ρ hρ n hn P Q hIP D F hact hD M M (a • (LinearMap.id : M →ₗ[A] M)) hproj ((wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj) z)
  have hs : ((wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj).trans (wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj)) (wittCharPModuleChosenTangentMap p A k ρ hρ n hn P Q hIP D F hact hD M M (a • (LinearMap.id : M →ₗ[A] M)) hproj z) = a • ((wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj).trans (wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj)) z := by
    exact ((congrArg (wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj) hb).trans hf).trans (by
      simp only [TensorProduct.map_smul_left, TensorProduct.map_id, LinearMap.smul_apply, LinearMap.id_apply]
      rfl)
  exact addEquivTransportScalar_eq A (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj) (M ⊗[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q))) ((wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj).trans (wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj)) a z (wittCharPModuleChosenTangentMap p A k ρ hρ n hn P Q hIP D F hact hD M M (a • (LinearMap.id : M →ₗ[A] M)) hproj z) hs

include hact hD in
def wittCharPModuleChosenTangentLinearEquiv :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj);
  (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj) ≃ₗ[A] M ⊗[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj)
  exact (addEquivTransportLinear A (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj) (M ⊗[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q))) ((wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj).trans (wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj)))

include hact hD in
theorem wittCharPModuleChosenTangentLinearEquiv_apply :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj);
  ∀ z : (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj), wittCharPModuleChosenTangentLinearEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj z = wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj ((wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj) z) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj)
  intro z
  rfl

include hact hD in
def wittCharPModuleChosenTangentAtBaseEquiv :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj;
  (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj) ≃ₗ[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj
  exact (wittCharPModuleChosenTangentLinearEquiv p A k ρ hρ n hn P Q hIP D F hact hD A hproj).trans (tensorTargetUnit A (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)))

include hact hD in
theorem wittCharPModuleChosenTangentAtBase_finite_projective :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj;
  Module.Finite A (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj) ∧ Module.Projective A (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj
  letI : Module.Finite A (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := wittCharPOriginalTangent_finite p A k ρ hρ n hn P Q hIP
  letI : Module.Projective A (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := wittCharPOriginalTangent_projective p A k ρ hρ n hn P Q hIP hproj
  exact ⟨Module.Finite.equiv (wittCharPModuleChosenTangentAtBaseEquiv p A k ρ hρ n hn P Q hIP D F hact hD hproj).symm,
    Module.Projective.of_equiv (wittCharPModuleChosenTangentAtBaseEquiv p A k ρ hρ n hn P Q hIP D F hact hD hproj).symm⟩

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPModuleChosenTangentModule
#print axioms VasiuICM.wittCharPModuleChosenTangentModule
#check @VasiuICM.wittCharPModuleChosenTangentModule_smul
#print axioms VasiuICM.wittCharPModuleChosenTangentModule_smul
#check @VasiuICM.wittCharPModuleChosenTangentLinearEquiv
#print axioms VasiuICM.wittCharPModuleChosenTangentLinearEquiv
#check @VasiuICM.wittCharPModuleChosenTangentLinearEquiv_apply
#print axioms VasiuICM.wittCharPModuleChosenTangentLinearEquiv_apply
#check @VasiuICM.wittCharPModuleChosenTangentAtBaseEquiv
#print axioms VasiuICM.wittCharPModuleChosenTangentAtBaseEquiv
#check @VasiuICM.wittCharPModuleChosenTangentAtBase_finite_projective
#print axioms VasiuICM.wittCharPModuleChosenTangentAtBase_finite_projective
