import RequestProject.Reuse.WittCharPModuleChosenTangentLinear
set_option pp.universes true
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
local instance charMChosenTangentLinearConsumer : CharP (Unitization A (VasiuSquareZeroModule.Carrier M)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier M) p

include hact hD in
def consume_wittCharPModuleChosenTangentModule :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  Module A (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj) := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M

include hact hD in
theorem consume_wittCharPModuleChosenTangentModule_smul :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj);
  ∀ (a : A) (z : (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj)), a • z = wittCharPModuleChosenTangentMap p A k ρ hρ n hn P Q hIP D F hact hD M M (a • (LinearMap.id : M →ₗ[A] M)) hproj z := wittCharPModuleChosenTangentModule_smul p A k ρ hρ n hn P Q hIP D F hact hD M

include hact hD in
def consume_wittCharPModuleChosenTangentLinearEquiv :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj);
  (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj) ≃ₗ[A] M ⊗[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := wittCharPModuleChosenTangentLinearEquiv p A k ρ hρ n hn P Q hIP D F hact hD M

include hact hD in
theorem consume_wittCharPModuleChosenTangentLinearEquiv_apply :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj);
  ∀ z : (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj), wittCharPModuleChosenTangentLinearEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj z = wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj ((wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj) z) := wittCharPModuleChosenTangentLinearEquiv_apply p A k ρ hρ n hn P Q hIP D F hact hD M

include hact hD in
def consume_wittCharPModuleChosenTangentAtBaseEquiv :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj;
  (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj) ≃ₗ[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := wittCharPModuleChosenTangentAtBaseEquiv p A k ρ hρ n hn P Q hIP D F hact hD

include hact hD in
theorem consume_wittCharPModuleChosenTangentAtBase_finite_projective :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj;
  Module.Finite A (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj) ∧ Module.Projective A (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj) := wittCharPModuleChosenTangentAtBase_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD
end VasiuICM
