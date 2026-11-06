import RequestProject.Reuse.WittCharPModuleChosenTangentTensorAtBase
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


variable (I : Type uM) [AddCommGroup I] [Module A I]
local instance charITensorAtBaseConsumer : CharP (Unitization A (VasiuSquareZeroModule.Carrier I)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier I) p
local instance charATensorAtBaseConsumer : CharP (Unitization A (VasiuSquareZeroModule.Carrier A)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier A) p

include hact hD in
def consume_wittCharPModuleChosenTangentTensorAtBaseEquiv :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD I hproj;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj;
  (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD I hproj) ≃ₗ[A] I ⊗[A] (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj) := wittCharPModuleChosenTangentTensorAtBaseEquiv p A k ρ hρ n hn P Q hIP D F hact hD I

include hact hD in
theorem consume_wittCharPModuleChosenTangentTensorAtBaseEquiv_body :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD I hproj;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj;
  (wittCharPModuleChosenTangentTensorAtBaseEquiv p A k ρ hρ n hn P Q hIP D F hact hD I hproj) = (wittCharPModuleChosenTangentLinearEquiv p A k ρ hρ n hn P Q hIP D F hact hD I hproj).trans ((wittCharPModuleChosenTangentAtBaseEquiv p A k ρ hρ n hn P Q hIP D F hact hD hproj).symm.lTensor I) := wittCharPModuleChosenTangentTensorAtBaseEquiv_body p A k ρ hρ n hn P Q hIP D F hact hD I

include hact hD in
theorem consume_wittCharPModuleChosenTangentTensorAtBaseEquiv_apply :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD I hproj;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj;
  ∀ z : (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD I hproj), (wittCharPModuleChosenTangentTensorAtBaseEquiv p A k ρ hρ n hn P Q hIP D F hact hD I hproj) z = ((wittCharPModuleChosenTangentAtBaseEquiv p A k ρ hρ n hn P Q hIP D F hact hD hproj).symm.lTensor I) ((wittCharPModuleChosenTangentLinearEquiv p A k ρ hρ n hn P Q hIP D F hact hD I hproj) z) := wittCharPModuleChosenTangentTensorAtBaseEquiv_apply p A k ρ hρ n hn P Q hIP D F hact hD I

include hact hD in
theorem consume_wittCharPModuleChosenTangentTensorAtBaseEquiv_smul :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD I hproj;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj;
  ∀ (r : A) (z : (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD I hproj)), (wittCharPModuleChosenTangentTensorAtBaseEquiv p A k ρ hρ n hn P Q hIP D F hact hD I hproj) (r • z) = r • (wittCharPModuleChosenTangentTensorAtBaseEquiv p A k ρ hρ n hn P Q hIP D F hact hD I hproj) z := wittCharPModuleChosenTangentTensorAtBaseEquiv_smul p A k ρ hρ n hn P Q hIP D F hact hD I


include hact hD in
def consume_wittCharPModuleChosenTangentTensorAtBaseEquiv_fullFields :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD I hproj;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj;
  (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD I hproj) ≃ₗ[A] I ⊗[A] (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD I hproj
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj
  let e := wittCharPModuleChosenTangentTensorAtBaseEquiv p A k ρ hρ n hn P Q hIP D F hact hD I hproj
  exact {
    toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun r z => e.map_smul r z }

end VasiuICM
