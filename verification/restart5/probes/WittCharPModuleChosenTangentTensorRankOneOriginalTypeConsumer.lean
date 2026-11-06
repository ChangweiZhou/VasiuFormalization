import RequestProject.Reuse.WittCharPModuleChosenTangentTensorRankOne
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


variable (I : Type uA) [AddCommGroup I] [Module A I]
local instance charITensorRankOneConsumer : CharP (Unitization A (VasiuSquareZeroModule.Carrier I)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier I) p
local instance charATensorRankOneConsumer : CharP (Unitization A (VasiuSquareZeroModule.Carrier A)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier A) p

include hact hD in
theorem consume_wittCharPModuleChosenTangentTensorAtBase_rankOne_image :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD I hproj;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj;
  let source := (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj);
  let target := (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD I hproj);
  let α : target ≃ₗ[A] I ⊗[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := (wittCharPModuleChosenTangentLinearEquiv p A k ρ hρ n hn P Q hIP D F hact hD I hproj);
  let β : source ≃ₗ[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := (wittCharPModuleChosenTangentAtBaseEquiv p A k ρ hρ n hn P Q hIP D F hact hD hproj);
  ∀ (i : I),
  let actual : source →+ target := wittCharPModuleChosenTangentMap p A k ρ hρ n hn P Q hIP D F hact hD A I (LinearMap.toSpanSingleton A I i) hproj;
  ∀ b : source, α.toFun (actual b) = i ⊗ₜ[A] β.toFun b := wittCharPModuleChosenTangentTensorAtBase_rankOne_image p A k ρ hρ n hn P Q hIP D F hact hD I

include hact hD in
theorem consume_wittCharPModuleChosenTangentTensorAtBase_rankOne :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD I hproj;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj;
  let source := (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj);
  let target := (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD I hproj);
  let α : target ≃ₗ[A] I ⊗[A] source := (wittCharPModuleChosenTangentTensorAtBaseEquiv p A k ρ hρ n hn P Q hIP D F hact hD I hproj);
  ∀ (i : I),
  let actual : source →+ target := wittCharPModuleChosenTangentMap p A k ρ hρ n hn P Q hIP D F hact hD A I (LinearMap.toSpanSingleton A I i) hproj;
  ∀ b : source, α.toFun (actual b) = i ⊗ₜ[A] b := wittCharPModuleChosenTangentTensorAtBase_rankOne p A k ρ hρ n hn P Q hIP D F hact hD I

include hact hD in
theorem consume_wittCharPModuleChosenTangentTensorAtBase_rankOne_functor :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD I hproj;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj;
  let source := (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj);
  let target := (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD I hproj);
  let α : target ≃ₗ[A] I ⊗[A] source := (wittCharPModuleChosenTangentTensorAtBaseEquiv p A k ρ hρ n hn P Q hIP D F hact hD I hproj);
  ∀ (i : I),
  let actual : source →+ target := ((squareZeroModuleNilFunctor A ⋙ wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj).map (ModuleCat.ofHom (LinearMap.toSpanSingleton A I i))).hom;
  ∀ b : source, α.toFun (actual b) = i ⊗ₜ[A] b := wittCharPModuleChosenTangentTensorAtBase_rankOne_functor p A k ρ hρ n hn P Q hIP D F hact hD I

end VasiuICM
