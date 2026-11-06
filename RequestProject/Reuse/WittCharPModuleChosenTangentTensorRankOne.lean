import RequestProject.Reuse.WittCharPModuleChosenTangentTensorAtBase
import RequestProject.Reuse.WittCharPModuleChosenTangentFunctorReadback
/- M1908 SOURCE-ONLY DRAFT: no compiler certification or representation claim. -/
noncomputable section
open TensorProduct CategoryTheory
namespace VasiuICM
universe uA uk uM uN uP
theorem chosenTangentTensorRankOne_unit
    (B : Type*) [CommRing B] (J : Type*) [AddCommGroup J] [Module B J]
    (V : Type*) [AddCommGroup V] [Module B V] (i : J) (x : B ⊗[B] V) :
    TensorProduct.map (LinearMap.toSpanSingleton B J i) (LinearMap.id : V →ₗ[B] V) x =
      i ⊗ₜ[B] tensorTargetUnit B V x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b v =>
    simp only [TensorProduct.map_tmul, LinearMap.toSpanSingleton_apply,
      LinearMap.id_apply, tensorTargetUnit_tmul]
    exact TensorProduct.smul_tmul b i v
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]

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
local instance charITensorRankOne : CharP (Unitization A (VasiuSquareZeroModule.Carrier I)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier I) p
local instance charATensorRankOne : CharP (Unitization A (VasiuSquareZeroModule.Carrier A)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier A) p

include hact hD in
theorem wittCharPModuleChosenTangentTensorAtBase_rankOne_image :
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
  ∀ b : source, α.toFun (actual b) = i ⊗ₜ[A] β.toFun b := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD I hproj
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj
  intro source target α β i actual b
  have hb := wittCharPModuleChosenTangentEquiv_natural p A k ρ hρ n hn P Q hIP D F hact hD A I (LinearMap.toSpanSingleton A I i) hproj b
  have hf := wittCharPModuleTangentEquiv_natural p A k ρ hρ n hn P Q hIP D F hact hD A I (LinearMap.toSpanSingleton A I i) hproj
    ((wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD A hproj) b)
  have he := ((congrArg (wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD I hproj) hb).trans hf).trans
    (chosenTangentTensorRankOne_unit A I (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) i
      ((wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD A hproj)
        ((wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD A hproj) b)))
  exact he

include hact hD in
theorem wittCharPModuleChosenTangentTensorAtBase_rankOne :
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
  ∀ b : source, α.toFun (actual b) = i ⊗ₜ[A] b := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD I hproj
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj
  intro source target α i actual b
  have he := wittCharPModuleChosenTangentTensorAtBase_rankOne_image p A k ρ hρ n hn P Q hIP D F hact hD I hproj i b
  exact (congrArg ((wittCharPModuleChosenTangentAtBaseEquiv p A k ρ hρ n hn P Q hIP D F hact hD hproj).symm.lTensor I) he).trans (by
    exact congrArg (fun v => i ⊗ₜ[A] v)
      ((wittCharPModuleChosenTangentAtBaseEquiv p A k ρ hρ n hn P Q hIP D F hact hD hproj).symm_apply_apply b))

include hact hD in
theorem wittCharPModuleChosenTangentTensorAtBase_rankOne_functor :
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
  ∀ b : source, α.toFun (actual b) = i ⊗ₜ[A] b := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD I hproj
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj
  intro source target α i actual b
  have h := wittCharPModuleChosenTangentMap_functor_map p A k ρ hρ n hn P Q hIP D F hact hD A I (LinearMap.toSpanSingleton A I i) hproj
  have h' := congrArg (fun f : source →+ target => α.toFun (f b)) h
  exact h'.trans (wittCharPModuleChosenTangentTensorAtBase_rankOne p A k ρ hρ n hn P Q hIP D F hact hD I hproj i b)

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPModuleChosenTangentTensorAtBase_rankOne
#print axioms VasiuICM.wittCharPModuleChosenTangentTensorAtBase_rankOne
#check @VasiuICM.wittCharPModuleChosenTangentTensorAtBase_rankOne_functor
#print axioms VasiuICM.wittCharPModuleChosenTangentTensorAtBase_rankOne_functor

#check @VasiuICM.chosenTangentTensorRankOne_unit
#print axioms VasiuICM.chosenTangentTensorRankOne_unit

#check @VasiuICM.wittCharPModuleChosenTangentTensorAtBase_rankOne_image
#print axioms VasiuICM.wittCharPModuleChosenTangentTensorAtBase_rankOne_image
