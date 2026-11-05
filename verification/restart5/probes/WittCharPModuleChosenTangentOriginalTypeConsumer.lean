import RequestProject.Reuse.WittCharPModuleChosenTangent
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
local instance charMChosenTangentConsumer : CharP (Unitization A (VasiuSquareZeroModule.Carrier M)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier M) p
variable (N : Type uN) [AddCommGroup N] [Module A N] (f : M →ₗ[A] N)
local instance charNChosenTangentConsumer : CharP (Unitization A (VasiuSquareZeroModule.Carrier N)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier N) p

include hact hD in
abbrev consume_wittCharPModuleChosenTangent :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  Type (max uA uM uP) := wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M

include hact hD in
theorem consume_wittCharPModuleChosenTangent_functor_obj :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  ((squareZeroModuleNilFunctor A ⋙ wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj).obj (ModuleCat.of A M) : Type (max uA uM uP)) = (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj) := wittCharPModuleChosenTangent_functor_obj p A k ρ hρ n hn P Q hIP D F hact hD M

include hact hD in
def consume_wittCharPModuleChosenTangentMap :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj) →+ (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD N hproj) := wittCharPModuleChosenTangentMap p A k ρ hρ n hn P Q hIP D F hact hD M N f

include hact hD in
def consume_wittCharPModuleChosenTangentEquiv :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj) ≃+ (wittCharPModuleTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj) := wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M

include hact hD in
theorem consume_wittCharPModuleChosenTangentEquiv_natural :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  ∀ z : (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj), wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD N hproj (wittCharPModuleChosenTangentMap p A k ρ hρ n hn P Q hIP D F hact hD M N f hproj z) = wittCharPModuleTangentMap p A k ρ hρ n hn P Q hIP D F hact hD M N f hproj (wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj z) := wittCharPModuleChosenTangentEquiv_natural p A k ρ hρ n hn P Q hIP D F hact hD M N f

include hact hD in
theorem consume_wittCharPModuleChosenTangentEquiv_scalarMap :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj;
  ∀ (a : A) (z : (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj)), wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj (wittCharPModuleChosenTangentMap p A k ρ hρ n hn P Q hIP D F hact hD M M (a • (LinearMap.id : M →ₗ[A] M)) hproj z) = a • (wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj z) := wittCharPModuleChosenTangentEquiv_scalarMap p A k ρ hρ n hn P Q hIP D F hact hD M
end VasiuICM
