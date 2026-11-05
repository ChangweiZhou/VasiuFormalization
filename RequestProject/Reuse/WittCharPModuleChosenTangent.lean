import RequestProject.Reuse.SquareZeroModuleNilEmbedding
import RequestProject.Reuse.WittCharPAugmentationNilFunctor
import RequestProject.Reuse.WittCharPUnitizationCokernelBoundNaturality
import RequestProject.Reuse.WittCharPModuleTangentLinear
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
local instance charMChosenTangent : CharP (Unitization A (VasiuSquareZeroModule.Carrier M)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier M) p

variable (N : Type uN) [AddCommGroup N] [Module A N] (f : M →ₗ[A] N)
local instance charNChosenTangent : CharP (Unitization A (VasiuSquareZeroModule.Carrier N)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier N) p

include hact hD in
abbrev wittCharPModuleChosenTangent :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  Type (max uA uM uP) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  exact wittCharPUnitizationChosenCokernel p A k ρ hρ n hn (VasiuSquareZeroModule.Carrier M) (squareZeroModuleNilObject A M).nilpotent P Q hIP D F hact hD hproj

include hact hD in
theorem wittCharPModuleChosenTangent_functor_obj :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  ((squareZeroModuleNilFunctor A ⋙ wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj).obj (ModuleCat.of A M) : Type (max uA uM uP)) = (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  rfl

include hact hD in
def wittCharPModuleChosenTangentMap :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj) →+ (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD N hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  exact wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn (VasiuSquareZeroModule.Carrier M) (squareZeroModuleNilObject A M).nilpotent P Q hIP D F hact hD (VasiuSquareZeroModule.Carrier N) (squareZeroModuleNilObject A N).nilpotent (VasiuSquareZeroModule.map A M N f) hproj

include hact hD in
def wittCharPModuleChosenTangentEquiv :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj) ≃+ (wittCharPModuleTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  exact wittCharPUnitizationCokernelBoundEquiv p A k ρ hρ n hn (VasiuSquareZeroModule.Carrier M) (Classical.choose (squareZeroModuleNilObject A M).nilpotent) (Classical.choose_spec (squareZeroModuleNilObject A M).nilpotent) P Q hIP D F hact hD 2 (VasiuSquareZeroModule.augmentation_square_zero A M) hproj

include hact hD in
theorem wittCharPModuleChosenTangentEquiv_natural :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  ∀ z : (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj), wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD N hproj (wittCharPModuleChosenTangentMap p A k ρ hρ n hn P Q hIP D F hact hD M N f hproj z) = wittCharPModuleTangentMap p A k ρ hρ n hn P Q hIP D F hact hD M N f hproj (wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj z) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj z
  exact wittCharPUnitizationCokernelBoundEquiv_natural p A k ρ hρ n hn (VasiuSquareZeroModule.Carrier M) (Classical.choose (squareZeroModuleNilObject A M).nilpotent) (Classical.choose_spec (squareZeroModuleNilObject A M).nilpotent) P Q hIP D F hact hD (VasiuSquareZeroModule.Carrier N) (Classical.choose (squareZeroModuleNilObject A N).nilpotent) (Classical.choose_spec (squareZeroModuleNilObject A N).nilpotent) (VasiuSquareZeroModule.map A M N f) 2 (VasiuSquareZeroModule.augmentation_square_zero A M) 2 (VasiuSquareZeroModule.augmentation_square_zero A N) hproj z

include hact hD in
theorem wittCharPModuleChosenTangentEquiv_scalarMap :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj;
  ∀ (a : A) (z : (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj)), wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj (wittCharPModuleChosenTangentMap p A k ρ hρ n hn P Q hIP D F hact hD M M (a • (LinearMap.id : M →ₗ[A] M)) hproj z) = a • (wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj z) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj
  intro a z
  exact (wittCharPModuleChosenTangentEquiv_natural p A k ρ hρ n hn P Q hIP D F hact hD M M (a • (LinearMap.id : M →ₗ[A] M)) hproj z).trans
    (wittCharPModuleTangentModule_smul p A k ρ hρ n hn P Q hIP D F hact hD M hproj a (wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj z)).symm

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPModuleChosenTangent
#print axioms VasiuICM.wittCharPModuleChosenTangent
#check @VasiuICM.wittCharPModuleChosenTangent_functor_obj
#print axioms VasiuICM.wittCharPModuleChosenTangent_functor_obj
#check @VasiuICM.wittCharPModuleChosenTangentMap
#print axioms VasiuICM.wittCharPModuleChosenTangentMap
#check @VasiuICM.wittCharPModuleChosenTangentEquiv
#print axioms VasiuICM.wittCharPModuleChosenTangentEquiv
#check @VasiuICM.wittCharPModuleChosenTangentEquiv_natural
#print axioms VasiuICM.wittCharPModuleChosenTangentEquiv_natural
#check @VasiuICM.wittCharPModuleChosenTangentEquiv_scalarMap
#print axioms VasiuICM.wittCharPModuleChosenTangentEquiv_scalarMap
