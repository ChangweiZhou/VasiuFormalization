import RequestProject.Reuse.WittCharPModuleChosenTangent
import RequestProject.Reuse.WittCharPAugmentationNilFunctorReadback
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
local instance charMChosenTangentFunctorReadback : CharP (Unitization A (VasiuSquareZeroModule.Carrier M)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier M) p
variable (N : Type uM) [AddCommGroup N] [Module A N] (f : M →ₗ[A] N)
local instance charNChosenTangentFunctorReadback : CharP (Unitization A (VasiuSquareZeroModule.Carrier N)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier N) p
include hact hD in
theorem wittCharPModuleChosenTangentMap_functor_map :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let source := (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj);
  let target := (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD N hproj);
  let actual : source →+ target := ((squareZeroModuleNilFunctor A ⋙ wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj).map (ModuleCat.ofHom f)).hom;
  let native : source →+ target := wittCharPModuleChosenTangentMap p A k ρ hρ n hn P Q hIP D F hact hD M N f hproj;
  actual = native := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj source target actual native
  exact wittCharPAugmentationNilFunctor_map_hom p A k ρ hρ n hn P Q hIP D F hact hD
    (squareZeroModuleNilObject A M) (squareZeroModuleNilObject A N)
    (VasiuSquareZeroModule.map A M N f) hproj
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPModuleChosenTangentMap_functor_map
#print axioms VasiuICM.wittCharPModuleChosenTangentMap_functor_map
