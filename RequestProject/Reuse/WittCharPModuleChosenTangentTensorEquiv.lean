import RequestProject.Reuse.WittCharPModuleChosenTangent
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
local instance charMChosenTangentTensorEquiv : CharP (Unitization A (VasiuSquareZeroModule.Carrier M)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier M) p
include hact hD in
def wittCharPModuleChosenTangentTensorEquiv :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj) ≃+ M ⊗[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  exact (wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj).trans (wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj)
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPModuleChosenTangentTensorEquiv
#print axioms VasiuICM.wittCharPModuleChosenTangentTensorEquiv
