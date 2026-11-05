import RequestProject.Reuse.WittCharPOriginalTangentModule
set_option pp.universes true
attribute [local instance] RingHomInvPair.of_ringEquiv
noncomputable section
open TensorProduct
namespace VasiuICM
universe uA uk uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)

def consume_wittCharPOriginalTangentModule : Module A (P ⧸ Q) := wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP

omit [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P] in
theorem consume_wittCharPOriginalTangentModule_smul :
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  ∀ (r : (wittCharPRestrictedSubring p A k ρ hρ n hn)) (z : (P ⧸ Q)), ((wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) r) • z = r • z := wittCharPOriginalTangentModule_smul p A k ρ hρ n hn P Q hIP

def consume_wittCharPOriginalTangentTower :
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  IsScalarTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (P ⧸ Q) := wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP

def consume_wittCharPOriginalTangentQuotientEquiv :
  letI := (originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP);
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  (P ⧸ Q) ≃ₛₗ[RingHomClass.toRingHom (wittCharPRestrictedQuotientEquiv p A k ρ hρ n hn)] (P ⧸ Q) := wittCharPOriginalTangentQuotientEquiv p A k ρ hρ n hn P Q hIP

omit [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P] in
theorem consume_wittCharPOriginalTangentQuotient_projective :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  Module.Projective A (P ⧸ Q) := wittCharPOriginalTangentQuotient_projective p A k ρ hρ n hn P Q hIP

def consume_wittCharPOriginalTangentBaseChangeEquiv :
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  letI := (wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP);
  (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) ≃ₗ[A] (P ⧸ Q) := wittCharPOriginalTangentBaseChangeEquiv p A k ρ hρ n hn P Q hIP

omit [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P] in
theorem consume_wittCharPOriginalTangentBaseChangeEquiv_tmul :
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  letI := (wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP);
  ∀ (a : A) (z : (P ⧸ Q)), (wittCharPOriginalTangentBaseChangeEquiv p A k ρ hρ n hn P Q hIP) (a ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] z) = a • z := wittCharPOriginalTangentBaseChangeEquiv_tmul p A k ρ hρ n hn P Q hIP

include hIP in
omit [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P] in
theorem consume_wittCharPOriginalTangent_finite :
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  letI := (wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP);
  Module.Finite A (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := wittCharPOriginalTangent_finite p A k ρ hρ n hn P Q hIP

omit [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P] in
theorem consume_wittCharPOriginalTangent_projective :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  letI := (wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP);
  Module.Projective A (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := wittCharPOriginalTangent_projective p A k ρ hρ n hn P Q hIP
end VasiuICM
