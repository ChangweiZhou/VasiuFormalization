import RequestProject.Reuse.WittCharPOriginalTangentTargetComparisons
set_option pp.universes true
noncomputable section
open TensorProduct DirectSum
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
variable (ι : Type*) [DecidableEq ι] (M : ι → Type*)
  [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]

def consume_wittCharPOriginalTangentDirectSum :
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  (⨁ i, M i) ⊗[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) ≃ₗ[A] ⨁ i, M i ⊗[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := wittCharPOriginalTangentDirectSum p A k ρ hρ n hn P Q ι M

omit [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P] in
theorem consume_wittCharPOriginalTangentDirectSum_summand :
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  ∀ (i : ι) (m : M i) (v : (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q))), wittCharPOriginalTangentDirectSum p A k ρ hρ n hn P Q ι M (DirectSum.lof A ι M i m ⊗ₜ[A] v) = DirectSum.lof A ι (fun i => M i ⊗[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q))) i (m ⊗ₜ[A] v) := wittCharPOriginalTangentDirectSum_summand p A k ρ hρ n hn P Q ι M

def consume_wittCharPOriginalTangentUnit :
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  A ⊗[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) ≃ₗ[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := wittCharPOriginalTangentUnit p A k ρ hρ n hn P Q

omit [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P] in
theorem consume_wittCharPOriginalTangentUnit_tmul :
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  ∀ (a : A) (v : (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q))), wittCharPOriginalTangentUnit p A k ρ hρ n hn P Q (a ⊗ₜ[A] v) = a • v := wittCharPOriginalTangentUnit_tmul p A k ρ hρ n hn P Q

omit [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P] in
theorem consume_wittCharPOriginalTangent_finite_projective :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  Module.Finite A (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) ∧ Module.Projective A (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := wittCharPOriginalTangent_finite_projective p A k ρ hρ n hn P Q hIP
end VasiuICM
