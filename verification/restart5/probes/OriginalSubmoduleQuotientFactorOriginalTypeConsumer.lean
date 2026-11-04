import RequestProject.Reuse.OriginalSubmoduleQuotientFactor

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P]
  (I : Ideal A) (Q : Submodule A P) (hIP : I • (⊤ : Submodule A P) ≤ Q)

example :
    letI := (originalSubmoduleQuotient_torsion A P I Q hIP).module
    ∃ f : (P ⧸ (I • (⊤ : Submodule A P))) →ₗ[A ⧸ I] (P ⧸ Q),
      (∀ x : P, f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (p := Q) x) ∧
      (∀ (a : A) (x : P ⧸ (I • (⊤ : Submodule A P))), f (a • x) = a • f x) ∧
      Function.Surjective f ∧
      LinearMap.ker f = Q.map (idealProductQuotientProjection A P I) := by
  letI := (originalSubmoduleQuotient_torsion A P I Q hIP).module
  exact ⟨originalSubmoduleQuotientFactor A P I Q hIP,
    originalSubmoduleQuotientFactor_mk A P I Q hIP,
    originalSubmoduleQuotientFactor_smul A P I Q hIP,
    originalSubmoduleQuotientFactor_surjective A P I Q hIP,
    originalSubmoduleQuotientFactor_kernel A P I Q hIP⟩

end VasiuICM
