import RequestProject.Reuse.OriginalSubmoduleQuotientComplement

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P]
  (I : Ideal A) (Q : Submodule A P) (hIP : I • (⊤ : Submodule A P) ≤ Q)

example :
    letI := (originalSubmoduleQuotient_torsion A P I Q hIP).module
    Module.Projective (A ⧸ I) (P ⧸ Q) →
    ∃ s : (P ⧸ Q) →ₗ[A ⧸ I] (P ⧸ (I • (⊤ : Submodule A P))),
      (originalSubmoduleQuotientFactor A P I Q hIP).comp s = LinearMap.id ∧
      (∀ (a : A) (x : P ⧸ Q), s (a • x) = a • s x) := by
  exact originalSubmoduleQuotient_exists_section A P I Q hIP

example :
    letI := (originalSubmoduleQuotient_torsion A P I Q hIP).module
    Module.Projective (A ⧸ I) (P ⧸ Q) →
    ∃ W : Submodule (A ⧸ I) (P ⧸ (I • (⊤ : Submodule A P))),
      IsCompl (Q.map (idealProductQuotientProjection A P I)) W ∧
      (Q.map (idealProductQuotientProjection A P I)).comap
        (idealProductQuotientProjection A P I) = Q := by
  exact originalSubmoduleQuotient_exists_complement A P I Q hIP

end VasiuICM
