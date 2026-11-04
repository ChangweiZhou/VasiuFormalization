import RequestProject.Reuse.OriginalWeakHodgeNormalCoordinates

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [IsLocalRing A]
  [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
  (I : Ideal A) (hI : I ≤ Ring.jacobson A)
  (Q : Submodule A P) (hIP : I • (⊤ : Submodule A P) ≤ Q)

example :
    letI := (originalSubmoduleQuotient_torsion A P I Q hIP).module
    Module.Projective (A ⧸ I) (P ⧸ Q) →
    ∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
      Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)) := by
  exact originalWeakHodge_exists_normalCoordinates A P I hI Q hIP

end VasiuICM
