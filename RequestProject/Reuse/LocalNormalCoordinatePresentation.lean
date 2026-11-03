import RequestProject.Reuse.LocalNormalDecompositionBases
import RequestProject.Reuse.NormalDecompositionCoordinates

noncomputable section
namespace VasiuICM
variable (A P L T : Type*) [CommRing A] [IsLocalRing A]
  [AddCommGroup P] [Module A P] [AddCommGroup L] [Module A L] [AddCommGroup T] [Module A T]
  [Module.Finite A P] [Module.Projective A P]

theorem localNormalDecomposition_exists_coordinatePresentation
    (I : Ideal A) (Q : Submodule A P) (d : (L × T) ≃ₗ[A] P)
    (hQ : Q = ((⊤ : Submodule A L).prod (I • (⊤ : Submodule A T))).map d.toLinearMap) :
    ∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
      Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)) := by
  obtain ⟨r, s, ⟨b⟩, ⟨c⟩⟩ := localNormalDecomposition_exists_finBases A P L T d
  exact ⟨r, s, normalDecompositionCoordinateEquiv A P L T (Fin r) (Fin s) b c d,
    normalDecompositionCoordinateEquiv_Q A P L T (Fin r) (Fin s) b c d I Q hQ⟩

end VasiuICM
