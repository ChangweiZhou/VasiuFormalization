import RequestProject.Reuse.LocalProjectiveSummandBasis
import Mathlib.LinearAlgebra.Prod

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] [IsLocalRing A]
  (P L T : Type*) [AddCommGroup P] [Module A P]
  [AddCommGroup L] [Module A L] [AddCommGroup T] [Module A T]
  [Module.Finite A P] [Module.Projective A P]

theorem localNormalDecomposition_exists_finBases (d : (L × T) ≃ₗ[A] P) :
    ∃ r s : ℕ, Nonempty (Module.Basis (Fin r) A L) ∧ Nonempty (Module.Basis (Fin s) A T) := by
  have hl : ((LinearMap.fst A L T).comp d.symm.toLinearMap).comp
      (d.toLinearMap.comp (LinearMap.inl A L T)) = LinearMap.id := by
    apply LinearMap.ext
    intro l
    change (d.symm (d (l, 0))).1 = l
    rw [d.symm_apply_apply]
  have ht : ((LinearMap.snd A L T).comp d.symm.toLinearMap).comp
      (d.toLinearMap.comp (LinearMap.inr A L T)) = LinearMap.id := by
    apply LinearMap.ext
    intro t
    change (d.symm (d (0, t))).2 = t
    rw [d.symm_apply_apply]
  obtain ⟨r, hr⟩ := localProjectiveSummand_exists_finBasis A P L
    (d.toLinearMap.comp (LinearMap.inl A L T)) ((LinearMap.fst A L T).comp d.symm.toLinearMap) hl
  obtain ⟨s, hs⟩ := localProjectiveSummand_exists_finBasis A P T
    (d.toLinearMap.comp (LinearMap.inr A L T)) ((LinearMap.snd A L T).comp d.symm.toLinearMap) ht
  exact ⟨r, s, hr, hs⟩

end VasiuICM
