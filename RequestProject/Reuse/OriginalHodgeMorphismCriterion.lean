import RequestProject.Reuse.OriginalHodgeMorphismRestriction

noncomputable section
namespace VasiuICM
variable (A P P' : Type*) [CommRing A] [AddCommGroup P] [Module A P]
  [AddCommGroup P'] [Module A P'] (H : Ideal A)
  (V : Submodule (A ⧸ H) (P ⧸ (H • (⊤ : Submodule A P))))
  (V' : Submodule (A ⧸ H) (P' ⧸ (H • (⊤ : Submodule A P'))))
  (g : P →ₗ[A] P')

theorem originalHodgeMorphism_preserves_iff :
    V.map (idealProductQuotientMap A P P' H g) ≤ V' ↔
      ∀ v : P, v ∈ V.comap (idealProductQuotientProjection A P H) →
        g v ∈ V'.comap (idealProductQuotientProjection A P' H) := by
  constructor
  · exact fun hg => originalHodgeMorphism_preserves A P P' H V V' g hg
  · intro hg
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨v,rfl⟩ := idealProductQuotientProjection_surjective A P H z
    rw [idealProductQuotientMap_projection]
    exact hg v hz
end VasiuICM
