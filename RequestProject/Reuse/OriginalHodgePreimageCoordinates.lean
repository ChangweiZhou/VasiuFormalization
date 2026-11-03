import RequestProject.Reuse.IdealProductQuotientProjection
import RequestProject.Reuse.OriginalCoordinateQuotientEquiv

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P]
    (I : Ideal A) (l t : Type*) [Fintype l] [Fintype t]
    (e : ((l → A) × (t → A)) ≃ₗ[A] P)
    (V : Submodule (A ⧸ I) (P ⧸ (I • (⊤ : Submodule A P))))

theorem originalHodgePreimage_coordinates :
    (V.comap (idealProductQuotientProjection A P I)).comap e.toLinearMap =
      (V.map (originalCoordinateQuotientEquiv A P l t e I).toLinearMap).comap
        (finiteCoordinateReduction A (A ⧸ I) (Ideal.Quotient.mk I) l t) := by
  ext v
  have he : originalCoordinateQuotientEquiv A P l t e I
      (idealProductQuotientProjection A P I (e v)) =
      finiteCoordinateReduction A (A ⧸ I) (Ideal.Quotient.mk I) l t v := by
    rw [idealProductQuotientProjection_apply, originalCoordinateQuotientEquiv_mk,
      e.symm_apply_apply]
  change idealProductQuotientProjection A P I (e v) ∈ V ↔
    finiteCoordinateReduction A (A ⧸ I) (Ideal.Quotient.mk I) l t v ∈
      V.map (originalCoordinateQuotientEquiv A P l t e I).toLinearMap
  rw [← he]
  constructor
  · intro hv
    exact ⟨_,hv,rfl⟩
  · rintro ⟨z,hz,hz'⟩
    exact (originalCoordinateQuotientEquiv A P l t e I).injective hz' ▸ hz
end VasiuICM
