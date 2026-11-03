import RequestProject.Reuse.OriginalHodgeLiftCoordinates
import RequestProject.Reuse.LocalQuotientHodgeNormalPreimage

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [IsLocalRing A] [AddCommGroup P] [Module A P]
    (H : Ideal A) (hH : H ≤ Ring.jacobson A) (l t : Type*) [Fintype l] [Fintype t]
    (e : ((l → A) × (t → A)) ≃ₗ[A] P)
    (V W : Submodule (A ⧸ H) (P ⧸ (H • (⊤ : Submodule A P)))) (hVW : IsCompl V W)
include hH hVW e in
theorem originalHodge_exists_normalPreimage :
    ∃ r s : ℕ, ∃ eH : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
      (V.comap (idealProductQuotientProjection A P H)).comap eH.toLinearMap =
        LinearMap.range (idealNormalInclusion A H (Fin r) (Fin s)) := by
  obtain ⟨r,s,eH,hc⟩ := localQuotientHodge_exists_normalPreimage A H hH l t
    (V.map (originalCoordinateQuotientEquiv A P l t e H).toLinearMap)
    (W.map (originalCoordinateQuotientEquiv A P l t e H).toLinearMap)
    (originalHodgeLift_coordinates_complement A P l t e H V W hVW)
  refine ⟨r,s,eH.trans e,?_⟩
  change ((V.comap (idealProductQuotientProjection A P H)).comap e.toLinearMap).comap
    eH.toLinearMap = _
  rw [originalHodgePreimage_coordinates]
  exact hc
end VasiuICM
