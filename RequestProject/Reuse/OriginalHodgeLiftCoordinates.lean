import RequestProject.Reuse.OriginalHodgePreimageCoordinates

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P]
    (l t : Type*) [Fintype l] [Fintype t]
    (e : ((l → A) × (t → A)) ≃ₗ[A] P)

theorem originalHodgeLift_coordinates_complement (H : Ideal A)
    (V W : Submodule (A ⧸ H) (P ⧸ (H • (⊤ : Submodule A P)))) (hVW : IsCompl V W) :
    IsCompl (V.map (originalCoordinateQuotientEquiv A P l t e H).toLinearMap)
      (W.map (originalCoordinateQuotientEquiv A P l t e H).toLinearMap) :=
  (Submodule.orderIsoMapComap (originalCoordinateQuotientEquiv A P l t e H)).isCompl_iff.mp hVW

theorem originalHodgeLift_coordinates_image (H I : Ideal A) (hHI : H ≤ I)
    (V : Submodule (A ⧸ H) (P ⧸ (H • (⊤ : Submodule A P))))
    (VI : Submodule (A ⧸ I) (P ⧸ (I • (⊤ : Submodule A P))))
    (hV : Set.image (idealProductQuotientFactor A P H I hHI) (V : Set _) = (VI : Set _)) :
    Set.image (finiteCoordinateReduction (A ⧸ H) (A ⧸ I) (Ideal.Quotient.factor hHI) l t)
      (V.map (originalCoordinateQuotientEquiv A P l t e H).toLinearMap : Set _) =
      (VI.map (originalCoordinateQuotientEquiv A P l t e I).toLinearMap : Set _) := by
  ext z
  constructor
  · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
    have hh : idealProductQuotientFactor A P H I hHI w ∈ VI := by
      change idealProductQuotientFactor A P H I hHI w ∈ (VI : Set _)
      rw [← hV]
      exact ⟨w,hw,rfl⟩
    exact ⟨_,hh,originalCoordinateQuotientEquiv_factor A P l t e H I hHI w⟩
  · rintro ⟨w,hw,rfl⟩
    have hh : w ∈ Set.image (idealProductQuotientFactor A P H I hHI) (V : Set _) := by
      rw [hV]
      exact hw
    obtain ⟨v,hv,rfl⟩ := hh
    exact ⟨_,⟨v,hv,rfl⟩,(originalCoordinateQuotientEquiv_factor A P l t e H I hHI v).symm⟩
end VasiuICM
