import RequestProject.Reuse.OriginalHodgeLiftCoordinates
import RequestProject.Reuse.QuotientHodgePreimageEnlargement

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P]
    (H I : Ideal A) (hHI : H ≤ I) (l t : Type*) [Fintype l] [Fintype t]
    (e : ((l → A) × (t → A)) ≃ₗ[A] P)
    (V : Submodule (A ⧸ H) (P ⧸ (H • (⊤ : Submodule A P))))
    (VI : Submodule (A ⧸ I) (P ⧸ (I • (⊤ : Submodule A P))))
    (hV : Set.image (idealProductQuotientFactor A P H I hHI) (V : Set _) = (VI : Set _))
include hV e in
theorem originalHodgePreimage_enlargement :
    V.comap (idealProductQuotientProjection A P H) ⊔ idealModuleProduct A P I =
      VI.comap (idealProductQuotientProjection A P I) := by
  have hc := quotientHodgePreimage_enlargement A H I hHI l t
    (V.map (originalCoordinateQuotientEquiv A P l t e H).toLinearMap)
    (VI.map (originalCoordinateQuotientEquiv A P l t e I).toLinearMap)
    (originalHodgeLift_coordinates_image A P l t e H I hHI V VI hV)
  have hH : ((V.map (originalCoordinateQuotientEquiv A P l t e H).toLinearMap).comap
      (finiteCoordinateReduction A (A ⧸ H) (Ideal.Quotient.mk H) l t)).map e.toLinearMap =
      V.comap (idealProductQuotientProjection A P H) := by
    rw [← originalHodgePreimage_coordinates A P H l t e V]
    exact Submodule.map_comap_eq_of_surjective e.surjective _
  have hI : ((VI.map (originalCoordinateQuotientEquiv A P l t e I).toLinearMap).comap
      (finiteCoordinateReduction A (A ⧸ I) (Ideal.Quotient.mk I) l t)).map e.toLinearMap =
      VI.comap (idealProductQuotientProjection A P I) := by
    rw [← originalHodgePreimage_coordinates A P I l t e VI]
    exact Submodule.map_comap_eq_of_surjective e.surjective _
  have hh := congrArg (fun N : Submodule A ((l → A) × (t → A)) => N.map e.toLinearMap) hc
  change (_ ⊔ idealModuleProduct A ((l → A) × (t → A)) I).map e.toLinearMap = _ at hh
  try dsimp only at hh
  rw [Submodule.map_sup,hH,hI,idealModuleProduct_equiv_map] at hh
  exact hh
end VasiuICM
