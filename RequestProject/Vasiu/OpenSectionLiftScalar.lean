import RequestProject.Vasiu.OriginalPrincipalPartsOpenSections
import RequestProject.Vasiu.IdentityChartAugmentation

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

/-- The inverse coefficient iso is literally restriction along the open
inclusion, with the full source open written explicitly. -/
theorem openRestrictionCoefficientIso_inv_eq_appLE
    {X : Scheme.{u}} (U : X.Opens) :
    (openRestrictionCoefficientIso U).inv = U.ι.appLE U ⊤ (by simp) := by
  change X.presheaf.map (eqToHom U.ι_image_top).op ≫ (U.ι.appIso ⊤).hom = _
  rw [Scheme.Hom.appIso_hom',Scheme.Hom.map_appLE]

/-- An actual factor of the identity/section through U reads the SAME
augmentation, not merely an abstract quotient scalar map. -/
theorem open_lift_appTop_eq_augmentation
    {S X : Scheme.{u}} [IsAffine S] (e : S ⟶ X)
    (U : X.affineOpens) (hpre : e ⁻¹ᵁ U.1 = ⊤)
    (eU : S ⟶ U.1.toScheme) (heU : eU ≫ U.1.ι = e) :
    eU.appTop = (openRestrictionCoefficientIso U.1).hom ≫
      CommRingCat.ofHom (IdentityChart.augmentationRingHom e U
        ⟨⊤,isAffineOpen_top S⟩ hpre) := by
  subst e
  let e := eU ≫ U.1.ι
  have hh : (openRestrictionCoefficientIso U.1).inv ≫ eU.appTop =
      e.appLE U.1 ⊤ (by rw [hpre]) := by
    rw [openRestrictionCoefficientIso_inv_eq_appLE]
    have htop : eU.appLE ⊤ ⊤ (by simp) = eU.appTop := eU.appLE_eq_app
    rw [← htop]
    rw [Scheme.Hom.appLE_comp_appLE]
  have he : e.appLE U.1 ⊤ (by rw [hpre]) =
      CommRingCat.ofHom (IdentityChart.augmentationRingHom e U
        ⟨⊤,isAffineOpen_top S⟩ hpre) := rfl
  rw [← he,← hh,← Category.assoc,Iso.hom_inv_id,Category.id_comp]

end VasiuICM
#print axioms VasiuICM.open_lift_appTop_eq_augmentation
