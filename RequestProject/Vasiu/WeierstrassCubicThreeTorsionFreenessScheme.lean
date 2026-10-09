import RequestProject.Vasiu.WeierstrassCubicThreeTorsionFreeness
import RequestProject.Vasiu.WeierstrassCubicTriplingZeroFibreSchemeIso
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Finite flat rank-nine algebra for the actual tripling zero fibre

The already constructed component isomorphism identifies the actual zero fibre,
over its coefficient base, with the spectrum of A times its affine division
algebra. The algebra has an explicit nine-element basis over every base ring.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling

open AlgebraicGeometry CategoryTheory Limits

universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)
variable (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) (h3 : IsUnit (3 : A))

/-- A genuine affine presentation of the zero fibre with an explicit finite free algebra. -/
def zeroFibreFiniteFreeSpecIso :
    Spec (CommRingCat.of (ThreeDivisionTotalRing a1 a3)) ≅ TriplingZeroFibre a1 a3 hΔ :=
  (asIso (coprodSpec A (AffineDivisionRing a1 a3))).symm ≪≫
    zeroFibreComponentsIso a1 a3 hΔ h3

theorem threeDivisionTotal_coprodSpec_over :
    coprodSpec A (AffineDivisionRing a1 a3) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (ThreeDivisionTotalRing a1 a3))) =
    coprod.desc (𝟙 (Spec (CommRingCat.of A)))
      (Spec.map (CommRingCat.ofHom (algebraMap A (AffineDivisionRing a1 a3)))) := by
  apply coprod.hom_ext
  · rw [← Category.assoc, coprodSpec_inl, ← Spec.map_comp, coprod.inl_desc]
    rw [← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext a
    rfl
  · rw [← Category.assoc, coprodSpec_inr, ← Spec.map_comp, coprod.inr_desc]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext a
    rfl

@[reassoc] theorem zeroFibreFiniteFreeSpecIso_over :
    (zeroFibreFiniteFreeSpecIso a1 a3 hΔ h3).hom ≫
      pullback.snd (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) =
    Spec.map (CommRingCat.ofHom (algebraMap A (ThreeDivisionTotalRing a1 a3))) := by
  rw [zeroFibreFiniteFreeSpecIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    zeroFibreComponentsIso_over, ← threeDivisionTotal_coprodSpec_over,
    ← Category.assoc, asIso_inv, IsIso.inv_hom_id, Category.id_comp]

theorem zeroFibreProjection_eq_finiteFreeSpec :
    pullback.snd (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) =
      (zeroFibreFiniteFreeSpecIso a1 a3 hΔ h3).inv ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (ThreeDivisionTotalRing a1 a3))) := by
  rw [← zeroFibreFiniteFreeSpecIso_over a1 a3 hΔ h3,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

include h3 in
theorem triplingZeroFibre_finite :
    IsFinite (pullback.snd (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3))) := by
  letI := threeDivisionTotalRing_finite a1 a3 h3
  haveI : IsFinite (Spec.map (CommRingCat.ofHom
      (algebraMap A (ThreeDivisionTotalRing a1 a3)))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  rw [zeroFibreProjection_eq_finiteFreeSpec a1 a3 hΔ h3]
  infer_instance

include h3 in
theorem triplingZeroFibre_flat :
    Flat (pullback.snd (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3))) := by
  letI := threeDivisionTotalRing_flat a1 a3 h3
  haveI : Flat (Spec.map (CommRingCat.ofHom
      (algebraMap A (ThreeDivisionTotalRing a1 a3)))) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  rw [zeroFibreProjection_eq_finiteFreeSpec a1 a3 hΔ h3]
  infer_instance

end VasiuICM.WeierstrassCubic.Tripling
