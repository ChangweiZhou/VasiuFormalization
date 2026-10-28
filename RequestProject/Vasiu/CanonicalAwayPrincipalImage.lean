import RequestProject.Vasiu.CanonicalAwayBijectiveLocalization

/-! A unit image plus bijectivity of the SAME canonical Away map produces
an actual localization and its exact principal-open image. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

 theorem isLocalization_of_unit_image_canonicalAway_bijective
    {B C : Type u} [CommRing B] [CommRing C] (φ : B →+* C) (b : B)
    (hu : IsUnit (φ b)) (hb : Function.Bijective (Localization.awayMap φ b)) :
    letI := φ.toAlgebra
    IsLocalization.Away b C := by
  letI := φ.toAlgebra
  letI := ((algebraMap C (Localization.Away (φ b))).comp φ).toAlgebra
  letI : IsLocalization.Away b (Localization.Away (φ b)) :=
    isLocalization_of_canonicalAwayMap_bijective φ b hb
  let e0 := IsLocalization.atUnit C (Localization.Away (φ b)) (φ b) hu
  let e : Localization.Away (φ b) ≃ₐ[B] C :=
    { e0.symm.toRingEquiv with
      commutes' := by
        intro x
        exact e0.symm.commutes (φ x) }
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers b) e

 theorem spec_principal_image_of_unit_canonicalAway_bijective
    {B C : Type u} [CommRing B] [CommRing C] (φ : B →+* C) (b : B)
    (hu : IsUnit (φ b)) (hb : Function.Bijective (Localization.awayMap φ b)) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) ∧
      Set.range (PrimeSpectrum.comap φ) =
        (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B)) := by
  letI := φ.toAlgebra
  letI : IsLocalization.Away b C :=
    isLocalization_of_unit_image_canonicalAway_bijective φ b hu hb
  exact ⟨IsOpenImmersion.of_isLocalization b,
    PrimeSpectrum.localization_away_comap_range C b⟩

end VasiuICM
#print axioms VasiuICM.isLocalization_of_unit_image_canonicalAway_bijective
#print axioms VasiuICM.spec_principal_image_of_unit_canonicalAway_bijective
