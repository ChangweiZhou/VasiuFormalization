import RequestProject.Vasiu.SpecOpenImmersionOfPrincipalCertificates

/-! Bijectivity of the SAME canonical Away map supplies the exact composite
localization algebra required by the actual open-immersion certificate. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

theorem isLocalization_of_canonicalAwayMap_bijective
    {B C : Type u} [CommRing B] [CommRing C] (φ : B →+* C) (b : B)
    (h : Function.Bijective (Localization.awayMap φ b)) :
    letI := ((algebraMap C (Localization.Away (φ b))).comp φ).toAlgebra
    IsLocalization.Away b (Localization.Away (φ b)) := by
  letI := ((algebraMap C (Localization.Away (φ b))).comp φ).toAlgebra
  let F : Localization.Away b →ₐ[B] Localization.Away (φ b) :=
    { toRingHom := Localization.awayMap φ b
      commutes' := by
        intro x
        change Localization.awayMap φ b (algebraMap B (Localization.Away b) x) =
          algebraMap C (Localization.Away (φ b)) (φ x)
        simp [Localization.awayMap, IsLocalization.Away.map] }
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers b) (AlgEquiv.ofBijective F h)

/-- No arbitrary localization-ring isomorphism is substituted: bijectivity
is required for the canonical map induced by the SAME stage morphism φ. -/
theorem spec_isOpenImmersion_of_canonicalAwayMap_bijective
    {B C : Type u} [CommRing B] [CommRing C] (φ : B →+* C)
    {ι : Type v} (b : ι → B)
    (hcover : Ideal.span (Set.range (fun i => φ (b i))) = ⊤)
    (hbij : ∀ i, Function.Bijective (Localization.awayMap φ (b i))) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) :=
  spec_isOpenImmersion_of_principal_certificates φ b hcover
    (fun i => isLocalization_of_canonicalAwayMap_bijective φ (b i) (hbij i))

end VasiuICM
#print axioms VasiuICM.isLocalization_of_canonicalAwayMap_bijective
#print axioms VasiuICM.spec_isOpenImmersion_of_canonicalAwayMap_bijective
