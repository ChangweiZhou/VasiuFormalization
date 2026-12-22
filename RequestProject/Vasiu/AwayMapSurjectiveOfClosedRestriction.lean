import RequestProject.Vasiu.CartesianChartOverlapClosedImmersion
import Mathlib.RingTheory.Localization.Away.Basic

/-! Literal localization of a ring map whose actual principal-open
restriction is a closed immersion. ΓSpec transport is explicit. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

lemma spec_localizationAway_opensRange
    {R : Type u} [CommRing R] (r : R) :
    (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))).opensRange =
      PrimeSpectrum.basicOpen r := by
  apply TopologicalSpace.Opens.ext
  exact PrimeSpectrum.localization_away_comap_range (Localization.Away r) r

lemma isPullback_spec_awayMap
    {R B : Type u} [CommRing R] [CommRing B] (θ : R →+* B) (r : R) :
    IsPullback (Spec.map (CommRingCat.ofHom (Localization.awayMap θ r)))
      (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (θ r)))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))
      (Spec.map (CommRingCat.ofHom θ)) := by
  apply IsOpenImmersion.isPullback
  · simp only [← Spec.map_comp,← CommRingCat.ofHom_comp]
    congr 1
    ext a
    change algebraMap B (Localization.Away (θ r)) (θ a) =
      Localization.awayMap θ r (algebraMap R (Localization.Away r) a)
    simp only [Localization.awayMap,IsLocalization.Away.map,IsLocalization.map_eq]
  · rw [spec_localizationAway_opensRange,spec_localizationAway_opensRange]
    exact SpecMap_preimage_basicOpen (CommRingCat.ofHom θ) r

/-- No coordinate-ring identification is suppressed: actual Spec closed
immersion gives ring surjectivity through the two canonical ΓSpec isomorphisms. -/
lemma ringHom_surjective_of_spec_closedImmersion
    {R B : Type u} [CommRing R] [CommRing B] (θ : R →+* B)
    [IsClosedImmersion (Spec.map (CommRingCat.ofHom θ))] : Function.Surjective θ := by
  have hs := (Spec.map (CommRingCat.ofHom θ)).app_surjective ⊤
    (isAffineOpen_top (Spec (.of R)))
  have hn : (Scheme.ΓSpecIso (.of R)).inv ≫
      (Spec.map (CommRingCat.ofHom θ)).appTop ≫ (Scheme.ΓSpecIso (.of B)).hom =
      CommRingCat.ofHom θ := by
    rw [← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,Category.assoc,
      Iso.inv_hom_id,Category.comp_id]
  have hsurj : Function.Surjective ((Scheme.ΓSpecIso (.of R)).inv ≫
      (Spec.map (CommRingCat.ofHom θ)).appTop ≫ (Scheme.ΓSpecIso (.of B)).hom) :=
    by
      have hR := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2
      have hB := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of B)).hom).2
      simpa only [CommRingCat.hom_comp,RingHom.coe_comp] using! hB.comp (hs.comp hR)
  simpa only [hn] using! hsurj

/-- The actual restricted Spec morphism, not a supplied localization-map
hypothesis, forces surjectivity of the literal Localization.awayMap. -/
theorem awayMap_surjective_of_closedImmersion_restriction
    {R B : Type u} [CommRing R] [CommRing B] (θ : R →+* B) (r : R)
    [IsClosedImmersion ((Spec.map (CommRingCat.ofHom θ)) ∣_ PrimeSpectrum.basicOpen r)] :
    Function.Surjective (Localization.awayMap θ r) := by
  let W : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen r
  let jR := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))
  have hR : jR.opensRange = W := spec_localizationAway_opensRange r
  have hrange : Set.range jR.base ⊆ Set.range W.ι.base := by
    intro z hz
    have hzW : z ∈ W := hR.le hz
    exact ⟨⟨z,hzW⟩,rfl⟩
  let k : Spec (.of (Localization.Away r)) ⟶ W.toScheme :=
    IsOpenImmersion.lift W.ι jR hrange
  have hk : k ≫ W.ι = jR := IsOpenImmersion.lift_fac _ _ _
  have H := isPullback_spec_awayMap θ r
  change IsPullback _ _ jR _ at H
  rw [← hk] at H
  have Htop := H.of_bot' (isPullback_morphismRestrict (Spec.map (CommRingCat.ofHom θ)) W)
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Localization.awayMap θ r))) :=
    MorphismProperty.of_isPullback Htop.flip
      (inferInstance : IsClosedImmersion ((Spec.map (CommRingCat.ofHom θ)) ∣_ W))
  exact ringHom_surjective_of_spec_closedImmersion (Localization.awayMap θ r)

end VasiuICM
#print axioms VasiuICM.isPullback_spec_awayMap
#print axioms VasiuICM.awayMap_surjective_of_closedImmersion_restriction

namespace VasiuICM

/-- Canonical affine source replacement is constructed using isoSpec, and
retains the literal ΓSpec coefficient map of the original morphism. -/
theorem away_nativeCoefficientMap_surjective_of_closedRestriction
    {R : Type u} [CommRing R] {X : Scheme.{u}} [IsAffine X]
    (γ : X ⟶ Spec (.of R)) (r : R)
    [IsClosedImmersion (γ ∣_ PrimeSpectrum.basicOpen r)] :
    Function.Surjective (Localization.awayMap
      (((Scheme.ΓSpecIso (.of R)).inv ≫ γ.appTop).hom) r) := by
  let θ : R →+* Γ(X,⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ γ.appTop).hom
  have he : X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom θ) = γ := by
    change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ γ.appTop) = γ
    rw [Spec.map_comp,← Category.assoc,← Scheme.toSpecΓ_naturality,Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv,Category.comp_id]
  have hmap : Spec.map (CommRingCat.ofHom θ) = X.isoSpec.inv ≫ γ := by
    apply (cancel_epi X.isoSpec.hom).mp
    rw [he,Iso.hom_inv_id_assoc]
  letI : IsClosedImmersion
      ((Spec.map (CommRingCat.ofHom θ)) ∣_ PrimeSpectrum.basicOpen r) := by
    rw [hmap,morphismRestrict_comp]
    infer_instance
  exact awayMap_surjective_of_closedImmersion_restriction θ r

/-- Transport the established literal localized-map surjectivity to the
original open coefficient ring through its actual coefficient isomorphism.
Only surjectivity and the exact composite are needed; no algebra is replaced. -/
theorem awayMap_surjective_comp_of_surjective
    {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
    (θ : R →+* B) (σ : B →+* C) (hσ : Function.Surjective σ) (r : R)
    (hθ : Function.Surjective (Localization.awayMap θ r)) :
    Function.Surjective (Localization.awayMap (σ.comp θ) r) := by
  rw [Localization.awayMap_surjective_iff] at hθ ⊢
  intro c
  obtain ⟨b,rfl⟩ := hσ c
  obtain ⟨a,n,ha⟩ := hθ b
  refine ⟨a,n,?_⟩
  simpa only [RingHom.comp_apply,map_mul,map_pow] using! congrArg σ ha

end VasiuICM
#print axioms VasiuICM.away_nativeCoefficientMap_surjective_of_closedRestriction
#print axioms VasiuICM.awayMap_surjective_comp_of_surjective
