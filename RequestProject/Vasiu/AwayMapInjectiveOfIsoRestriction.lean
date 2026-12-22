import RequestProject.Vasiu.AwayMapSurjectiveOfClosedRestriction
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
/-- No coordinate-ring identification is suppressed: actual Spec isomorphism gives ring injectivity through the two canonical ΓSpec isomorphisms. -/
lemma ringHom_injective_of_spec_isIso
    {R B : Type u} [CommRing R] [CommRing B] (θ : R →+* B)
    [IsIso (Spec.map (CommRingCat.ofHom θ))] : Function.Injective θ := by
  have hs := (ConcreteCategory.bijective_of_isIso
    (Spec.map (CommRingCat.ofHom θ)).appTop).1
  have hn : (Scheme.ΓSpecIso (.of R)).inv ≫
      (Spec.map (CommRingCat.ofHom θ)).appTop ≫ (Scheme.ΓSpecIso (.of B)).hom =
      CommRingCat.ofHom θ := by
    rw [← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,Category.assoc,
      Iso.inv_hom_id,Category.comp_id]
  have hsurj : Function.Injective ((Scheme.ΓSpecIso (.of R)).inv ≫
      (Spec.map (CommRingCat.ofHom θ)).appTop ≫ (Scheme.ΓSpecIso (.of B)).hom) :=
    by
      have hR := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).1
      have hB := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of B)).hom).1
      simpa only [CommRingCat.hom_comp,RingHom.coe_comp] using! hB.comp (hs.comp hR)
  simpa only [hn] using! hsurj

/-- The actual restricted Spec morphism, not a supplied localization-map
hypothesis, forces injectivity of the literal Localization.awayMap. -/
theorem awayMap_injective_of_isIso_restriction
    {R B : Type u} [CommRing R] [CommRing B] (θ : R →+* B) (r : R)
    [IsIso ((Spec.map (CommRingCat.ofHom θ)) ∣_ PrimeSpectrum.basicOpen r)] :
    Function.Injective (Localization.awayMap θ r) := by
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
  letI : IsIso (Spec.map (CommRingCat.ofHom (Localization.awayMap θ r))) :=
    Htop.isIso_fst_of_isIso
  exact ringHom_injective_of_spec_isIso (Localization.awayMap θ r)

/-- Canonical affine source replacement is constructed using isoSpec, and
retains the literal ΓSpec coefficient map of the original morphism. -/
theorem away_nativeCoefficientMap_injective_of_isoRestriction
    {R : Type u} [CommRing R] {X : Scheme.{u}} [IsAffine X]
    (γ : X ⟶ Spec (.of R)) (r : R)
    [IsIso (γ ∣_ PrimeSpectrum.basicOpen r)] :
    Function.Injective (Localization.awayMap
      (((Scheme.ΓSpecIso (.of R)).inv ≫ γ.appTop).hom) r) := by
  let θ : R →+* Γ(X,⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ γ.appTop).hom
  have he : X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom θ) = γ := by
    change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ γ.appTop) = γ
    rw [Spec.map_comp,← Category.assoc,← Scheme.toSpecΓ_naturality,Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv,Category.comp_id]
  have hmap : Spec.map (CommRingCat.ofHom θ) = X.isoSpec.inv ≫ γ := by
    apply (cancel_epi X.isoSpec.hom).mp
    rw [he,Iso.hom_inv_id_assoc]
  letI : IsIso
      ((Spec.map (CommRingCat.ofHom θ)) ∣_ PrimeSpectrum.basicOpen r) := by
    rw [hmap,morphismRestrict_comp]
    infer_instance
  exact awayMap_injective_of_isIso_restriction θ r


/-- A regular element detects the kernel through its literal localization. -/
theorem ringHom_injective_of_awayMap_injective
    {R B : Type u} [CommRing R] [CommRing B] (f : R →+* B) (r : R)
    (hr : r ∈ nonZeroDivisors R)
    (hf : Function.Injective (Localization.awayMap f r)) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨n,hn⟩ := Localization.awayMap_injective_iff.mp hf a ha
  exact (mem_nonZeroDivisors_iff.mp (pow_mem hr n)).1 a hn

end VasiuICM
#print axioms VasiuICM.away_nativeCoefficientMap_injective_of_isoRestriction
#print axioms VasiuICM.ringHom_injective_of_awayMap_injective
