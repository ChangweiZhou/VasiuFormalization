import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodAffine
import RequestProject.Vasiu.WeierstrassCubicOriginNeighborhoodGeometry
import RequestProject.Vasiu.WeierstrassCubicOriginSectionComparison

/-! # An actual origin neighbourhood for an arbitrary origin-preserving isomorphism

Pull back the target's constructed parameter neighbourhood along the given
projective isomorphism. Origin preservation puts the entire original origin
section in that open. The generic affine lemma then supplies one source
principal neighbourhood whose denominator augments to one. Open-immersion
lifting constructs its map into the target parameter neighbourhood.

Compatibility with the actual origin augmentations follows by cancelling
the target open immersion. No preservation of pole bounds is assumed.

Source-only: this new module has not yet been compiler-checked.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W W' : WeierstrassCurve A)

/-- The constructed augmentation is onto over every commutative base ring. -/
theorem originParameterAugmentation_surjective :
    Function.Surjective (originParameterAugmentation W) := by
  intro a
  exact ⟨originParameterMap W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a),
    originParameterAugmentation_base W a⟩

/-- The open on the source parameter chart that maps into the target parameter chart. -/
def originIsoNeighborhoodOpen (e : projectiveScheme W ≅ projectiveScheme W') :
    TopologicalSpace.Opens (PrimeSpectrum (OriginParameterRing W)) :=
  (originParameterInclusion W ≫ e.hom) ⁻¹ᵁ (originParameterInclusion W').opensRange

/-- Origin preservation puts the whole augmented section in the pulled-back open. -/
theorem originIsoNeighborhoodOpen_contains_origin
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W') :
    Set.range (PrimeSpectrum.comap (originParameterAugmentation W)) ⊆
      (originIsoNeighborhoodOpen W W' e : Set (PrimeSpectrum (OriginParameterRing W))) := by
  have hzero : zeroSection W ≫ e.hom = zeroSection W' := by
    rw [← yOriginSection_eq_zeroSection W, ← yOriginSection_eq_zeroSection W']
    exact hO
  have hsection :
      originParameterOrigin W ≫ (originParameterInclusion W ≫ e.hom) =
        originParameterOrigin W' ≫ originParameterInclusion W' := by
    rw [← Category.assoc, originParameterOrigin_inclusion, hzero,
      originParameterOrigin_inclusion]
  rintro _ ⟨a, rfl⟩
  change (originParameterInclusion W ≫ e.hom) (originParameterOrigin W a) ∈
    (originParameterInclusion W').opensRange
  apply Scheme.Hom.mem_opensRange.mpr
  refine ⟨originParameterOrigin W' a, ?_⟩
  simpa only [Scheme.Hom.comp_apply] using!
    (congrArg (fun f : Spec (CommRingCat.of A) ⟶ projectiveScheme W' => f a)
      hsection).symm

/-- Shrinking the actual source parameter chart yields a map into the actual
target parameter chart, with denominator equal to one on the entire origin. -/
theorem exists_originNeighborhoodMap_of_originPreservingIso
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W') :
    ∃ s : OriginParameterRing W, originParameterAugmentation W s = 1 ∧
      ∃ g : Spec (CommRingCat.of (OriginNeighborhoodRing W s)) ⟶
          Spec (CommRingCat.of (OriginParameterRing W')),
        g ≫ originParameterInclusion W' = originNeighborhoodInclusion W s ≫ e.hom := by
  obtain ⟨s, hs, hsU⟩ := exists_augmentation_eq_one_basicOpen_subset
    (originParameterAugmentation W) (originParameterAugmentation_surjective W)
    (originIsoNeighborhoodOpen W W' e)
    (originIsoNeighborhoodOpen_contains_origin W W' e hO)
  have hrange : Set.range (originNeighborhoodInclusion W s ≫ e.hom) ⊆
      Set.range (originParameterInclusion W') := by
    rintro _ ⟨x, rfl⟩
    apply Scheme.Hom.mem_opensRange.mp
    have hx : PrimeSpectrum.comap
        (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s)) x ∈
          PrimeSpectrum.basicOpen s := by
      change PrimeSpectrum.comap
        (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s)) x ∈
          (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (OriginParameterRing W)))
      rw [← PrimeSpectrum.localization_away_comap_range (OriginNeighborhoodRing W s) s]
      exact ⟨x, rfl⟩
    exact hsU hx
  refine ⟨s, hs, IsOpenImmersion.lift (originParameterInclusion W')
    (originNeighborhoodInclusion W s ≫ e.hom) hrange, ?_⟩
  exact IsOpenImmersion.lift_fac _ _ _

/-- Every such geometric lift preserves the actual augmented origin. This is
forced by its factorization through the target open immersion. -/
@[reassoc] theorem originNeighborhoodMap_origin
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W')
    (s : OriginParameterRing W) (hs : IsUnit (originParameterAugmentation W s))
    (g : Spec (CommRingCat.of (OriginNeighborhoodRing W s)) ⟶
      Spec (CommRingCat.of (OriginParameterRing W')))
    (hg : g ≫ originParameterInclusion W' = originNeighborhoodInclusion W s ≫ e.hom) :
    originNeighborhoodOrigin W s hs ≫ g = originParameterOrigin W' := by
  apply (cancel_mono (originParameterInclusion W')).mp
  rw [Category.assoc, hg, ← Category.assoc, originNeighborhoodOrigin_inclusion,
    originParameterOrigin_inclusion, ← yOriginSection_eq_zeroSection W,
    ← yOriginSection_eq_zeroSection W']
  exact hO

/-- The arbitrary original isomorphism produces both the local geometric map
and its augmentation compatibility, with no pole-preservation hypothesis. -/
theorem exists_originNeighborhoodMap_and_origin_of_originPreservingIso
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W') :
    ∃ s : OriginParameterRing W, originParameterAugmentation W s = 1 ∧
      ∃ g : Spec (CommRingCat.of (OriginNeighborhoodRing W s)) ⟶
          Spec (CommRingCat.of (OriginParameterRing W')),
        (g ≫ originParameterInclusion W' = originNeighborhoodInclusion W s ≫ e.hom) ∧
          ∀ hs : IsUnit (originParameterAugmentation W s),
            originNeighborhoodOrigin W s hs ≫ g = originParameterOrigin W' := by
  obtain ⟨s, hs, g, hg⟩ := exists_originNeighborhoodMap_of_originPreservingIso W W' e hO
  exact ⟨s, hs, g, hg, fun hs' => originNeighborhoodMap_origin W W' e hO s hs' g hg⟩

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.exists_originNeighborhoodMap_of_originPreservingIso
#print axioms VasiuICM.WeierstrassCubic.originNeighborhoodMap_origin
#print axioms VasiuICM.WeierstrassCubic.exists_originNeighborhoodMap_and_origin_of_originPreservingIso
