import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhood
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Functor.EpiMono

/-! # The actual local ring map of the origin-preserving isomorphism

The constructed geometric lift is an open immersion, by cancellation
against the target parameter-chart inclusion. Full faithfulness of Spec
therefore turns it into a ring epimorphism. Its augmentation compatibility
is the already proved geometric origin compatibility under the same
contravariant equivalence.

Source-only: this new module has not yet been compiler-checked.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory

universe u
variable {A : Type u} [CommRing A] (W W' : WeierstrassCurve A)

/-- The original geometric lift determines this actual ring map. -/
def originNeighborhoodMapRingHom (s : OriginParameterRing W)
    (g : Spec (CommRingCat.of (OriginNeighborhoodRing W s)) ⟶
      Spec (CommRingCat.of (OriginParameterRing W'))) :
    OriginParameterRing W' →+* OriginNeighborhoodRing W s :=
  (Spec.preimage g).hom

@[simp] theorem originNeighborhoodMapRingHom_spec (s : OriginParameterRing W)
    (g : Spec (CommRingCat.of (OriginNeighborhoodRing W s)) ⟶
      Spec (CommRingCat.of (OriginParameterRing W'))) :
    Spec.map (CommRingCat.ofHom (originNeighborhoodMapRingHom W W' s g)) = g :=
  Spec.map_preimage g

/-- The restricted map is itself an open immersion. -/
theorem originNeighborhoodMap_isOpenImmersion
    (e : projectiveScheme W ≅ projectiveScheme W') (s : OriginParameterRing W)
    (g : Spec (CommRingCat.of (OriginNeighborhoodRing W s)) ⟶
      Spec (CommRingCat.of (OriginParameterRing W')))
    (hg : g ≫ originParameterInclusion W' = originNeighborhoodInclusion W s ≫ e.hom) :
    IsOpenImmersion g := by
  haveI : IsOpenImmersion (g ≫ originParameterInclusion W') := by
    rw [hg]
    infer_instance
  exact IsOpenImmersion.of_comp g (originParameterInclusion W')

/-- Since the actual geometric lift is mono, its Spec ring map is epi. -/
theorem originNeighborhoodMapRingHom_epi
    (e : projectiveScheme W ≅ projectiveScheme W') (s : OriginParameterRing W)
    (g : Spec (CommRingCat.of (OriginNeighborhoodRing W s)) ⟶
      Spec (CommRingCat.of (OriginParameterRing W')))
    (hg : g ≫ originParameterInclusion W' = originNeighborhoodInclusion W s ≫ e.hom) :
    Epi (CommRingCat.ofHom (originNeighborhoodMapRingHom W W' s g)) := by
  change Epi (Spec.preimage g)
  haveI : IsOpenImmersion g := originNeighborhoodMap_isOpenImmersion W W' e s g hg
  have hmono : Mono (Scheme.Spec.map (Spec.preimage g).op) := by
    change Mono (Spec.map (Spec.preimage g))
    rw [Spec.map_preimage]
    infer_instance
  haveI : Mono (Spec.preimage g).op := Scheme.Spec.mono_of_mono_map hmono
  exact unop_epi_of_mono (Spec.preimage g).op

/-- The ring map commutes with the actual augmentations because the geometric
map commutes with the actual origin sections. -/
theorem originNeighborhoodMapRingHom_augmentation
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W')
    (s : OriginParameterRing W) (hs : IsUnit (originParameterAugmentation W s))
    (g : Spec (CommRingCat.of (OriginNeighborhoodRing W s)) ⟶
      Spec (CommRingCat.of (OriginParameterRing W')))
    (hg : g ≫ originParameterInclusion W' = originNeighborhoodInclusion W s ≫ e.hom) :
    (originNeighborhoodAugmentation W s hs).comp
        (originNeighborhoodMapRingHom W W' s g) = originParameterAugmentation W' := by
  have h := congrArg
    (fun φ : Spec (CommRingCat.of A) ⟶
        Spec (CommRingCat.of (OriginParameterRing W')) => Spec.preimage φ)
    (originNeighborhoodMap_origin W W' e hO s hs g hg)
  simp only [Spec.preimage_comp, originNeighborhoodOrigin, originParameterOrigin,
    Spec.preimage_map] at h
  exact congrArg
    (fun φ : CommRingCat.of (OriginParameterRing W') ⟶ CommRingCat.of A => φ.hom) h

/-- An arbitrary actual origin-preserving projective isomorphism supplies an
augmentation-compatible ring epimorphism on an actual principal origin neighbourhood. -/
theorem exists_originNeighborhoodRingHom_of_originPreservingIso
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W') :
    ∃ s : OriginParameterRing W, originParameterAugmentation W s = 1 ∧
      ∃ f : OriginParameterRing W' →+* OriginNeighborhoodRing W s,
        (Spec.map (CommRingCat.ofHom f) ≫ originParameterInclusion W' =
          originNeighborhoodInclusion W s ≫ e.hom) ∧
        Epi (CommRingCat.ofHom f) ∧
        ∀ hs : IsUnit (originParameterAugmentation W s),
          (originNeighborhoodAugmentation W s hs).comp f = originParameterAugmentation W' := by
  obtain ⟨s, hs, g, hg⟩ := exists_originNeighborhoodMap_of_originPreservingIso W W' e hO
  refine ⟨s, hs, originNeighborhoodMapRingHom W W' s g, ?_,
    originNeighborhoodMapRingHom_epi W W' e s g hg, ?_⟩
  · rw [originNeighborhoodMapRingHom_spec]
    exact hg
  · intro hs'
    exact originNeighborhoodMapRingHom_augmentation W W' e hO s hs' g hg

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.originNeighborhoodMap_isOpenImmersion
#print axioms VasiuICM.WeierstrassCubic.originNeighborhoodMapRingHom_epi
#print axioms VasiuICM.WeierstrassCubic.originNeighborhoodMapRingHom_augmentation
#print axioms VasiuICM.WeierstrassCubic.exists_originNeighborhoodRingHom_of_originPreservingIso
