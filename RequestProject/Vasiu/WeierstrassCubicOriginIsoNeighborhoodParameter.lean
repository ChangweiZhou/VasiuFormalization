import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodRing
import RequestProject.Vasiu.WeierstrassCubicOriginNeighborhoodIdeal
import RequestProject.Vasiu.SplitAugmentationKernel

/-! # The original local parameters differ by an actual unit

The local ring epimorphism constructed from the arbitrary original
projective isomorphism carries the target origin ideal onto the source
origin ideal. Both ideals have their already proved regular parameter
generators. Cancellation therefore produces a unit relating the parameters.
Neither a ring equivalence nor a parameter comparison is assumed.

Source-only: this new module has not yet been compiler-checked.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W W' : WeierstrassCurve A)

/-- Augmentation compatibility and the actual local epimorphism identify
the two original principal origin ideals. -/
theorem originNeighborhood_parameter_span_of_augmented_epi
    (s : OriginParameterRing W) (hs : IsUnit (originParameterAugmentation W s))
    (f : OriginParameterRing W' →+* OriginNeighborhoodRing W s)
    [Epi (CommRingCat.ofHom f)]
    (hf : (originNeighborhoodAugmentation W s hs).comp f = originParameterAugmentation W') :
    Ideal.span ({f (originParameterU W')} : Set (OriginNeighborhoodRing W s)) =
      Ideal.span ({originNeighborhoodParameter W s} : Set (OriginNeighborhoodRing W s)) := by
  let r : A →+* OriginParameterRing W' :=
    (originParameterMap W').comp ((algebraMap A (YAffineRing W') : A →+* YAffineRing W'))
  have hr : (originParameterAugmentation W').comp r = RingHom.id A := by
    apply RingHom.ext
    intro a
    exact originParameterAugmentation_base W' a
  have hker := ker_eq_map_ker_of_split_augmentation_epi
    (originParameterAugmentation W') (originNeighborhoodAugmentation W s hs) r f hr hf
  rw [originNeighborhoodAugmentation_ker W s hs, originParameterAugmentation_ker W',
    Ideal.map_span, Set.image_singleton] at hker
  exact hker.symm

/-- The target's actual parameter pulls back to a unit times the source's
actual regular parameter. -/
theorem originNeighborhood_parameter_unit_of_augmented_epi
    (s : OriginParameterRing W) (hs : IsUnit (originParameterAugmentation W s))
    (f : OriginParameterRing W' →+* OriginNeighborhoodRing W s)
    [Epi (CommRingCat.ofHom f)]
    (hf : (originNeighborhoodAugmentation W s hs).comp f = originParameterAugmentation W') :
    ∃ a : (OriginNeighborhoodRing W s)ˣ,
      f (originParameterU W') = originNeighborhoodParameter W s * a := by
  apply exists_unit_mul_of_regular_span_eq (originNeighborhoodParameter_isRegular W s)
  exact originNeighborhood_parameter_span_of_augmented_epi W W' s hs f hf

/-- The comparison applies directly to the geometrically constructed lift. -/
theorem originNeighborhoodMapRingHom_parameter_unit
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W')
    (s : OriginParameterRing W) (hs : IsUnit (originParameterAugmentation W s))
    (g : Spec (CommRingCat.of (OriginNeighborhoodRing W s)) ⟶
      Spec (CommRingCat.of (OriginParameterRing W')))
    (hg : g ≫ originParameterInclusion W' = originNeighborhoodInclusion W s ≫ e.hom) :
    ∃ a : (OriginNeighborhoodRing W s)ˣ,
      originNeighborhoodMapRingHom W W' s g (originParameterU W') =
        originNeighborhoodParameter W s * a := by
  letI := originNeighborhoodMapRingHom_epi W W' e s g hg
  exact originNeighborhood_parameter_unit_of_augmented_epi W W' s hs
    (originNeighborhoodMapRingHom W W' s g)
    (originNeighborhoodMapRingHom_augmentation W W' e hO s hs g hg)

/-- An arbitrary actual origin-preserving projective isomorphism produces
an actual neighbourhood, an actual augmented ring map, and the unit
relating its pullback parameter to the original source parameter. -/
theorem exists_originNeighborhoodRingHom_parameter_unit_of_originPreservingIso
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W') :
    ∃ s : OriginParameterRing W, originParameterAugmentation W s = 1 ∧
      ∃ f : OriginParameterRing W' →+* OriginNeighborhoodRing W s,
        (Spec.map (CommRingCat.ofHom f) ≫ originParameterInclusion W' =
          originNeighborhoodInclusion W s ≫ e.hom) ∧
        Epi (CommRingCat.ofHom f) ∧
        (∀ hs : IsUnit (originParameterAugmentation W s),
          (originNeighborhoodAugmentation W s hs).comp f = originParameterAugmentation W') ∧
        ∃ a : (OriginNeighborhoodRing W s)ˣ,
          f (originParameterU W') = originNeighborhoodParameter W s * a := by
  obtain ⟨s, hs, f, hgeom, hepi, haug⟩ :=
    exists_originNeighborhoodRingHom_of_originPreservingIso W W' e hO
  letI := hepi
  have hs' : IsUnit (originParameterAugmentation W s) := by
    rw [hs]
    exact isUnit_one
  exact ⟨s, hs, f, hgeom, hepi, haug,
    originNeighborhood_parameter_unit_of_augmented_epi W W' s hs' f (haug hs')⟩

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.originNeighborhood_parameter_span_of_augmented_epi
#print axioms VasiuICM.WeierstrassCubic.originNeighborhood_parameter_unit_of_augmented_epi
#print axioms VasiuICM.WeierstrassCubic.originNeighborhoodMapRingHom_parameter_unit
#print axioms VasiuICM.WeierstrassCubic.exists_originNeighborhoodRingHom_parameter_unit_of_originPreservingIso
