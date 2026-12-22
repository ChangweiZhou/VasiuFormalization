import RequestProject.Vasiu.WeierstrassCubicTangentNeighborhood
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-! # The actual tangent/secant intersection

The accepted overlap is the localization of the affine-pair ring at the product
of the secant difference and the tangent denominator. This file proves its
universal property, first as a pushout of rings and then as the pullback of the
two actual open immersions into the original cubic's relative square.

All statements hold over arbitrary commutative rings. No coverage or global
addition law is asserted.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits

universe u

/-- Inverting a product is the pushout of the two individual localizations. -/
private theorem awayProduct_isPushout {R : Type u} [CommRing R] (x y : R) :
    IsPushout
      (CommRingCat.ofHom (algebraMap R (Localization.Away x)))
      (CommRingCat.ofHom (algebraMap R (Localization.Away y)))
      (CommRingCat.ofHom
        (IsLocalization.Away.awayToAwayRight
          (S := Localization.Away x) (P := Localization.Away (x * y)) x y))
      (CommRingCat.ofHom
        (IsLocalization.Away.awayToAwayLeft
          (S := Localization.Away y) (P := Localization.Away (x * y)) y x)) := by
  let f : CommRingCat.of R ⟶ CommRingCat.of (Localization.Away x) :=
    CommRingCat.ofHom (algebraMap R (Localization.Away x))
  let g : CommRingCat.of R ⟶ CommRingCat.of (Localization.Away y) :=
    CommRingCat.ofHom (algebraMap R (Localization.Away y))
  let ix : CommRingCat.of (Localization.Away x) ⟶
      CommRingCat.of (Localization.Away (x * y)) :=
    CommRingCat.ofHom (IsLocalization.Away.awayToAwayRight
      (S := Localization.Away x) (P := Localization.Away (x * y)) x y)
  let iy : CommRingCat.of (Localization.Away y) ⟶
      CommRingCat.of (Localization.Away (x * y)) :=
    CommRingCat.ofHom (IsLocalization.Away.awayToAwayLeft
      (S := Localization.Away y) (P := Localization.Away (x * y)) y x)
  change IsPushout f g ix iy
  have hw : f ≫ ix = g ≫ iy := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change IsLocalization.Away.awayToAwayRight
        (S := Localization.Away x) (P := Localization.Away (x * y)) x y
          (algebraMap R (Localization.Away x) r) =
      IsLocalization.Away.awayToAwayLeft
        (S := Localization.Away y) (P := Localization.Away (x * y)) y x
          (algebraMap R (Localization.Away y) r)
    rw [IsLocalization.Away.awayToAwayRight_eq, IsLocalization.Away.awayToAwayLeft_eq]
  refine { w := hw, isColimit' := ⟨?_⟩ }
  apply PushoutCocone.isColimitAux'
  intro s
  let k : R →+* s.pt := s.inl.hom.comp (algebraMap R (Localization.Away x))
  have hk (r : R) : k r = s.inr.hom (algebraMap R (Localization.Away y) r) := by
    exact congrArg (fun q : CommRingCat.of R ⟶ s.pt => q.hom r) s.condition
  have hx : IsUnit (k x) :=
    IsUnit.map s.inl.hom
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away x) x)
  have hy : IsUnit (k y) := by
    rw [hk]
    exact IsUnit.map s.inr.hom
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away y) y)
  have hxy : IsUnit (k (x * y)) := by
    rw [map_mul]
    exact hx.mul hy
  let l : Localization.Away (x * y) →+* s.pt :=
    IsLocalization.Away.lift (x * y) hxy
  have hl (r : R) : l (algebraMap R (Localization.Away (x * y)) r) = k r :=
    IsLocalization.Away.lift_eq (x * y) hxy r
  refine ⟨CommRingCat.ofHom l, ?_, ?_, ?_⟩
  · apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers x)
    apply RingHom.ext
    intro r
    change l (IsLocalization.Away.awayToAwayRight
        (S := Localization.Away x) (P := Localization.Away (x * y)) x y
          (algebraMap R (Localization.Away x) r)) =
      s.inl.hom (algebraMap R (Localization.Away x) r)
    simpa only [IsLocalization.Away.awayToAwayRight_eq] using! hl r
  · apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers y)
    apply RingHom.ext
    intro r
    change l (IsLocalization.Away.awayToAwayLeft
        (S := Localization.Away y) (P := Localization.Away (x * y)) y x
          (algebraMap R (Localization.Away y) r)) =
      s.inr.hom (algebraMap R (Localization.Away y) r)
    rw [IsLocalization.Away.awayToAwayLeft_eq, hl, hk]
  · intro m hm₁ _
    apply CommRingCat.hom_ext
    change (m.hom : Localization.Away (x * y) →+* s.pt) = l
    apply IsLocalization.ringHom_ext (S := Localization.Away (x * y))
      (Submonoid.powers (x * y))
    apply RingHom.ext
    intro r
    change m.hom (algebraMap R (Localization.Away (x * y)) r) =
      l (algebraMap R (Localization.Away (x * y)) r)
    rw [hl]
    have hm₁' := congrArg
      (fun q : CommRingCat.of (Localization.Away x) ⟶ s.pt =>
        q.hom (algebraMap R (Localization.Away x) r)) hm₁
    change m.hom (IsLocalization.Away.awayToAwayRight
        (S := Localization.Away x) (P := Localization.Away (x * y)) x y
          (algebraMap R (Localization.Away x) r)) = k r at hm₁'
    simpa only [IsLocalization.Away.awayToAwayRight_eq] using! hm₁'

variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The accepted restriction maps form an actual categorical pushout of rings. -/
theorem tangentSecantOverlap_isPushout :
    IsPushout
      (CommRingCat.ofHom (algebraMap (SecantPairRing W) (SecantRing W)))
      (CommRingCat.ofHom (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)))
      (CommRingCat.ofHom (tangentSecantOverlapFromSecant W))
      (CommRingCat.ofHom (tangentSecantOverlapFromTangent W)) := by
  exact awayProduct_isPushout (secantDifference W) (tangentDenominator W)

/-- The accepted overlap is the intersection inside the actual affine-pair spectrum. -/
theorem tangentSecantOverlap_isPullback_affine :
    IsPullback (tangentSecantOverlapToSecant W) (tangentSecantOverlapToTangent W)
      (Spec.map (CommRingCat.ofHom (algebraMap (SecantPairRing W) (SecantRing W))))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)))) := by
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (tangentSecantOverlap_isPushout W)

/- The old chart inclusions use private names. This private definition repeats
only their common inclusion, with the same body and canonical instances. -/
private def intersectionAffinePairInclusion :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W)))) ⟶
      pullback (structureMorphism W) (structureMorphism W) :=
  pullback.map _ _ _ _ (affineChartInclusion W) (affineChartInclusion W)
    (𝟙 (Spec (CommRingCat.of A)))
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)

private instance intersectionAffinePairInclusion_isOpenImmersion :
    IsOpenImmersion (intersectionAffinePairInclusion W) := by
  dsimp only [intersectionAffinePairInclusion]
  infer_instance

private def intersectionAffineSquareInclusion :
    Spec (CommRingCat.of (SecantPairRing W)) ⟶
      pullback (structureMorphism W) (structureMorphism W) :=
  (pullbackSpecIso A (AffineCoordinateRing W) (AffineCoordinateRing W)).inv ≫
    intersectionAffinePairInclusion W

private instance intersectionAffineSquareInclusion_isOpenImmersion :
    IsOpenImmersion (intersectionAffineSquareInclusion W) := by
  dsimp only [intersectionAffineSquareInclusion]
  infer_instance

/-- The overlap is the categorical intersection of the two actual open immersions
into the original projective cubic's relative square. -/
theorem tangentSecantOverlap_isPullback :
    IsPullback (tangentSecantOverlapToSecant W) (tangentSecantOverlapToTangent W)
      (secantOpenInclusion W) (tangentNeighborhoodOpenInclusion W) := by
  have h := tangentSecantOverlap_isPullback_affine W
  change IsPullback (tangentSecantOverlapToSecant W) (tangentSecantOverlapToTangent W)
    (Spec.map (CommRingCat.ofHom (algebraMap (SecantPairRing W) (SecantRing W))) ≫
      intersectionAffineSquareInclusion W)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W))) ≫
        intersectionAffineSquareInclusion W)
  exact IsPullback.of_isLimit
    (PullbackCone.isLimitOfCompMono _ _ (intersectionAffineSquareInclusion W) h.cone h.isLimit)

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlap_isPushout
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlap_isPullback_affine
#print axioms VasiuICM.WeierstrassCubic.tangentSecantOverlap_isPullback
