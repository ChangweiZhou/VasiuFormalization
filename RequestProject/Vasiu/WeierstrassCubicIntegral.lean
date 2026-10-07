import RequestProject.Vasiu.WeierstrassCubicIrreducible
import Mathlib.AlgebraicGeometry.Properties

/-! # Reducedness and integrality of the actual Weierstrass cubic

Over a domain, the actual homogeneous coordinate quotient is a domain. Its homogeneous
localizations embed into ordinary localizations, so the projective cubic has reduced stalks.
Together with the constructed irreducibility theorem, this gives integrality, including for
singular cubics.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) [IsDomain A]

private theorem projectiveScheme_stalk_isReduced (x : projectiveScheme W) :
    _root_.IsReduced ((projectiveScheme W).presheaf.stalk x) := by
  letI : IsDomain (CoordinateRing W) := coordinateRing_isDomain W
  let S : Submonoid (CoordinateRing W) := x.asHomogeneousIdeal.toIdeal.primeCompl
  letI : _root_.IsReduced (Localization S) := inferInstance
  letI : _root_.IsReduced (HomogeneousLocalization (degree W) S) :=
    _root_.isReduced_of_injective
      (algebraMap (HomogeneousLocalization (degree W) S) (Localization S))
      (HomogeneousLocalization.val_injective (𝒜 := degree W) S)
  let e := Proj.stalkIso (degree W) x
  exact _root_.isReduced_of_injective e.hom.hom e.commRingCatIsoToRingEquiv.injective

/-- The actual projective Weierstrass cubic is reduced over any domain. -/
theorem projectiveScheme_isReduced : AlgebraicGeometry.IsReduced (projectiveScheme W) := by
  letI : ∀ x : projectiveScheme W,
      _root_.IsReduced ((projectiveScheme W).presheaf.stalk x) :=
    projectiveScheme_stalk_isReduced W
  exact AlgebraicGeometry.isReduced_of_isReduced_stalk (projectiveScheme W)

/-- The actual projective Weierstrass cubic is integral over any domain. -/
theorem projectiveScheme_isIntegral : AlgebraicGeometry.IsIntegral (projectiveScheme W) := by
  letI : AlgebraicGeometry.IsReduced (projectiveScheme W) := projectiveScheme_isReduced W
  letI : IrreducibleSpace (projectiveScheme W) := projectiveScheme_irreducible W
  exact AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced (projectiveScheme W)

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.projectiveScheme_isReduced
#print axioms VasiuICM.WeierstrassCubic.projectiveScheme_isIntegral
