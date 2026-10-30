import RequestProject.Vasiu.NativeCyclicComplementaryHigherSections
import RequestProject.Vasiu.NativeCyclicComplementaryInputOverHoms
import RequestProject.Vasiu.NativeWeightedSectionComposition

/-! The original ordered higher labels of the actual two-step quotient are
both the degree-weighted images under its literal composite hom. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*(d*N))) (𝟙 _) A B)

theorem cyclicComplementaryHigherFirst_as_composite_image :
    cyclicComplementaryHigherFirst R0 W d N hd hu A B hb =
      (projectiveCommGroupScheme W).cyclicDegreeImageSecond
        (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.toCommGroupSchemeOver d
        (cyclicComplementaryCompositeHom R0 W d N hd hu A B hb) A :=
  (projectiveCommGroupScheme W).degreeImage_comp_of_section_readback
    (nativeCyclicHigherMarkedFamily W d (d*N) hd hu A B hb).family.toCommGroupSchemeOver
    (projectiveCommGroupScheme (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb))
    (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.toCommGroupSchemeOver
    (nativeCyclicHigherMarkedHom W d (d*N) hd hu A B hb)
    (OriginalMarkedFamily.classifierNativeGroupIso R0
      (cyclicComplementaryMarkedSource W d N hd hu A B hb)).hom.hom.hom
    (cyclicComplementarySecondHom R0 W d N hd hu A B hb) d A
    (cyclicComplementaryNativeSecond R0 W d N hd hu A B hb)
    (cyclicComplementaryNativeSecond_overHom R0 W d N hd hu A B hb)

theorem cyclicComplementaryHigherSecond_as_composite_image :
    cyclicComplementaryHigherSecond R0 W d N hd hu A B hb =
      (projectiveCommGroupScheme W).cyclicDegreeImageSecond
        (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.toCommGroupSchemeOver d
        (cyclicComplementaryCompositeHom R0 W d N hd hu A B hb) B :=
  (projectiveCommGroupScheme W).image_comp_of_weighted_section_readback
    (nativeCyclicHigherMarkedFamily W d (d*N) hd hu A B hb).family.toCommGroupSchemeOver
    (projectiveCommGroupScheme (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb))
    (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.toCommGroupSchemeOver
    (nativeCyclicHigherMarkedHom W d (d*N) hd hu A B hb)
    (OriginalMarkedFamily.classifierNativeGroupIso R0
      (cyclicComplementaryMarkedSource W d N hd hu A B hb)).hom.hom.hom
    (cyclicComplementarySecondHom R0 W d N hd hu A B hb) d B
    (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb)
    (cyclicComplementaryNativeFirst_overHom R0 W d N hd hu A B hb)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryHigherFirst_as_composite_image
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryHigherSecond_as_composite_image
