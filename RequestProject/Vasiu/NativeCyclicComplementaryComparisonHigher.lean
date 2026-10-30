import RequestProject.Vasiu.NativeCyclicComplementaryComparisonIso
import RequestProject.Vasiu.NativeCyclicComplementaryHigherImages
import RequestProject.Vasiu.NativeWeightedImageMultiplicationComparison

/-! The ACTUAL complementary comparison preserves original ordered higher
markings after the literal d² index shift. No marking alignment is supplied. -/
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

@[reassoc] theorem cyclicComplementaryComparisonIso_higher_first :
    (cyclicComplementaryHigherFirst R0 W d N hd hu A B hb).val ≫
      (cyclicComplementaryComparisonIso R0 W d N hd hu A B hb).hom =
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (d*d) A).val := by
  rw [cyclicComplementaryHigherFirst_as_composite_image]
  exact (projectiveCommGroupScheme W).degreeImage_multiplication_comparison
    (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.toCommGroupSchemeOver
    (cyclicComplementaryCompositeHom R0 W d N hd hu A B hb)
    (cyclicComplementaryComparisonIso R0 W d N hd hu A B hb).hom d
    (cyclicComplementaryComparisonIso_projection R0 W d N hd hu A B hb) A

@[reassoc] theorem cyclicComplementaryComparisonIso_higher_second :
    (cyclicComplementaryHigherSecond R0 W d N hd hu A B hb).val ≫
      (cyclicComplementaryComparisonIso R0 W d N hd hu A B hb).hom =
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (d*d) B).val := by
  rw [cyclicComplementaryHigherSecond_as_composite_image]
  exact (projectiveCommGroupScheme W).degreeImage_multiplication_comparison
    (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.toCommGroupSchemeOver
    (cyclicComplementaryCompositeHom R0 W d N hd hu A B hb)
    (cyclicComplementaryComparisonIso R0 W d N hd hu A B hb).hom d
    (cyclicComplementaryComparisonIso_projection R0 W d N hd hu A B hb) B

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryComparisonIso_higher_first
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryComparisonIso_higher_second
