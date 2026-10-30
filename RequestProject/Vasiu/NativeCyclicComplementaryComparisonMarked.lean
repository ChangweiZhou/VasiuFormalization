import RequestProject.Vasiu.NativeCyclicComplementaryComparisonPointed
import RequestProject.Vasiu.NativeCyclicComplementaryComparisonHigher
import RequestProject.Vasiu.PointedLowerSectionReadback

/-! Actual ordered full-three readbacks of the complementary comparison. -/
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

@[reassoc] theorem cyclicComplementaryComparisonIso_marked_first :
    (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).first.val ≫
      (cyclicComplementaryComparisonIso R0 W d N hd hu A B hb).hom =
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N
        ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (d*d) A)).val := by
  let G := projectiveCommGroupScheme W
  letI : IsProper G.hom := structureMorphism_isProper W
  letI : IsSeparated G.hom := inferInstance
  exact (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.pointed_lowerSection_readback G
    (cyclicComplementaryComparisonIso R0 W d N hd hu A B hb).hom
    (cyclicComplementaryComparisonIso_pointed R0 W d N hd hu A B hb).1
    (cyclicComplementaryComparisonIso_pointed R0 W d N hd hu A B hb).2
    (cyclicComplementaryHigherFirst R0 W d N hd hu A B hb)
    (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).first
    (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (d*d) A) N
    (cyclicComplementaryHigher_lower_first R0 W d N hd hu A B hb)
    (cyclicComplementaryComparisonIso_higher_first R0 W d N hd hu A B hb)

@[reassoc] theorem cyclicComplementaryComparisonIso_marked_second :
    (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).second.val ≫
      (cyclicComplementaryComparisonIso R0 W d N hd hu A B hb).hom =
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N
        ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (d*d) B)).val := by
  let G := projectiveCommGroupScheme W
  letI : IsProper G.hom := structureMorphism_isProper W
  letI : IsSeparated G.hom := inferInstance
  exact (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.pointed_lowerSection_readback G
    (cyclicComplementaryComparisonIso R0 W d N hd hu A B hb).hom
    (cyclicComplementaryComparisonIso_pointed R0 W d N hd hu A B hb).1
    (cyclicComplementaryComparisonIso_pointed R0 W d N hd hu A B hb).2
    (cyclicComplementaryHigherSecond R0 W d N hd hu A B hb)
    (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).second
    (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (d*d) B) N
    (cyclicComplementaryHigher_lower_second R0 W d N hd hu A B hb)
    (cyclicComplementaryComparisonIso_higher_second R0 W d N hd hu A B hb)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryComparisonIso_marked_first
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryComparisonIso_marked_second
