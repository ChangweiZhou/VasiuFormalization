import RequestProject.Vasiu.NativeCyclicComplementaryComparisonPointed
import RequestProject.Vasiu.OriginalPointedGroupObjectIso

/-! The same produced complementary comparison as an actual native group iso. -/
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

def cyclicComplementaryComparisonGroupIso :
    Grp.mk (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.toCommGroupSchemeOver.overObj ≅
      Grp.mk (projectiveCommGroupScheme W).overObj := by
  letI : IsProper (projectiveCommGroupScheme W).hom := structureMorphism_isProper W
  letI : IsSeparated (projectiveCommGroupScheme W).hom := inferInstance
  exact (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.pointedGroupObjectIso
    (projectiveCommGroupScheme W)
    (cyclicComplementaryComparisonIso R0 W d N hd hu A B hb)
    (cyclicComplementaryComparisonIso_pointed R0 W d N hd hu A B hb).1
    (cyclicComplementaryComparisonIso_pointed R0 W d N hd hu A B hb).2

theorem cyclicComplementaryComparisonGroupIso_hom_left :
    (cyclicComplementaryComparisonGroupIso R0 W d N hd hu A B hb).hom.hom.hom.left =
      (cyclicComplementaryComparisonIso R0 W d N hd hu A B hb).hom := by
  letI : IsProper (projectiveCommGroupScheme W).hom := structureMorphism_isProper W
  letI : IsSeparated (projectiveCommGroupScheme W).hom := inferInstance
  exact AbelianSchemeCore.pointedGroupObjectIso_hom_left _ _ _ _ _

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryComparisonGroupIso
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryComparisonGroupIso_hom_left
