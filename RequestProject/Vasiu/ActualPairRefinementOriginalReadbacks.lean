import RequestProject.Vasiu.ActualPairRefinementOriginalMaps
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve TwoPatchGroupReflection
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {s₀ s₁ : actualStageRing R i} {U : Scheme} {A : AbelianSchemeCore U}
  {u₀ : Spec (.of (actualLocalizedFullRing R i s₀)) ⟶ U}
  {u₁ : Spec (.of (actualLocalizedFullRing R i s₁)) ⟶ U}
  {u : Spec (.of (actualLocalizedFullRing R i (s₀*s₁))) ⟶ U}
  (h₀ : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s₀ s₁)) ≫ u₀ = u)
  (h₁ : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s₀ s₁)) ≫ u₁ = u)
  (M₀ : ActualLocalizedAbelianModel R i s₀ (A.baseChange u₀))
  (M₁ : ActualLocalizedAbelianModel R i s₁ (A.baseChange u₁))

namespace ActualPairRefinement
variable {M₀ M₁} (P : ActualPairRefinement
  (R := R) (i := i) (s₀ := s₀) (s₁ := s₁)
  (A₀ := A.baseChange u₀) (A₁ := A.baseChange u₁) M₀ M₁)

def leftOriginalReadback
    (hleft : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s₀ s₁)) ≫ u₀ = u) :
    Readback (A.baseChange u).toCommGroupSchemeOver P.leftModel.toCommGroupSchemeOver
      P.fullMap (P.leftOriginalMap hleft) :=
  Readback.targetLiftOfEq (canonicalLocalizedNormalizedReadback R i (s₀*s₁) P.common.stage
      P.common.firstProductModel (A.baseChange u) (P.common.firstOriginalProductMap hleft)
      (P.common.firstOriginalProductReadback hleft))
    P.fullMap P.baseMap
    (actualLocalizedFullToRefined_projection R i (s₀*s₁) P.common.stage P.identityIndex P.later).symm

theorem leftOriginal_cartesian
    (hleft : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s₀ s₁)) ≫ u₀ = u) :
    IsPullback (P.leftOriginalMap hleft) (A.baseChange u).hom P.leftModel.hom P.fullMap :=
  Readback.targetLiftOfEq_isPullback (canonicalLocalizedNormalizedReadback R i (s₀*s₁) P.common.stage
      P.common.firstProductModel (A.baseChange u) (P.common.firstOriginalProductMap hleft)
      (P.common.firstOriginalProductReadback hleft))
    P.fullMap P.baseMap
    (actualLocalizedFullToRefined_projection R i (s₀*s₁) P.common.stage P.identityIndex P.later).symm
    (canonicalLocalizedNormalizedReadback_cartesian R i (s₀*s₁) P.common.stage
      P.common.firstProductModel (A.baseChange u) (P.common.firstOriginalProductMap hleft)
      (P.common.firstOriginalProductReadback hleft) (P.common.firstOriginalProduct_isPullback hleft))

def rightOriginalReadback
    (hright : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s₀ s₁)) ≫ u₁ = u) :
    Readback (A.baseChange u).toCommGroupSchemeOver P.rightModel.toCommGroupSchemeOver
      P.fullMap (P.rightOriginalMap hright) :=
  Readback.targetLiftOfEq (canonicalLocalizedNormalizedReadback R i (s₀*s₁) P.common.stage
      P.common.secondProductModel (A.baseChange u) (P.common.secondOriginalProductMap hright)
      (P.common.secondOriginalProductReadback hright))
    P.fullMap P.baseMap
    (actualLocalizedFullToRefined_projection R i (s₀*s₁) P.common.stage P.identityIndex P.later).symm

theorem rightOriginal_cartesian
    (hright : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s₀ s₁)) ≫ u₁ = u) :
    IsPullback (P.rightOriginalMap hright) (A.baseChange u).hom P.rightModel.hom P.fullMap :=
  Readback.targetLiftOfEq_isPullback (canonicalLocalizedNormalizedReadback R i (s₀*s₁) P.common.stage
      P.common.secondProductModel (A.baseChange u) (P.common.secondOriginalProductMap hright)
      (P.common.secondOriginalProductReadback hright))
    P.fullMap P.baseMap
    (actualLocalizedFullToRefined_projection R i (s₀*s₁) P.common.stage P.identityIndex P.later).symm
    (canonicalLocalizedNormalizedReadback_cartesian R i (s₀*s₁) P.common.stage
      P.common.secondProductModel (A.baseChange u) (P.common.secondOriginalProductMap hright)
      (P.common.secondOriginalProductReadback hright) (P.common.secondOriginalProduct_isPullback hright))

end ActualPairRefinement
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualPairRefinement.leftOriginalReadback
#print axioms VasiuICM.ActualStageAtlas.ActualPairRefinement.rightOriginalReadback
#print axioms VasiuICM.ActualStageAtlas.ActualPairRefinement.leftOriginal_cartesian
#print axioms VasiuICM.ActualStageAtlas.ActualPairRefinement.rightOriginal_cartesian
