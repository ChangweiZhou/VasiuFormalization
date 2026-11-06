import RequestProject.Vasiu.ActualPairRefinementCore
import RequestProject.Vasiu.ActualLocalizedSameOriginalProductReadbacks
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
def leftOriginalMap
    (hleft : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s₀ s₁)) ≫ u₀ = u) : (A.baseChange u).carrier ⟶ P.leftModel.carrier :=
  Readback.targetLiftOfEqMap
    (canonicalLocalizedNormalizedReadback R i (s₀*s₁) P.common.stage
      P.common.firstProductModel (A.baseChange u) (P.common.firstOriginalProductMap hleft)
      (P.common.firstOriginalProductReadback hleft))
    P.fullMap P.baseMap
    (actualLocalizedFullToRefined_projection R i (s₀*s₁) P.common.stage P.identityIndex P.later).symm

def rightOriginalMap
    (hright : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s₀ s₁)) ≫ u₁ = u) : (A.baseChange u).carrier ⟶ P.rightModel.carrier :=
  Readback.targetLiftOfEqMap
    (canonicalLocalizedNormalizedReadback R i (s₀*s₁) P.common.stage
      P.common.secondProductModel (A.baseChange u) (P.common.secondOriginalProductMap hright)
      (P.common.secondOriginalProductReadback hright))
    P.fullMap P.baseMap
    (actualLocalizedFullToRefined_projection R i (s₀*s₁) P.common.stage P.identityIndex P.later).symm
end ActualPairRefinement
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualPairRefinement.leftOriginalMap
#print axioms VasiuICM.ActualStageAtlas.ActualPairRefinement.rightOriginalMap
