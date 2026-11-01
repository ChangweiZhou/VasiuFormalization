import RequestProject.Vasiu.ActualLocalizedCanonicalNormalization
import RequestProject.Vasiu.ActualLocalizedAbelianCommonStage
import RequestProject.Vasiu.ActualLocalizedAbelianProductModels

/-! Named pair refinement and its exact two models, independent of original
source restriction expressions. No overlap iso or group law is assumed. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {s₀ s₁ : actualStageRing R i}
  {A₀ : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s₀)))}
  {A₁ : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s₁)))}

structure ActualPairRefinement
    (M₀ : ActualLocalizedAbelianModel R i s₀ A₀)
    (M₁ : ActualLocalizedAbelianModel R i s₁ A₁) where
  common : ActualLocalizedAbelianCommonStage M₀ M₁
  later : Under common.stage.right

namespace ActualPairRefinement
variable {M₀ : ActualLocalizedAbelianModel R i s₀ A₀}
  {M₁ : ActualLocalizedAbelianModel R i s₁ A₁}
  (P : ActualPairRefinement (R := R) (i := i) (s₀ := s₀) (s₁ := s₁)
    (A₀ := A₀) (A₁ := A₁) M₀ M₁)

abbrev identityIndex : Under P.common.stage.right := actualLocalizedIdentityIndex R i P.common.stage
abbrev ring := actualLocalizedRefinedRing R i (s₀*s₁) P.common.stage P.identityIndex P.later

def baseMap : Spec (.of P.ring) ⟶
    Spec (.of (actualLocalizedLaterRing R i (s₀*s₁) P.common.stage P.identityIndex)) :=
  actualLocalizedRefinedProjection R i (s₀*s₁) P.common.stage P.identityIndex P.later

def fullMap : Spec (.of (actualLocalizedFullRing R i (s₀*s₁))) ⟶ Spec (.of P.ring) :=
  actualLocalizedFullToRefined R i (s₀*s₁) P.common.stage P.identityIndex P.later

def leftModel : AbelianSchemeCore (Spec (.of P.ring)) :=
  (canonicalLocalizedNormalizedModel R i (s₀*s₁) P.common.stage P.common.firstProductModel).baseChange P.baseMap

def rightModel : AbelianSchemeCore (Spec (.of P.ring)) :=
  (canonicalLocalizedNormalizedModel R i (s₀*s₁) P.common.stage P.common.secondProductModel).baseChange P.baseMap
end ActualPairRefinement
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualPairRefinement.baseMap
#print axioms VasiuICM.ActualStageAtlas.ActualPairRefinement.leftModel
#print axioms VasiuICM.ActualStageAtlas.ActualPairRefinement.rightModel
