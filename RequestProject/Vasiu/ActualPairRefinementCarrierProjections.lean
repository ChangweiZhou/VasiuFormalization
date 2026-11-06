import RequestProject.Vasiu.ActualPairRefinementCore
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {s₀ s₁ : actualStageRing R i}
  {A₀ : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s₀)))}
  {A₁ : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s₁)))}

namespace ActualPairRefinement
variable {M₀ : ActualLocalizedAbelianModel R i s₀ A₀}
  {M₁ : ActualLocalizedAbelianModel R i s₁ A₁}
  (P : ActualPairRefinement (R := R) (i := i) (s₀ := s₀) (s₁ := s₁)
    (A₀ := A₀) (A₁ := A₁) M₀ M₁)

/-- Exact carrier projection, without unfolding the group-scheme base-change package. -/
theorem leftModel_carrier_eq : P.leftModel.carrier =
    pullback (canonicalLocalizedNormalizedModel R i (s₀*s₁) P.common.stage
      P.common.firstProductModel).hom
      (actualLocalizedRefinedProjection R i (s₀*s₁) P.common.stage P.identityIndex P.later) := by
  unfold leftModel baseMap
  exact AbelianSchemeCore.baseChange_carrier _ _

theorem rightModel_carrier_eq : P.rightModel.carrier =
    pullback (canonicalLocalizedNormalizedModel R i (s₀*s₁) P.common.stage
      P.common.secondProductModel).hom
      (actualLocalizedRefinedProjection R i (s₀*s₁) P.common.stage P.identityIndex P.later) := by
  unfold rightModel baseMap
  exact AbelianSchemeCore.baseChange_carrier _ _

/-- Heterogeneous form avoids demanding carrier definitional reduction in the statement. -/
theorem leftModel_hom_heq : HEq P.leftModel.hom
    (pullback.snd (canonicalLocalizedNormalizedModel R i (s₀*s₁) P.common.stage
      P.common.firstProductModel).hom
      (actualLocalizedRefinedProjection R i (s₀*s₁) P.common.stage P.identityIndex P.later)) := by
  unfold leftModel baseMap
  exact heq_of_eq (AbelianSchemeCore.baseChange_hom _ _)

theorem rightModel_hom_heq : HEq P.rightModel.hom
    (pullback.snd (canonicalLocalizedNormalizedModel R i (s₀*s₁) P.common.stage
      P.common.secondProductModel).hom
      (actualLocalizedRefinedProjection R i (s₀*s₁) P.common.stage P.identityIndex P.later)) := by
  unfold rightModel baseMap
  exact heq_of_eq (AbelianSchemeCore.baseChange_hom _ _)
end ActualPairRefinement
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualPairRefinement.leftModel_carrier_eq
#print axioms VasiuICM.ActualStageAtlas.ActualPairRefinement.rightModel_carrier_eq
#print axioms VasiuICM.ActualStageAtlas.ActualPairRefinement.leftModel_hom_heq
#print axioms VasiuICM.ActualStageAtlas.ActualPairRefinement.rightModel_hom_heq
