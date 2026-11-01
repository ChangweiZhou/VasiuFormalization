import RequestProject.Reuse.GenericOriginalOverComparison
import RequestProject.Vasiu.ActualLocalizedSameOriginalProductReadbacks
import RequestProject.Vasiu.ActualLocalizedCanonicalNormalization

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
  (D : ActualLocalizedAbelianCommonStage
    (R := R) (i := i) (s₀ := s₀) (s₁ := s₁)
    (A₀ := A.baseChange u₀) (A₁ := A.baseChange u₁) M₀ M₁)

/-! Actual comparison only. The original A restriction and literal double
pullback carriers are retained. No finite consumer or group-law claim. -/
def actualPairOriginalOverIso :=
  OriginalOverComparison.overIso
    D.firstProductModel.hom
    D.secondProductModel.hom
    (canonicalLocalizedNormalizationMap R i (s₀*s₁) D.stage)
    (actualLocalizedFullProjection R i (s₀*s₁) D.stage (actualLocalizedIdentityIndex R i D.stage))
    (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s₀*s₁) D.stage)))
    (canonicalLocalizedNormalization_full R i (s₀*s₁) D.stage)
    (A.baseChange u).hom
    (D.firstOriginalProductMap h₀)
    (D.secondOriginalProductMap h₁)
    (D.firstOriginalProduct_isPullback h₀)
    (D.secondOriginalProduct_isPullback h₁)

def actualPairOriginalSchemeIso :=
  (Over.forget (Spec (.of (actualLocalizedFullRing R i (s₀*s₁))))).mapIso
    (actualPairOriginalOverIso h₀ h₁ M₀ M₁ D)

def actualPairOverLeftOriginalMap :=
  OriginalOverComparison.leftOriginalMap
    D.firstProductModel.hom
    (canonicalLocalizedNormalizationMap R i (s₀*s₁) D.stage)
    (actualLocalizedFullProjection R i (s₀*s₁) D.stage (actualLocalizedIdentityIndex R i D.stage))
    (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s₀*s₁) D.stage)))
    (canonicalLocalizedNormalization_full R i (s₀*s₁) D.stage)
    (A.baseChange u).hom
    (D.firstOriginalProductMap h₀)
    (D.firstOriginalProduct_isPullback h₀)

def actualPairOverRightOriginalMap :=
  OriginalOverComparison.rightOriginalMap
    D.secondProductModel.hom
    (canonicalLocalizedNormalizationMap R i (s₀*s₁) D.stage)
    (actualLocalizedFullProjection R i (s₀*s₁) D.stage (actualLocalizedIdentityIndex R i D.stage))
    (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s₀*s₁) D.stage)))
    (canonicalLocalizedNormalization_full R i (s₀*s₁) D.stage)
    (A.baseChange u).hom
    (D.secondOriginalProductMap h₁)
    (D.secondOriginalProduct_isPullback h₁)

theorem actualPairOriginalSchemeIso_ground :
    (actualPairOriginalSchemeIso h₀ h₁ M₀ M₁ D).hom ≫
      pullback.snd (pullback.snd D.secondProductModel.hom (canonicalLocalizedNormalizationMap R i (s₀*s₁) D.stage)) (actualLocalizedFullProjection R i (s₀*s₁) D.stage (actualLocalizedIdentityIndex R i D.stage)) =
      pullback.snd (pullback.snd D.firstProductModel.hom (canonicalLocalizedNormalizationMap R i (s₀*s₁) D.stage)) (actualLocalizedFullProjection R i (s₀*s₁) D.stage (actualLocalizedIdentityIndex R i D.stage)) :=
  Over.w (actualPairOriginalOverIso h₀ h₁ M₀ M₁ D).hom

theorem actualPairOriginalSchemeIso_hom_readback :
    actualPairOverLeftOriginalMap h₀ M₀ M₁ D ≫
      (actualPairOriginalSchemeIso h₀ h₁ M₀ M₁ D).hom =
      actualPairOverRightOriginalMap h₁ M₀ M₁ D :=
  OriginalOverComparison.hom_original_readback
    D.firstProductModel.hom
    D.secondProductModel.hom
    (canonicalLocalizedNormalizationMap R i (s₀*s₁) D.stage)
    (actualLocalizedFullProjection R i (s₀*s₁) D.stage (actualLocalizedIdentityIndex R i D.stage))
    (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s₀*s₁) D.stage)))
    (canonicalLocalizedNormalization_full R i (s₀*s₁) D.stage)
    (A.baseChange u).hom
    (D.firstOriginalProductMap h₀)
    (D.secondOriginalProductMap h₁)
    (D.firstOriginalProduct_isPullback h₀)
    (D.secondOriginalProduct_isPullback h₁)

theorem actualPairOriginalSchemeIso_inv_readback :
    actualPairOverRightOriginalMap h₁ M₀ M₁ D ≫
      (actualPairOriginalSchemeIso h₀ h₁ M₀ M₁ D).inv =
      actualPairOverLeftOriginalMap h₀ M₀ M₁ D :=
  OriginalOverComparison.inv_original_readback
    D.firstProductModel.hom
    D.secondProductModel.hom
    (canonicalLocalizedNormalizationMap R i (s₀*s₁) D.stage)
    (actualLocalizedFullProjection R i (s₀*s₁) D.stage (actualLocalizedIdentityIndex R i D.stage))
    (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s₀*s₁) D.stage)))
    (canonicalLocalizedNormalization_full R i (s₀*s₁) D.stage)
    (A.baseChange u).hom
    (D.firstOriginalProductMap h₀)
    (D.secondOriginalProductMap h₁)
    (D.firstOriginalProduct_isPullback h₀)
    (D.secondOriginalProduct_isPullback h₁)

theorem actualPairOverLeftOriginalMap_fst :
    actualPairOverLeftOriginalMap h₀ M₀ M₁ D ≫
      pullback.fst (pullback.snd D.firstProductModel.hom (canonicalLocalizedNormalizationMap R i (s₀*s₁) D.stage)) (actualLocalizedFullProjection R i (s₀*s₁) D.stage (actualLocalizedIdentityIndex R i D.stage)) ≫ pullback.fst D.firstProductModel.hom (canonicalLocalizedNormalizationMap R i (s₀*s₁) D.stage) = D.firstOriginalProductMap h₀ :=
  OriginalOverComparison.leftOriginalMap_fst
    D.firstProductModel.hom
    (canonicalLocalizedNormalizationMap R i (s₀*s₁) D.stage)
    (actualLocalizedFullProjection R i (s₀*s₁) D.stage (actualLocalizedIdentityIndex R i D.stage))
    (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s₀*s₁) D.stage)))
    (canonicalLocalizedNormalization_full R i (s₀*s₁) D.stage)
    (A.baseChange u).hom
    (D.firstOriginalProductMap h₀)
    (D.firstOriginalProduct_isPullback h₀)

theorem actualPairOverRightOriginalMap_fst :
    actualPairOverRightOriginalMap h₁ M₀ M₁ D ≫
      pullback.fst (pullback.snd D.secondProductModel.hom (canonicalLocalizedNormalizationMap R i (s₀*s₁) D.stage)) (actualLocalizedFullProjection R i (s₀*s₁) D.stage (actualLocalizedIdentityIndex R i D.stage)) ≫ pullback.fst D.secondProductModel.hom (canonicalLocalizedNormalizationMap R i (s₀*s₁) D.stage) = D.secondOriginalProductMap h₁ :=
  OriginalOverComparison.rightOriginalMap_fst
    D.secondProductModel.hom
    (canonicalLocalizedNormalizationMap R i (s₀*s₁) D.stage)
    (actualLocalizedFullProjection R i (s₀*s₁) D.stage (actualLocalizedIdentityIndex R i D.stage))
    (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s₀*s₁) D.stage)))
    (canonicalLocalizedNormalization_full R i (s₀*s₁) D.stage)
    (A.baseChange u).hom
    (D.secondOriginalProductMap h₁)
    (D.secondOriginalProduct_isPullback h₁)

theorem actualPairOverLeftOriginalMap_ground :
    actualPairOverLeftOriginalMap h₀ M₀ M₁ D ≫
      pullback.snd (pullback.snd D.firstProductModel.hom (canonicalLocalizedNormalizationMap R i (s₀*s₁) D.stage)) (actualLocalizedFullProjection R i (s₀*s₁) D.stage (actualLocalizedIdentityIndex R i D.stage)) = (A.baseChange u).hom :=
  OriginalOverComparison.leftOriginalMap_ground
    D.firstProductModel.hom
    (canonicalLocalizedNormalizationMap R i (s₀*s₁) D.stage)
    (actualLocalizedFullProjection R i (s₀*s₁) D.stage (actualLocalizedIdentityIndex R i D.stage))
    (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s₀*s₁) D.stage)))
    (canonicalLocalizedNormalization_full R i (s₀*s₁) D.stage)
    (A.baseChange u).hom
    (D.firstOriginalProductMap h₀)
    (D.firstOriginalProduct_isPullback h₀)

theorem actualPairOverRightOriginalMap_ground :
    actualPairOverRightOriginalMap h₁ M₀ M₁ D ≫
      pullback.snd (pullback.snd D.secondProductModel.hom (canonicalLocalizedNormalizationMap R i (s₀*s₁) D.stage)) (actualLocalizedFullProjection R i (s₀*s₁) D.stage (actualLocalizedIdentityIndex R i D.stage)) = (A.baseChange u).hom :=
  OriginalOverComparison.rightOriginalMap_ground
    D.secondProductModel.hom
    (canonicalLocalizedNormalizationMap R i (s₀*s₁) D.stage)
    (actualLocalizedFullProjection R i (s₀*s₁) D.stage (actualLocalizedIdentityIndex R i D.stage))
    (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s₀*s₁) D.stage)))
    (canonicalLocalizedNormalization_full R i (s₀*s₁) D.stage)
    (A.baseChange u).hom
    (D.secondOriginalProductMap h₁)
    (D.secondOriginalProduct_isPullback h₁)

end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.actualPairOriginalSchemeIso_ground
#print axioms VasiuICM.ActualStageAtlas.actualPairOriginalSchemeIso_hom_readback
#print axioms VasiuICM.ActualStageAtlas.actualPairOriginalSchemeIso_inv_readback
#print axioms VasiuICM.ActualStageAtlas.actualPairOverLeftOriginalMap_fst
#print axioms VasiuICM.ActualStageAtlas.actualPairOverRightOriginalMap_fst
#print axioms VasiuICM.ActualStageAtlas.actualPairOverLeftOriginalMap_ground
#print axioms VasiuICM.ActualStageAtlas.actualPairOverRightOriginalMap_ground
