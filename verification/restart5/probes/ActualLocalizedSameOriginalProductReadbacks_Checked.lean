import RequestProject.Vasiu.ActualLocalizedAbelianProductModels
import RequestProject.Vasiu.ActualLocalizedModelOriginalReadback
import RequestProject.Reuse.SameOriginalGroupPatchReadback

/-! The two actual common-stage product models receive their maps from the
SAME literal original A.baseChange u. All comparison squares and operation
readbacks are constructed, not supplied as overlap isomorphism hypotheses. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve
open TwoPatchGroupReflection
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
variable {s₀ s₁ : actualStageRing R i} {U : Scheme} {A : AbelianSchemeCore U}
variable {u₀ : Spec (.of (actualLocalizedFullRing R i s₀)) ⟶ U}
  {u₁ : Spec (.of (actualLocalizedFullRing R i s₁)) ⟶ U}
  {u : Spec (.of (actualLocalizedFullRing R i (s₀*s₁))) ⟶ U}
variable {M₀ : ActualLocalizedAbelianModel R i s₀ (A.baseChange u₀)}
  {M₁ : ActualLocalizedAbelianModel R i s₁ (A.baseChange u₁)}
namespace ActualLocalizedAbelianCommonStage
variable (D : ActualLocalizedAbelianCommonStage M₀ M₁)

abbrev originalProductFullProjection :
    Spec (.of (actualLocalizedFullRing R i (s₀*s₁))) ⟶
    Spec (.of (actualLocalizedStageRing R i (s₀*s₁) D.stage)) :=
  Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s₀*s₁) D.stage))

def firstOriginalProductMap
    (h₀ : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s₀ s₁)) ≫ u₀ = u) :
    (A.baseChange u).carrier ⟶ D.firstProductModel.carrier :=
  SameOriginalPatch.map A.toCommGroupSchemeOver M₀.model.toCommGroupSchemeOver u u₀
    (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s₀ s₁))) h₀
    (actualLocalizedFullToRefined R i s₀ M₀.atlas.model.modelStage
      M₀.atlas.model.refinement M₀.refinement)
    M₀.originalMap M₀.originalReadback D.originalProductFullProjection
    (Spec.map (CommRingCat.ofHom D.firstProductMap)) D.firstProductMap_full_spec

def firstOriginalProductReadback
    (h₀ : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s₀ s₁)) ≫ u₀ = u) :
    Readback (A.baseChange u).toCommGroupSchemeOver D.firstProductModel.toCommGroupSchemeOver
      D.originalProductFullProjection (D.firstOriginalProductMap h₀) :=
  SameOriginalPatch.readback A.toCommGroupSchemeOver M₀.model.toCommGroupSchemeOver u u₀
    (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s₀ s₁))) h₀
    (actualLocalizedFullToRefined R i s₀ M₀.atlas.model.modelStage
      M₀.atlas.model.refinement M₀.refinement)
    M₀.originalMap M₀.originalReadback D.originalProductFullProjection
    (Spec.map (CommRingCat.ofHom D.firstProductMap)) D.firstProductMap_full_spec

theorem firstOriginalProduct_isPullback
    (h₀ : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s₀ s₁)) ≫ u₀ = u) :
    IsPullback (D.firstOriginalProductMap h₀) (A.baseChange u).hom
      D.firstProductModel.hom D.originalProductFullProjection :=
  SameOriginalPatch.isPullback A.toCommGroupSchemeOver M₀.model.toCommGroupSchemeOver u u₀
    (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s₀ s₁))) h₀
    (actualLocalizedFullToRefined R i s₀ M₀.atlas.model.modelStage
      M₀.atlas.model.refinement M₀.refinement)
    M₀.originalMap M₀.originalReadback D.originalProductFullProjection
    (Spec.map (CommRingCat.ofHom D.firstProductMap)) D.firstProductMap_full_spec
    M₀.original_isPullback

@[reassoc] theorem firstOriginalProductMap_fst
    (h₀ : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s₀ s₁)) ≫ u₀ = u) :
    D.firstOriginalProductMap h₀ ≫ pullback.fst M₀.model.hom
        (Spec.map (CommRingCat.ofHom D.firstProductMap)) =
      SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver u u₀
        (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s₀ s₁))) h₀ ≫
      M₀.originalMap :=
  SameOriginalPatch.map_fst A.toCommGroupSchemeOver M₀.model.toCommGroupSchemeOver u u₀
    (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s₀ s₁))) h₀
    (actualLocalizedFullToRefined R i s₀ M₀.atlas.model.modelStage
      M₀.atlas.model.refinement M₀.refinement)
    M₀.originalMap M₀.originalReadback D.originalProductFullProjection
    (Spec.map (CommRingCat.ofHom D.firstProductMap)) D.firstProductMap_full_spec

def secondOriginalProductMap
    (h₁ : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s₀ s₁)) ≫ u₁ = u) :
    (A.baseChange u).carrier ⟶ D.secondProductModel.carrier :=
  SameOriginalPatch.map A.toCommGroupSchemeOver M₁.model.toCommGroupSchemeOver u u₁
    (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s₀ s₁))) h₁
    (actualLocalizedFullToRefined R i s₁ M₁.atlas.model.modelStage
      M₁.atlas.model.refinement M₁.refinement)
    M₁.originalMap M₁.originalReadback D.originalProductFullProjection
    (Spec.map (CommRingCat.ofHom D.secondProductMap)) D.secondProductMap_full_spec

def secondOriginalProductReadback
    (h₁ : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s₀ s₁)) ≫ u₁ = u) :
    Readback (A.baseChange u).toCommGroupSchemeOver D.secondProductModel.toCommGroupSchemeOver
      D.originalProductFullProjection (D.secondOriginalProductMap h₁) :=
  SameOriginalPatch.readback A.toCommGroupSchemeOver M₁.model.toCommGroupSchemeOver u u₁
    (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s₀ s₁))) h₁
    (actualLocalizedFullToRefined R i s₁ M₁.atlas.model.modelStage
      M₁.atlas.model.refinement M₁.refinement)
    M₁.originalMap M₁.originalReadback D.originalProductFullProjection
    (Spec.map (CommRingCat.ofHom D.secondProductMap)) D.secondProductMap_full_spec

theorem secondOriginalProduct_isPullback
    (h₁ : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s₀ s₁)) ≫ u₁ = u) :
    IsPullback (D.secondOriginalProductMap h₁) (A.baseChange u).hom
      D.secondProductModel.hom D.originalProductFullProjection :=
  SameOriginalPatch.isPullback A.toCommGroupSchemeOver M₁.model.toCommGroupSchemeOver u u₁
    (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s₀ s₁))) h₁
    (actualLocalizedFullToRefined R i s₁ M₁.atlas.model.modelStage
      M₁.atlas.model.refinement M₁.refinement)
    M₁.originalMap M₁.originalReadback D.originalProductFullProjection
    (Spec.map (CommRingCat.ofHom D.secondProductMap)) D.secondProductMap_full_spec M₁.original_isPullback

@[reassoc] theorem secondOriginalProductMap_fst
    (h₁ : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s₀ s₁)) ≫ u₁ = u) :
    D.secondOriginalProductMap h₁ ≫ pullback.fst M₁.model.hom
        (Spec.map (CommRingCat.ofHom D.secondProductMap)) =
      SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver u u₁
        (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s₀ s₁))) h₁ ≫
      M₁.originalMap :=
  SameOriginalPatch.map_fst A.toCommGroupSchemeOver M₁.model.toCommGroupSchemeOver u u₁
    (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s₀ s₁))) h₁
    (actualLocalizedFullToRefined R i s₁ M₁.atlas.model.modelStage
      M₁.atlas.model.refinement M₁.refinement)
    M₁.originalMap M₁.originalReadback D.originalProductFullProjection
    (Spec.map (CommRingCat.ofHom D.secondProductMap)) D.secondProductMap_full_spec

end ActualLocalizedAbelianCommonStage
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualLocalizedAbelianCommonStage.firstOriginalProductReadback
#print axioms VasiuICM.ActualStageAtlas.ActualLocalizedAbelianCommonStage.secondOriginalProductReadback
#print axioms VasiuICM.ActualStageAtlas.ActualLocalizedAbelianCommonStage.firstOriginalProduct_isPullback
#print axioms VasiuICM.ActualStageAtlas.ActualLocalizedAbelianCommonStage.secondOriginalProduct_isPullback
