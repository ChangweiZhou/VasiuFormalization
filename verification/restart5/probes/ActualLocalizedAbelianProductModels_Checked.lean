import RequestProject.Vasiu.ActualLocalizedAbelianCommonStage
import RequestProject.Vasiu.ActualLocalizedProductLegs
import RequestProject.Vasiu.AbelianSchemeBaseChange

/- Focused construction. Two produced abelian models restricted to the exact common
product localization. Includes literal scalar/full squares; comparison of their
full schemes is deliberately not replaced by an assumed overlap isomorphism. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
variable {s₀ s₁ : actualStageRing R i}
variable {A₀ : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s₀)))}
variable {A₁ : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s₁)))}

namespace ActualLocalizedAbelianCommonStage
variable {M₀ : ActualLocalizedAbelianModel R i s₀ A₀}
  {M₁ : ActualLocalizedAbelianModel R i s₁ A₁}
  (D : ActualLocalizedAbelianCommonStage M₀ M₁)

def firstProductMap :
    actualLocalizedRefinedRing R i s₀ M₀.atlas.model.modelStage
      M₀.atlas.model.refinement M₀.refinement →+*
    actualLocalizedStageRing R i (s₀*s₁) D.stage :=
  (actualLocalizedStageProductLeft R i s₀ s₁ D.stage).comp D.firstMap

theorem firstProductMap_full :
    (actualLocalizedStageToFull R i (s₀*s₁) D.stage).comp D.firstProductMap =
      (actualLocalizedFullProductLeft R i s₀ s₁).comp
        (actualLocalizedRefinedToFull R i s₀ M₀.atlas.model.modelStage
          M₀.atlas.model.refinement M₀.refinement) := by
  dsimp only [firstProductMap]
  rw [← RingHom.comp_assoc, actualLocalizedStageProductLeft_full, RingHom.comp_assoc,
    D.firstMap_full]

@[simp] theorem firstProductMap_numerator (x : actualStageRing R M₀.refinement.right) :
    D.firstProductMap (algebraMap _ _ x) =
      algebraMap _ (actualLocalizedStageRing R i (s₀*s₁) D.stage)
        (((originalPrescribedDrinfeldRingDiagram R).map D.first.right) x) := by
  simp only [firstProductMap, RingHom.comp_apply, D.firstMap_numerator,
    actualLocalizedStageProductLeft_numerator]

/-- Genuine base change preserves the complete abelian-scheme package. -/
def firstProductModel :
    AbelianSchemeCore (Spec (.of (actualLocalizedStageRing R i (s₀*s₁) D.stage))) :=
  M₀.model.baseChange (Spec.map (CommRingCat.ofHom D.firstProductMap))

@[simp] theorem firstProductModel_carrier :
    D.firstProductModel.carrier =
      pullback M₀.model.hom (Spec.map (CommRingCat.ofHom D.firstProductMap)) := rfl

@[simp] theorem firstProductModel_hom :
    D.firstProductModel.hom =
      pullback.snd M₀.model.hom (Spec.map (CommRingCat.ofHom D.firstProductMap)) := rfl

/-- The original full scalar map is retained after restriction to the overlap. -/
theorem firstProductMap_full_spec :
    Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s₀*s₁) D.stage)) ≫
      Spec.map (CommRingCat.ofHom D.firstProductMap) =
    Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s₀ s₁)) ≫
      actualLocalizedFullToRefined R i s₀ M₀.atlas.model.modelStage
        M₀.atlas.model.refinement M₀.refinement := by
  rw [← Spec.map_comp]
  change Spec.map _ = Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s₀ s₁)) ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedRefinedToFull R i s₀ M₀.atlas.model.modelStage
      M₀.atlas.model.refinement M₀.refinement))
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact D.firstProductMap_full

def secondProductMap :
    actualLocalizedRefinedRing R i s₁ M₁.atlas.model.modelStage
      M₁.atlas.model.refinement M₁.refinement →+*
    actualLocalizedStageRing R i (s₀*s₁) D.stage :=
  (actualLocalizedStageProductRight R i s₀ s₁ D.stage).comp D.secondMap

theorem secondProductMap_full :
    (actualLocalizedStageToFull R i (s₀*s₁) D.stage).comp D.secondProductMap =
      (actualLocalizedFullProductRight R i s₀ s₁).comp
        (actualLocalizedRefinedToFull R i s₁ M₁.atlas.model.modelStage
          M₁.atlas.model.refinement M₁.refinement) := by
  dsimp only [secondProductMap]
  rw [← RingHom.comp_assoc, actualLocalizedStageProductRight_full, RingHom.comp_assoc,
    D.secondMap_full]

@[simp] theorem secondProductMap_numerator (x : actualStageRing R M₁.refinement.right) :
    D.secondProductMap (algebraMap _ _ x) =
      algebraMap _ (actualLocalizedStageRing R i (s₀*s₁) D.stage)
        (((originalPrescribedDrinfeldRingDiagram R).map D.second.right) x) := by
  simp only [secondProductMap, RingHom.comp_apply, D.secondMap_numerator,
    actualLocalizedStageProductRight_numerator]

/-- Genuine base change preserves the complete abelian-scheme package. -/
def secondProductModel :
    AbelianSchemeCore (Spec (.of (actualLocalizedStageRing R i (s₀*s₁) D.stage))) :=
  M₁.model.baseChange (Spec.map (CommRingCat.ofHom D.secondProductMap))

@[simp] theorem secondProductModel_carrier :
    D.secondProductModel.carrier =
      pullback M₁.model.hom (Spec.map (CommRingCat.ofHom D.secondProductMap)) := rfl

@[simp] theorem secondProductModel_hom :
    D.secondProductModel.hom =
      pullback.snd M₁.model.hom (Spec.map (CommRingCat.ofHom D.secondProductMap)) := rfl

/-- The original full scalar map is retained after restriction to the overlap. -/
theorem secondProductMap_full_spec :
    Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s₀*s₁) D.stage)) ≫
      Spec.map (CommRingCat.ofHom D.secondProductMap) =
    Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s₀ s₁)) ≫
      actualLocalizedFullToRefined R i s₁ M₁.atlas.model.modelStage
        M₁.atlas.model.refinement M₁.refinement := by
  rw [← Spec.map_comp]
  change Spec.map _ = Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s₀ s₁)) ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedRefinedToFull R i s₁ M₁.atlas.model.modelStage
      M₁.atlas.model.refinement M₁.refinement))
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact D.secondProductMap_full

end ActualLocalizedAbelianCommonStage
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualLocalizedAbelianCommonStage.firstProductMap_full
#print axioms VasiuICM.ActualStageAtlas.ActualLocalizedAbelianCommonStage.secondProductMap_full
#print axioms VasiuICM.ActualStageAtlas.ActualLocalizedAbelianCommonStage.firstProductModel
#print axioms VasiuICM.ActualStageAtlas.ActualLocalizedAbelianCommonStage.secondProductModel
