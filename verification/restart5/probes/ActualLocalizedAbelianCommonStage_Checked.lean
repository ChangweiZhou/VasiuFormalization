import RequestProject.Vasiu.ActualLocalizedAbelianModel
import RequestProject.Vasiu.ActualLocalizedFinalStageFlatten

/-! Two independent one-patch outputs meet at a literal original stage.
Only their scalar stage maps are packaged here; no overlap isomorphism or
scheme gluing is assumed or asserted. -/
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

abbrev ActualLocalizedAbelianModel.finalOriginalIndex
    {s : actualStageRing R i}
    {A : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s)))}
    (M : ActualLocalizedAbelianModel R i s A) : Under i :=
  actualLocalizedFinalIndex R i M.atlas.model.modelStage M.atlas.model.refinement M.refinement

/-- One actual upper bound for the independently selected terminal indices. -/
structure ActualLocalizedAbelianCommonStage
    (M₀ : ActualLocalizedAbelianModel R i s₀ A₀)
    (M₁ : ActualLocalizedAbelianModel R i s₁ A₁) where
  stage : Under i
  first : M₀.finalOriginalIndex ⟶ stage
  second : M₁.finalOriginalIndex ⟶ stage

theorem nonempty_actualLocalizedAbelianCommonStage
    (M₀ : ActualLocalizedAbelianModel R i s₀ A₀)
    (M₁ : ActualLocalizedAbelianModel R i s₁ A₁) :
    Nonempty (ActualLocalizedAbelianCommonStage M₀ M₁) := by
  obtain ⟨m,f,g,_⟩ := IsFilteredOrEmpty.cocone_objs M₀.finalOriginalIndex M₁.finalOriginalIndex
  exact ⟨⟨m,f,g⟩⟩

namespace ActualLocalizedAbelianCommonStage
variable {M₀ : ActualLocalizedAbelianModel R i s₀ A₀}
  {M₁ : ActualLocalizedAbelianModel R i s₁ A₁}
  (D : ActualLocalizedAbelianCommonStage M₀ M₁)

def firstMap :
    actualLocalizedRefinedRing R i s₀ M₀.atlas.model.modelStage
      M₀.atlas.model.refinement M₀.refinement →+*
    actualLocalizedStageRing R i s₀ D.stage :=
  actualLocalizedRefinedToOriginalStage R i s₀ M₀.atlas.model.modelStage
    M₀.atlas.model.refinement M₀.refinement D.first

def secondMap :
    actualLocalizedRefinedRing R i s₁ M₁.atlas.model.modelStage
      M₁.atlas.model.refinement M₁.refinement →+*
    actualLocalizedStageRing R i s₁ D.stage :=
  actualLocalizedRefinedToOriginalStage R i s₁ M₁.atlas.model.modelStage
    M₁.atlas.model.refinement M₁.refinement D.second

theorem firstMap_full :
    (actualLocalizedStageToFull R i s₀ D.stage).comp D.firstMap =
    actualLocalizedRefinedToFull R i s₀ M₀.atlas.model.modelStage
      M₀.atlas.model.refinement M₀.refinement :=
  actualLocalizedRefinedToOriginalStage_full R i s₀ M₀.atlas.model.modelStage
    M₀.atlas.model.refinement M₀.refinement D.first

theorem secondMap_full :
    (actualLocalizedStageToFull R i s₁ D.stage).comp D.secondMap =
    actualLocalizedRefinedToFull R i s₁ M₁.atlas.model.modelStage
      M₁.atlas.model.refinement M₁.refinement :=
  actualLocalizedRefinedToOriginalStage_full R i s₁ M₁.atlas.model.modelStage
    M₁.atlas.model.refinement M₁.refinement D.second

@[simp] theorem firstMap_numerator (x : actualStageRing R M₀.refinement.right) :
    D.firstMap (algebraMap _ _ x) =
      algebraMap _ (actualLocalizedStageRing R i s₀ D.stage)
        (((originalPrescribedDrinfeldRingDiagram R).map D.first.right) x) :=
  actualLocalizedRefinedToOriginalStage_numerator R i s₀ M₀.atlas.model.modelStage
    M₀.atlas.model.refinement M₀.refinement D.first x

@[simp] theorem secondMap_numerator (x : actualStageRing R M₁.refinement.right) :
    D.secondMap (algebraMap _ _ x) =
      algebraMap _ (actualLocalizedStageRing R i s₁ D.stage)
        (((originalPrescribedDrinfeldRingDiagram R).map D.second.right) x) :=
  actualLocalizedRefinedToOriginalStage_numerator R i s₁ M₁.atlas.model.modelStage
    M₁.atlas.model.refinement M₁.refinement D.second x
end ActualLocalizedAbelianCommonStage
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.nonempty_actualLocalizedAbelianCommonStage
#print axioms VasiuICM.ActualStageAtlas.ActualLocalizedAbelianCommonStage.firstMap_full
#print axioms VasiuICM.ActualStageAtlas.ActualLocalizedAbelianCommonStage.secondMap_full
