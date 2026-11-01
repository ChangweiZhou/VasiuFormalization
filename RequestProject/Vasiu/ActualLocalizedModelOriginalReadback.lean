import RequestProject.Vasiu.ActualLocalizedAbelianModel
import RequestProject.Reuse.GroupIsoReadbackReflection
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
 {s : actualStageRing R i} {A : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s)))}
 (M : ActualLocalizedAbelianModel R i s A)
def ActualLocalizedAbelianModel.originalReadback :
 TwoPatchGroupReflection.Readback A.toCommGroupSchemeOver M.model.toCommGroupSchemeOver
 (actualLocalizedFullToRefined R i s M.atlas.model.modelStage M.atlas.model.refinement M.refinement)
 M.originalMap :=
  ⟨M.originalMap_over, M.one_readback, M.inv_readback, M.mul_readback⟩

theorem ActualLocalizedAbelianModel.original_isPullback :
 IsPullback M.originalMap A.hom M.model.hom
 (actualLocalizedFullToRefined R i s M.atlas.model.modelStage M.atlas.model.refinement M.refinement) :=
 IsPullback.of_iso_pullback ⟨M.originalMap_over⟩ M.fullIso.symm M.originalMap_eq.symm M.fullIso_over
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualLocalizedAbelianModel.originalReadback
#print axioms VasiuICM.ActualStageAtlas.ActualLocalizedAbelianModel.original_isPullback
