import RequestProject.Vasiu.ActualLocalizedCompatibleOperations
import RequestProject.Vasiu.ActualLocalizedRefinedGeometry
import RequestProject.Vasiu.ActualLocalizedProperSmoothConnected
import RequestProject.Reuse.GenericCompatibleAbelianModel
import RequestProject.Reuse.LocalizedRefinedModelReadbacks

/-! One principal patch only: an actual abelian model with original operation
readbacks at one further genuine original localized stage. No multiple-patch
or all-open extension, and no purity conclusion, is asserted. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve

structure ActualLocalizedAbelianModel
    (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
    (s : actualStageRing R i)
    (A : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s)))) where
  atlas : ProducedLocalizedFiniteAtlas R i s A
  refinement : Under atlas.model.refinement.right
  model : AbelianSchemeCore (Spec (.of
    (actualLocalizedRefinedRing R i s atlas.model.modelStage atlas.model.refinement refinement)))
  fullIso : pullback model.hom
    (actualLocalizedFullToRefined R i s atlas.model.modelStage atlas.model.refinement refinement) ≅ A.carrier
  fullIso_over : fullIso.inv ≫ pullback.snd _ _ = A.hom
  originalMap : A.carrier ⟶ model.carrier
  originalMap_eq : originalMap = fullIso.inv ≫ pullback.fst _ _
  originalMap_over : originalMap ≫ model.hom = A.hom ≫
    actualLocalizedFullToRefined R i s atlas.model.modelStage atlas.model.refinement refinement
  one_readback : actualLocalizedFullToRefined R i s atlas.model.modelStage atlas.model.refinement refinement ≫
    model.one = A.one ≫ originalMap
  inv_readback : originalMap ≫ model.inv = A.inv ≫ originalMap
  mul_readback : pullback.map A.hom A.hom model.hom model.hom originalMap originalMap
      (actualLocalizedFullToRefined R i s atlas.model.modelStage atlas.model.refinement refinement)
      originalMap_over.symm originalMap_over.symm ≫ model.mul = A.mul ≫ originalMap

theorem nonempty_actualLocalizedAbelianModel
    (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
    (s : actualStageRing R i)
    (A : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s)))) :
    Nonempty (ActualLocalizedAbelianModel R i s A) := by
  obtain ⟨P,X,p,e,hproper,hsmooth,hconn,hfp,hqc,hqs,he⟩ :=
    exists_actualLocalized_properSmoothConnectedSchemeModel R i s A
  let j := P.model.modelStage
  let k := P.model.refinement
  letI := actualLocalizedLaterFullAlgebra R i s j k
  letI : IsProper p := hproper
  letI : Smooth p := hsmooth
  letI : LocallyOfFinitePresentation p := hfp
  letI : QuasiCompact p := hqc
  letI : QuasiSeparated p := hqs
  obtain ⟨l,⟨O⟩⟩ := exists_actualLocalized_compatibleOperations R i s j k A p e he
  let b := actualLocalizedFullToRefined R i s j k l
  let β := actualLocalizedRefinedProjection R i s j k l
  have hb := actualLocalizedFullToRefined_projection R i s j k l
  let f := pullback.snd p β
  let e' : pullback f b ≅ A.carrier :=
    localizedRefinedModelFullIso p β b (actualLocalizedFullProjection R i s j k) hb ≪≫ e
  have he' : e'.inv ≫ pullback.snd f b = A.hom :=
    localizedRefinedModelFullIso_trans_over p β b
      (actualLocalizedFullProjection R i s j k) hb e A.hom he
  have hq : GenericFixedOperationReadbacks.originalToStage p β A e b hb =
      e'.inv ≫ pullback.fst f b := by
    exact (localizedRefinedModel_originalMap p β b
      (actualLocalizedFullProjection R i s j k) hb e).symm
  have hcover := actualLocalizedRefinedProjection_fpqc R i s j k l
  letI : Flat b := hcover.1
  letI : Surjective b := hcover.2.1
  let B := O.toAbelianModel e' he' hq (hconn.pullback_snd β)
  exact ⟨{
    atlas := P
    refinement := l
    model := B
    fullIso := e'
    fullIso_over := he'
    originalMap := GenericFixedOperationReadbacks.originalToStage p β A e b hb
    originalMap_eq := hq
    originalMap_over := GenericFixedOperationReadbacks.originalToStage_over p β A e he b hb
    one_readback := O.one_readback
    inv_readback := O.inv_readback
    mul_readback := O.mul_readback }⟩

end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.nonempty_actualLocalizedAbelianModel
