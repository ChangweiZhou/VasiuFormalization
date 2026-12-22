import RequestProject.Vasiu.OriginalPointedGroupObjectIso
import RequestProject.Vasiu.PointedCarrierIsoActualBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Honest native group-object comparison over the original base, when the
native target is presented over an isomorphic affine coefficient base. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {S T : Scheme.{u}} (A : AbelianSchemeCore T)
  [SmoothOfRelativeDimension 1 A.hom]
  (H : CommGroupSchemeOver S) [IsSeparated H.hom]
  (g : T ⟶ S) [IsIso g] (e : A.carrier ≅ H.carrier)
  (hover : e.hom ≫ H.hom = A.hom ≫ g)
  (hpoint : A.one ≫ e.hom = g ≫ H.one)

def pointedGroupObjectIsoAcrossBaseIso :
    Grp.mk A.toCommGroupSchemeOver.overObj ≅ Grp.mk (H.baseChange g).overObj := by
  letI : IsSeparated (H.baseChange g).hom := by
    change IsSeparated (pullback.snd H.hom g)
    infer_instance
  exact A.pointedGroupObjectIso (H.baseChange g)
    (A.toCommGroupSchemeOver.carrierIsoToActualBaseChange H g e)
    (A.toCommGroupSchemeOver.carrierIsoToActualBaseChange_over H g e hover)
    (A.toCommGroupSchemeOver.carrierIsoToActualBaseChange_point H g e hover hpoint)

theorem pointedGroupObjectIsoAcrossBaseIso_hom_fst :
    (A.pointedGroupObjectIsoAcrossBaseIso H g e hover hpoint).hom.hom.hom.left ≫
      pullback.fst H.hom g = e.hom := by
  simp only [pointedGroupObjectIsoAcrossBaseIso,pointedGroupObjectIso_hom_left]
  exact A.toCommGroupSchemeOver.carrierIsoToActualBaseChange_hom_fst H g e

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.pointedGroupObjectIsoAcrossBaseIso
#print axioms VasiuICM.AbelianSchemeCore.pointedGroupObjectIsoAcrossBaseIso_hom_fst
