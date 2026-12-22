import RequestProject.Vasiu.OriginalComplementaryStageNativeComparison
import RequestProject.Vasiu.OriginalStageNativeIntrinsicSectionComparison

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual return from the complementary final quotient to the unchanged
original finite-stage family, with its literal higher-section readbacks. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  {j : UnitDrinfeldLevel R} (D : OriginalPrescribedDrinfeldAlgebra R j)
local instance originalComplementaryReturnNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance originalComplementaryReturnGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d) (hj : j.val=d*(3*(d*N)))

def originalComplementaryStageReturnIso :=
  originalComplementaryStageNativeIso R D d N hd hj ≪≫ (originalStageNativeIso R D).symm

theorem originalComplementaryStageReturnIso_over :
    (originalComplementaryStageReturnIso R D d N hd hj).hom ≫
        (originalStageMarkedFamily R D).family.hom =
      (originalComplementaryStageFinalFamily R D d N hd hj).family.hom := by
  have hi : (originalStageNativeIso R D).inv ≫ (originalStageMarkedFamily R D).family.hom =
      structureMorphism (originalStageNativeCurve R D) := by
    change (originalStageNativeIso R D).inv ≫ (originalStageAbelianScheme R D).hom = _
    rw [← originalStageNativeIso_over,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
  rw [originalComplementaryStageReturnIso,Iso.trans_hom,Iso.symm_hom,Category.assoc,hi]
  exact (originalComplementaryStageNativeIso_pointed R D d N hd hj).1

theorem originalComplementaryStageReturnIso_origin :
    (originalComplementaryStageFinalFamily R D d N hd hj).family.one ≫
        (originalComplementaryStageReturnIso R D d N hd hj).hom =
      (originalStageMarkedFamily R D).family.one := by
  rw [originalComplementaryStageReturnIso,Iso.trans_hom,Iso.symm_hom,← Category.assoc,
    (originalComplementaryStageNativeIso_pointed R D d N hd hj).2]
  change yOriginSection (originalStageNativeCurve R D) ≫ (originalStageNativeIso R D).inv = _
  rw [← originalStageNativeIso_origin,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rfl

theorem originalComplementaryStageReturnIso_higher_first :
    (originalComplementaryStageHigherFirst R D d N hd hj).val ≫
        (originalComplementaryStageReturnIso R D d N hd hj).hom =
    ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (d*d) (originalStageIntrinsicFirst R D)).val := by
  rw [originalComplementaryStageReturnIso,Iso.trans_hom,Iso.symm_hom,← Category.assoc,
    originalComplementaryStageNativeIso_higher_first]
  exact originalStageNativeSection_nsmul_inverse R D D.first (d*d)

theorem originalComplementaryStageReturnIso_higher_second :
    (originalComplementaryStageHigherSecond R D d N hd hj).val ≫
        (originalComplementaryStageReturnIso R D d N hd hj).hom =
    ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (d*d) (originalStageIntrinsicSecond R D)).val := by
  rw [originalComplementaryStageReturnIso,Iso.trans_hom,Iso.symm_hom,← Category.assoc,
    originalComplementaryStageNativeIso_higher_second]
  exact originalStageNativeSection_nsmul_inverse R D D.second (d*d)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStageReturnIso_over
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStageReturnIso_origin
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStageReturnIso_higher_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStageReturnIso_higher_second
