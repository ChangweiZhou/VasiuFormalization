import RequestProject.Vasiu.OriginalComplementaryStageReturnIso
import RequestProject.Vasiu.NativeSectionNestedMultiple

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual complementary return carries the full-three markings to
the original stage markings, by the proved d² higher readbacks and the
literal original j/3 lowering law. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  {j : UnitDrinfeldLevel R} (D : OriginalPrescribedDrinfeldAlgebra R j)
local instance originalComplementaryReturnMarksNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance originalComplementaryReturnMarksGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d) (hj : j.val=d*(3*(d*N)))

include hj in
theorem originalComplementaryStage_lowerIndex : j.val/3=N*(d*d) := by
  rw [hj,show d*(3*(d*N))=3*(N*(d*d)) by ring]
  simp

theorem originalComplementaryStageReturnIso_first :
    (originalComplementaryStageFinalFamily R D d N hd hj).first.val ≫
        (originalComplementaryStageReturnIso R D d N hd hj).hom =
      (originalStageMarkedFamily R D).first.val := by
  have h := cyclicComplementaryComparisonIso_marked_first R (originalStageNativeCurve R D) d N hd
    (originalStageNative_cyclicUpper_isUnit R D d (d*N) hj)
    (originalStageNativeFirst R D) (originalStageNativeSecond R D)
    (originalStageNative_cyclicUpper_basis R D d (d*N) hj)
  rw [CommGroupSchemeOver.native_nsmul_nested_product] at h
  change (originalComplementaryStageFinalFamily R D d N hd hj).first.val ≫
    (originalComplementaryStageNativeIso R D d N hd hj).hom = _ at h
  rw [originalComplementaryStageReturnIso,Iso.trans_hom,Iso.symm_hom,← Category.assoc,h]
  rw [originalStageNativeSection_nsmul_inverse]
  rw [← originalComplementaryStage_lowerIndex R d N hj]
  exact congrArg Subtype.val (originalStageIntrinsic_lower_first R D)

theorem originalComplementaryStageReturnIso_second :
    (originalComplementaryStageFinalFamily R D d N hd hj).second.val ≫
        (originalComplementaryStageReturnIso R D d N hd hj).hom =
      (originalStageMarkedFamily R D).second.val := by
  have h := cyclicComplementaryComparisonIso_marked_second R (originalStageNativeCurve R D) d N hd
    (originalStageNative_cyclicUpper_isUnit R D d (d*N) hj)
    (originalStageNativeFirst R D) (originalStageNativeSecond R D)
    (originalStageNative_cyclicUpper_basis R D d (d*N) hj)
  rw [CommGroupSchemeOver.native_nsmul_nested_product] at h
  change (originalComplementaryStageFinalFamily R D d N hd hj).second.val ≫
    (originalComplementaryStageNativeIso R D d N hd hj).hom = _ at h
  rw [originalComplementaryStageReturnIso,Iso.trans_hom,Iso.symm_hom,← Category.assoc,h]
  rw [originalStageNativeSection_nsmul_inverse]
  rw [← originalComplementaryStage_lowerIndex R d N hj]
  exact congrArg Subtype.val (originalStageIntrinsic_lower_second R D)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStage_lowerIndex
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStageReturnIso_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStageReturnIso_second
