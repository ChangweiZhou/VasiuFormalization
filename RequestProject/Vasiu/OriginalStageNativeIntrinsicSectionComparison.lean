import RequestProject.Vasiu.OriginalPrescribedStageMarkedFamily
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeStageMapEquations

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exact native versus unchanged-stage intrinsic section readbacks. No
rebased section value is reduced to its original morphism here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open WeierstrassCubic
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j)

theorem originalStageIntrinsicSection_native
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    (originalStageIntrinsicSection R D P).val ≫ (originalStageNativeIso R D).hom =
      (originalStageNativeSection R D P).val :=
  (originalStageNativeSection_val R D P).symm

theorem originalStageIntrinsicSection_native_nsmul
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) (k : ℕ) :
    ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) k (originalStageIntrinsicSection R D P)).val ≫ (originalStageNativeIso R D).hom =
    ((projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) k (originalStageNativeSection R D P)).val := by
  simp only [CommGroupSchemeOver.native_nsmul_val]
  change ((originalStageIntrinsicSection R D P).val ≫
    (originalStageAbelianScheme R D).toCommGroupSchemeOver.mulByN k) ≫
    (originalStageNativeIso R D).hom =
    (originalStageNativeSection R D P).val ≫
      (projectiveCommGroupScheme (originalStageNativeCurve R D)).mulByN k
  rw [Category.assoc,originalStageNativeIso_mulByN,← Category.assoc,
    originalStageIntrinsicSection_native]

theorem originalStageNativeSection_nsmul_inverse
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) (k : ℕ) :
    ((projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) k (originalStageNativeSection R D P)).val ≫ (originalStageNativeIso R D).inv =
    ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) k (originalStageIntrinsicSection R D P)).val := by
  rw [← originalStageIntrinsicSection_native_nsmul R D P k,
    Category.assoc,Iso.hom_inv_id,Category.comp_id]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageIntrinsicSection_native
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageIntrinsicSection_native_nsmul
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeSection_nsmul_inverse
