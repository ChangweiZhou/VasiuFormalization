import RequestProject.Vasiu.OriginalPrescribedStageFamilyBaseChangeIso
import RequestProject.Vasiu.OriginalPrescribedStageFamilySectionProjections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The canonical unchanged-stage comparison preserves origin and both
ordered level-three markings, and has literal higher-section readbacks. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)

local notation "b" => originalStageFamilyTransitionBase R hij hthree D E
local notation "MD" => originalStageMarkedFamily R D
local notation "ME" => originalStageMarkedFamily R E
local notation "e" => originalStageFamilyBaseChangeIso R hij hthree D E

theorem originalStageFamilyBaseChangeIso_origin :
    (ME).family.one ≫ (e).hom = ((MD).baseChange
      (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom).family.one := by
  have hproj : (ME).family.one ≫
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R E) =
      b ≫ (MD).family.one ≫
        pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) := by
    change ((universalAbelianScheme R).baseChange (originalStageCoefficientMap R E)).one ≫ _ =
      b ≫ ((universalAbelianScheme R).baseChange (originalStageCoefficientMap R D)).one ≫ _
    rw [(universalAbelianScheme R).baseChange_one_comp_fst,
      (universalAbelianScheme R).baseChange_one_comp_fst,
      originalStageFamilyTransition_coefficient,Category.assoc]
  exact (directIteratedCartesianIso_section (universalAbelianScheme R).hom
    (originalStageCoefficientMap R D) b (originalStageCoefficientMap R E)
    (originalStageFamilyTransition_coefficient R hij hthree D E)
    (ME).family.one (ME).family.one_hom (MD).family.one (MD).family.one_hom hproj).trans
      (AbelianSchemeCore.sectionBaseChangeLift_originalOne (MD).family b)

theorem originalStageFamilyBaseChangeIso_first :
    (ME).first.val ≫ (e).hom = ((MD).baseChange
      (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom).first.val := by
  apply originalStageFamilyBaseChangeIso_section R hij hthree D E (MD).first (ME).first
  rw [originalStageMarkedFamily_first_projection,originalStageMarkedFamily_first_projection,
    originalStageFamilyTransition_coefficient,Category.assoc]

theorem originalStageFamilyBaseChangeIso_second :
    (ME).second.val ≫ (e).hom = ((MD).baseChange
      (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom).second.val := by
  apply originalStageFamilyBaseChangeIso_section R hij hthree D E (MD).second (ME).second
  rw [originalStageMarkedFamily_second_projection,originalStageMarkedFamily_second_projection,
    originalStageFamilyTransition_coefficient,Category.assoc]

theorem originalStageFamilyBaseChangeIso_intrinsicFirst :
    ((ME).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _)
      (j.val/i.val) (originalStageIntrinsicFirst R E)).val ≫ (e).hom =
    ((MD).family.localMarkedLiftSection b (originalStageIntrinsicFirst R D)).val := by
  apply originalStageFamilyBaseChangeIso_section R hij hthree D E
  rw [originalStageIntrinsicSection_nsmul_projection,originalStageIntrinsicSection_projection]
  change _ = Spec.map (CommRingCat.ofHom
    (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom) ≫ D.first.val
  rw [originalPrescribedDrinfeldTransition_spec]
  exact (originalPrescribedDrinfeldTransitionMap_first R hij hthree D E).symm

theorem originalStageFamilyBaseChangeIso_intrinsicSecond :
    ((ME).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _)
      (j.val/i.val) (originalStageIntrinsicSecond R E)).val ≫ (e).hom =
    ((MD).family.localMarkedLiftSection b (originalStageIntrinsicSecond R D)).val := by
  apply originalStageFamilyBaseChangeIso_section R hij hthree D E
  rw [originalStageIntrinsicSection_nsmul_projection,originalStageIntrinsicSection_projection]
  change _ = Spec.map (CommRingCat.ofHom
    (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom) ≫ D.second.val
  rw [originalPrescribedDrinfeldTransition_spec]
  exact (originalPrescribedDrinfeldTransitionMap_second R hij hthree D E).symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageFamilyBaseChangeIso_origin
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageFamilyBaseChangeIso_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageFamilyBaseChangeIso_second
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageFamilyBaseChangeIso_intrinsicFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageFamilyBaseChangeIso_intrinsicSecond
