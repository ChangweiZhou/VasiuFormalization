import RequestProject.Vasiu.OriginalPrescribedDrinfeldBasisClassifier
import RequestProject.Vasiu.OriginalPrescribedDrinfeldPointsExt
import RequestProject.Vasiu.OriginalThreeDivisibleDrinfeldLevels
import RequestProject.Vasiu.IntegralUniversalIntrinsicDrinfeldBasis

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The original prescribed level-three stage IS its
original coefficient base. The inverse is produced by the checked intrinsic
basis classifier; both inverse laws use the genuine prescribed-point laws. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (D : OriginalPrescribedDrinfeldAlgebra R (originalUnitDrinfeldLevelThree R).val)

 theorem originalPrescribedLevelThree_first :
    D.first.val = D.baseMap ≫ (universalIntrinsicFirst R).val := by
  have h := D.first_lower
  norm_num only [originalUnitDrinfeldLevelThree] at h
  change (((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw).nsmul
    D.baseMap 1 D.first).val = _ at h
  simpa only [RelativeGroupLaw.nsmul_one_apply] using! h

 theorem originalPrescribedLevelThree_second :
    D.second.val = D.baseMap ≫ (universalIntrinsicSecond R).val := by
  have h := D.second_lower
  norm_num only [originalUnitDrinfeldLevelThree] at h
  change (((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw).nsmul
    D.baseMap 1 D.second).val = _ at h
  simpa only [RelativeGroupLaw.nsmul_one_apply] using! h

 theorem originalPrescribedLevelThree_exists_inverse :
    ∃ s : Spec (.of (CoordinateRing R)) ⟶ Spec (.of D.carrier),
      s ≫ D.baseMap = 𝟙 _ ∧
      s ≫ D.first.val = (universalIntrinsicFirst R).val ∧
      s ≫ D.second.val = (universalIntrinsicSecond R).val := by
  let g := Spec.map (CommRingCat.ofHom
    (algebraMap (CoordinateRing R) (CoordinateRing R)))
  have hg : g = 𝟙 (Spec (.of (CoordinateRing R))) := by simp [g]
  let P : SchemeHomOver g (universalAbelianScheme R).hom :=
    ⟨(universalIntrinsicFirst R).val, (universalIntrinsicFirst R).property.trans hg.symm⟩
  let Q : SchemeHomOver g (universalAbelianScheme R).hom :=
    ⟨(universalIntrinsicSecond R).val, (universalIntrinsicSecond R).property.trans hg.symm⟩
  have hb : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver
      3 g P Q := by
    exact (AnthropicBasisRepresentationAux.isDrinfeldBasisOver_congr
      (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw
      3 hg P Q (universalIntrinsicFirst R) (universalIntrinsicSecond R) rfl rfl).mpr
        (universalIntrinsic_isDrinfeldBasis R)
  have hP : (((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw).nsmul
      g 1 P).val = g ≫ (universalIntrinsicFirst R).val := by
    simp only [RelativeGroupLaw.nsmul_one_apply, hg, Category.id_comp]
    rfl

  have hQ : (((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw).nsmul
      g 1 Q).val = g ≫ (universalIntrinsicSecond R).val := by
    simp only [RelativeGroupLaw.nsmul_one_apply, hg, Category.id_comp]
    rfl

  obtain ⟨s, hs, hsP, hsQ⟩ :=
    exists_originalPrescribedDrinfeld_point_of_basis R (CoordinateRing R) D P Q hb
      (by simpa only [originalUnitDrinfeldLevelThree] using! hP)
      (by simpa only [originalUnitDrinfeldLevelThree] using! hQ)
  exact ⟨s, hs.trans hg, hsP, hsQ⟩

 def originalPrescribedLevelThreeBaseInverse :
    Spec (.of (CoordinateRing R)) ⟶ Spec (.of D.carrier) :=
  Classical.choose (originalPrescribedLevelThree_exists_inverse R D)

 theorem originalPrescribedLevelThreeBaseInverse_spec :
    originalPrescribedLevelThreeBaseInverse R D ≫ D.baseMap = 𝟙 _ ∧
    originalPrescribedLevelThreeBaseInverse R D ≫ D.first.val = (universalIntrinsicFirst R).val ∧
    originalPrescribedLevelThreeBaseInverse R D ≫ D.second.val = (universalIntrinsicSecond R).val :=
  Classical.choose_spec (originalPrescribedLevelThree_exists_inverse R D)

 theorem originalPrescribedLevelThreeBase_hom_inv :
    D.baseMap ≫ originalPrescribedLevelThreeBaseInverse R D = 𝟙 _ := by
  obtain ⟨hs, hsP, hsQ⟩ := originalPrescribedLevelThreeBaseInverse_spec R D
  apply D.points_ext (D.baseMap ≫ originalPrescribedLevelThreeBaseInverse R D) (𝟙 _)
  · rw [Category.assoc, hs, Category.comp_id, D.baseMap_eq_spec]
  · rw [Category.id_comp, D.baseMap_eq_spec]
  · rw [Category.assoc, hsP, Category.id_comp, originalPrescribedLevelThree_first R D]
  · rw [Category.assoc, hsQ, Category.id_comp, originalPrescribedLevelThree_second R D]

 def originalPrescribedLevelThreeBaseIso :
    Spec (.of D.carrier) ≅ Spec (.of (CoordinateRing R)) where
  hom := D.baseMap
  inv := originalPrescribedLevelThreeBaseInverse R D
  hom_inv_id := originalPrescribedLevelThreeBase_hom_inv R D
  inv_hom_id := (originalPrescribedLevelThreeBaseInverse_spec R D).1

 theorem originalPrescribedLevelThree_baseMap_isIso : IsIso D.baseMap := by
  change IsIso (originalPrescribedLevelThreeBaseIso R D).hom
  infer_instance

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLevelThreeBaseIso
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLevelThree_baseMap_isIso
