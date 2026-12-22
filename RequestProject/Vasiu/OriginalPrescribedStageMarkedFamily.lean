import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeStage
import RequestProject.Vasiu.OriginalPrescribedDrinfeldSectionRebaseConstructor
import RequestProject.Vasiu.UniversalNativeMarkedFamily
import RequestProject.Vasiu.OriginalMarkedFamilyBaseChange
import RequestProject.Vasiu.UniversalPrescribedLimitFamily
import RequestProject.Vasiu.ThreePowerSectionTransitionArithmetic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The unchanged original universal family at a prescribed stage, with its
actual identity-base higher marking and produced lower-three readbacks. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)

def originalStageMarkedFamily : OriginalMarkedFamily D.carrier :=
  (OriginalMarkedFamily.universalNativeFamily R).baseChange (algebraMap (CoordinateRing R) D.carrier)

def originalStageIntrinsicSection (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    SchemeHomOver (𝟙 (Spec (.of D.carrier))) (originalStageMarkedFamily R D).family.hom :=
  (universalAbelianScheme R).toCommGroupSchemeOver.baseChangeLiftSection
    (originalStageCoefficientMap R D) (originalStageSectionRebase R D P)

abbrev originalStageIntrinsicFirst := originalStageIntrinsicSection R D D.first
abbrev originalStageIntrinsicSecond := originalStageIntrinsicSection R D D.second

private theorem markedStage_basis_base_eq {S : Type} [CommRing S]
    (G : CommGroupSchemeOver (Spec (.of S))) {T : Scheme}
    (s t : T ⟶ Spec (.of S)) (h : s=t) (n : ℕ)
    (P Q : SchemeHomOver s G.hom) (hb : G.IsDrinfeldBasisOver n s P Q) :
    G.IsDrinfeldBasisOver n t ⟨P.val,P.property.trans h⟩ ⟨Q.val,Q.property.trans h⟩ := by
  subst t
  exact hb

theorem originalStageIntrinsic_basis :
    (originalStageMarkedFamily R D).family.toCommGroupSchemeOver.IsDrinfeldBasisOver i.val
      (𝟙 _) (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) := by
  have hb := markedStage_basis_base_eq (universalAbelianScheme R).toCommGroupSchemeOver
    D.baseMap (originalStageCoefficientMap R D) D.baseMap_eq_spec i.val D.first D.second D.basis
  exact hb.actualBaseChange (universalAbelianScheme R).toCommGroupSchemeOver
    (originalStageCoefficientMap R D) i.val
    (originalStageSectionRebase R D D.first) (originalStageSectionRebase R D D.second)

theorem originalStageIntrinsic_lower_first :
    (originalStageMarkedFamily R D).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (i.val/3) (originalStageIntrinsicFirst R D) = (originalStageMarkedFamily R D).first := by
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  let g := originalStageCoefficientMap R D
  apply G.baseChangeProjectSection_injective_native g
  change G.baseChangeProjectSection g ((G.baseChange g).toAnthropicRelativeGroupLaw.nsmul
    (𝟙 _) (i.val/3) (G.baseChangeLiftSection g (originalStageSectionRebase R D D.first))) =
    G.baseChangeProjectSection g (G.baseChangeLiftSection g
      (schemeHomOverComp g (Category.comp_id g) (universalIntrinsicFirst R)))
  simp only [G.baseChangeProjectSection_nsmul,G.baseChangeProjectSection_lift]
  apply Subtype.ext
  rw [G.native_nsmul_val,originalStageSectionRebase_val]
  have h := D.first_lower
  rw [G.native_nsmul_val] at h
  exact h.trans (congrArg (fun t => t ≫ (universalIntrinsicFirst R).val) D.baseMap_eq_spec)

theorem originalStageIntrinsic_lower_second :
    (originalStageMarkedFamily R D).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (i.val/3) (originalStageIntrinsicSecond R D) = (originalStageMarkedFamily R D).second := by
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  let g := originalStageCoefficientMap R D
  apply G.baseChangeProjectSection_injective_native g
  change G.baseChangeProjectSection g ((G.baseChange g).toAnthropicRelativeGroupLaw.nsmul
    (𝟙 _) (i.val/3) (G.baseChangeLiftSection g (originalStageSectionRebase R D D.second))) =
    G.baseChangeProjectSection g (G.baseChangeLiftSection g
      (schemeHomOverComp g (Category.comp_id g) (universalIntrinsicSecond R)))
  simp only [G.baseChangeProjectSection_nsmul,G.baseChangeProjectSection_lift]
  apply Subtype.ext
  rw [G.native_nsmul_val,originalStageSectionRebase_val]
  have h := D.second_lower
  rw [G.native_nsmul_val] at h
  exact h.trans (congrArg (fun t => t ≫ (universalIntrinsicSecond R).val) D.baseMap_eq_spec)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageIntrinsic_basis
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageIntrinsic_lower_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageIntrinsic_lower_second
