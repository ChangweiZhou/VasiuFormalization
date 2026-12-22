import RequestProject.Vasiu.OriginalPrescribedAffineClassifierOver
import RequestProject.Vasiu.MarkedCoefficientBasisReceiver
import RequestProject.Vasiu.OriginalUniversalCoefficientNativeIso
import RequestProject.Vasiu.AwayRationalPrescribedDrinfeldDiagram
import RequestProject.Vasiu.OriginalGenericBaseRatEquiv

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The produced forward classifier comparison to the ORIGINAL integral stage.
This is not yet the inverse or the assertion that the resulting square is cartesian. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
variable {i : UnitDrinfeldLevel R} {j : UnitDrinfeldLevel S}
  (DR : OriginalPrescribedDrinfeldAlgebra R i) (DS : OriginalPrescribedDrinfeldAlgebra S j)
  (hn : i.val = j.val)

/-- Actual carrier projection of the constructed native universal-family iso. -/
def originalUniversalCoefficientMap :
    (universalAbelianScheme S).carrier ⟶ (universalAbelianScheme R).carrier :=
  (universalMarkedPresentation R).coefficientCarrierMap (coordMap R S)
    (universalMarkedPresentation S) (universalMarkedPresentation_map R S)

@[reassoc] theorem originalUniversalCoefficientMap_first :
    (universalIntrinsicFirst S).val ≫ originalUniversalCoefficientMap R S =
      Spec.map (CommRingCat.ofHom (coordMap R S)) ≫ (universalIntrinsicFirst R).val := by
  simpa only [universalIntrinsicFirst_val] using!
    (universalMarkedPresentation R).coefficientCarrierMap_first (coordMap R S)
      (universalMarkedPresentation S) (universalMarkedPresentation_map R S)

@[reassoc] theorem originalUniversalCoefficientMap_second :
    (universalIntrinsicSecond S).val ≫ originalUniversalCoefficientMap R S =
      Spec.map (CommRingCat.ofHom (coordMap R S)) ≫ (universalIntrinsicSecond R).val := by
  simpa only [universalIntrinsicSecond_val] using!
    (universalMarkedPresentation R).coefficientCarrierMap_second (coordMap R S)
      (universalMarkedPresentation S) (universalMarkedPresentation_map R S)

include hn in
 theorem existsUnique_originalPrescribedCoefficientStageMap :
    ∃! l : Spec (.of DS.carrier) ⟶ Spec (.of DR.carrier),
      l ≫ DR.baseMap = DS.baseMap ≫ Spec.map (CommRingCat.ofHom (coordMap R S)) ∧
      l ≫ DR.first.val = DS.first.val ≫ originalUniversalCoefficientMap R S ∧
      l ≫ DR.second.val = DS.second.val ≫ originalUniversalCoefficientMap R S := by
  let P := (universalMarkedPresentation R).coefficientProjectSection (coordMap R S)
    (universalMarkedPresentation S) (universalMarkedPresentation_map R S) DS.baseMap DS.first
  let Q := (universalMarkedPresentation R).coefficientProjectSection (coordMap R S)
    (universalMarkedPresentation S) (universalMarkedPresentation_map R S) DS.baseMap DS.second
  have hb : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver i.val
      (DS.baseMap ≫ Spec.map (CommRingCat.ofHom (coordMap R S))) P Q := by
    rw [hn]
    exact ((universalMarkedPresentation R).coefficientProjectSection_basis_iff (coordMap R S)
      (universalMarkedPresentation S) (universalMarkedPresentation_map R S)
      DS.baseMap j.val DS.first DS.second).mp DS.basis
  have hP : ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (DS.baseMap ≫ Spec.map (CommRingCat.ofHom (coordMap R S))) (i.val / 3) P).val =
      (DS.baseMap ≫ Spec.map (CommRingCat.ofHom (coordMap R S))) ≫
        (universalIntrinsicFirst R).val := by
    rw [hn]
    calc
      _ = ((universalAbelianScheme S).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
          DS.baseMap (j.val / 3) DS.first).val ≫ originalUniversalCoefficientMap R S :=
        ((universalMarkedPresentation R).coefficientProjectSection_nsmul (coordMap R S)
          (universalMarkedPresentation S) (universalMarkedPresentation_map R S)
          DS.baseMap (j.val / 3) DS.first).symm
      _ = (DS.baseMap ≫ (universalIntrinsicFirst S).val) ≫ originalUniversalCoefficientMap R S := by
        rw [DS.first_lower]
      _ = _ := by rw [Category.assoc, originalUniversalCoefficientMap_first, Category.assoc]
  have hQ : ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (DS.baseMap ≫ Spec.map (CommRingCat.ofHom (coordMap R S))) (i.val / 3) Q).val =
      (DS.baseMap ≫ Spec.map (CommRingCat.ofHom (coordMap R S))) ≫
        (universalIntrinsicSecond R).val := by
    rw [hn]
    calc
      _ = ((universalAbelianScheme S).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
          DS.baseMap (j.val / 3) DS.second).val ≫ originalUniversalCoefficientMap R S :=
        ((universalMarkedPresentation R).coefficientProjectSection_nsmul (coordMap R S)
          (universalMarkedPresentation S) (universalMarkedPresentation_map R S)
          DS.baseMap (j.val / 3) DS.second).symm
      _ = (DS.baseMap ≫ (universalIntrinsicSecond S).val) ≫ originalUniversalCoefficientMap R S := by
        rw [DS.second_lower]
      _ = _ := by rw [Category.assoc, originalUniversalCoefficientMap_second, Category.assoc]
  exact existsUnique_originalPrescribed_point_of_basis_over R DR DS.carrier
    (DS.baseMap ≫ Spec.map (CommRingCat.ofHom (coordMap R S))) P Q hb hP hQ

def originalPrescribedCoefficientStageMap : Spec (.of DS.carrier) ⟶ Spec (.of DR.carrier) :=
  Classical.choose (existsUnique_originalPrescribedCoefficientStageMap R S DR DS hn)

theorem originalPrescribedCoefficientStageMap_spec :
    originalPrescribedCoefficientStageMap R S DR DS hn ≫ DR.baseMap =
      DS.baseMap ≫ Spec.map (CommRingCat.ofHom (coordMap R S)) ∧
    originalPrescribedCoefficientStageMap R S DR DS hn ≫ DR.first.val =
      DS.first.val ≫ originalUniversalCoefficientMap R S ∧
    originalPrescribedCoefficientStageMap R S DR DS hn ≫ DR.second.val =
      DS.second.val ≫ originalUniversalCoefficientMap R S :=
  (Classical.choose_spec (existsUnique_originalPrescribedCoefficientStageMap R S DR DS hn)).1
end VasiuICM.StandardModularUniversalProjectiveCurve

namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularLevelThreeGenericScheme
variable (p : ℕ) (hp : p.Prime)
local instance : Algebra (basePrime p hp).localRing ℚ := (localRingToRat p hp).toAlgebra
variable (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)

/-- Concrete specialization: rational stage chosen independently over ℚ,
original integral stage unchanged, and both exact markings retained by spec. -/
def awayOriginalRationalPrescribedStageMap :
    Spec (.of (originalPrescribedDrinfeldAlgebra ℚ
      (originalIndexToRational (basePrime p hp).localRing i).val
      (originalIndexToRational (basePrime p hp).localRing i).property).carrier) ⟶
    Spec (.of (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) :=
  originalPrescribedCoefficientStageMap (basePrime p hp).localRing ℚ
    (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property)
    (originalPrescribedDrinfeldAlgebra ℚ
      (originalIndexToRational (basePrime p hp).localRing i).val
      (originalIndexToRational (basePrime p hp).localRing i).property) rfl
end VasiuICM
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.existsUnique_originalPrescribedCoefficientStageMap
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedCoefficientStageMap_spec
#print axioms VasiuICM.awayOriginalRationalPrescribedStageMap
