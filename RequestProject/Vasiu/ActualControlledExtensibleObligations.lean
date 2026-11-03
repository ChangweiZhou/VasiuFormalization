import RequestProject.Reuse.FlatExtensiblePreimage
import RequestProject.Vasiu.ActualControlledStageFlatArithmetic
import RequestProject.Vasiu.OriginalControlledFullStageMap
import RequestProject.Vasiu.OriginalActualStageProjectionFpqc

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open ICMGeometry
variable (R : Type) [CommRing R] (h3 : IsUnit (3 : R))
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (U : (originalPrescribedDrinfeldLimitScheme R).Opens)
  (hgen : Set.range (genericFibreProj (originalFullArithmeticMap R)).base ⊆ U)
  (hcodim : ∀ x : originalPrescribedDrinfeldLimitScheme R, x ∉ U →
    (2 : WithBot ℕ∞) ≤ ringKrullDim ((originalPrescribedDrinfeldLimitScheme R).presheaf.stalk x))

include h3 hgen hcodim in
theorem actualControlledStageOpen_extensible_obligations (j : Under i) :
    Flat (originalStageArithmeticMap R j.right) ∧
    Set.range (genericFibreProj (originalStageArithmeticMap R j.right)).base ⊆
      (actualControlledStageOpen R i U j : Set (Spec (.of (actualStageRing R j.right)))) ∧
    (∀ y : Spec (.of (actualStageRing R j.right)),
      y ∉ actualControlledStageOpen R i U j →
      (2 : WithBot ℕ∞) ≤ ringKrullDim
        ((Spec (.of (actualStageRing R j.right))).presheaf.stalk y)) := by
  have h := originalSaturatedStageOpen_extensible_obligations R h3 i U hgen hcodim
  refine ⟨originalStageArithmeticMap_flat R h3 j.right, ?_, ?_⟩
  · have hg := genericFibre_subset_preimage (actualControlledStageMap R i j)
      (originalStageArithmeticMap R i) (originalSaturatedStageOpen R i U) h.2.1
    rw [actualControlledStageMap_arithmetic_over] at hg
    exact hg
  · exact flatSpecPreimage_codim_two
      ((originalPrescribedDrinfeldRingDiagram R).map j.hom).hom
      (actualControlledStageMap_flat R i j) _ h.2.2.1

include h3 hgen hcodim in
theorem originalControlledFullOpen_extensible_obligations :
    Flat (originalFullArithmeticMap R) ∧
    Set.range (genericFibreProj (originalFullArithmeticMap R)).base ⊆
      originalControlledFullOpen R i U ∧
    (∀ x : originalPrescribedDrinfeldLimitScheme R,
      x ∉ originalControlledFullOpen R i U →
      (2 : WithBot ℕ∞) ≤ ringKrullDim
        ((originalPrescribedDrinfeldLimitScheme R).presheaf.stalk x)) ∧
    originalControlledFullOpen R i U ≤ U := by
  have h := originalSaturatedStageOpen_extensible_obligations R h3 i U hgen hcodim
  letI : Flat (originalPrescribedDrinfeldLimitProjection R i) :=
    (originalPrescribedLimitProjection_fpqc R i).1
  letI : Flat (originalStageArithmeticMap R i) := h.1
  refine ⟨?_, ?_, ?_, originalControlledFullOpen_subset R i U⟩
  · rw [← originalProjection_arithmetic_over R i]
    infer_instance
  · have hg := genericFibre_subset_preimage (originalPrescribedDrinfeldLimitProjection R i)
      (originalStageArithmeticMap R i) (originalSaturatedStageOpen R i U) h.2.1
    rw [originalProjection_arithmetic_over] at hg
    exact hg
  · exact flatSpecPreimage_codim_two (originalPrescribedLevelToLimitRing R i)
      (originalPrescribedLimitProjection_fpqc R i).1 _ h.2.2.1
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualControlledStageOpen_extensible_obligations
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalControlledFullOpen_extensible_obligations
