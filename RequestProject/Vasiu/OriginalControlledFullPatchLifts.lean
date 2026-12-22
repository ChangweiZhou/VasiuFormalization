import RequestProject.Vasiu.OriginalControlledFullPatchRange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {O : (originalPrescribedDrinfeldLimitScheme R).Opens}
namespace OriginalSaturatedPrincipalCover
variable (C : OriginalSaturatedPrincipalCover R i O)

def controlledFullPatchMap (a : C.Index) :
    Spec (.of (actualLocalizedFullRing R i (C.element a))) ⟶ originalControlledFullOpen R i O :=
  IsOpenImmersion.lift (originalControlledFullOpen R i O).ι (C.fullPatchMap a)
    (by rw [Scheme.Opens.range_ι]; exact C.fullPatch_range_subset_controlled a)

theorem controlledFullPatchMap_fac (a : C.Index) :
    C.controlledFullPatchMap a ≫ (originalControlledFullOpen R i O).ι = C.fullPatchMap a :=
  IsOpenImmersion.lift_fac _ _ _

theorem controlledFullPatchMap_original (a : C.Index) :
    C.controlledFullPatchMap a ≫ originalControlledFullInclusion R i O = C.originalPatchMap a := by
  apply (cancel_mono O.ι).mp
  rw [Category.assoc,originalControlledFullInclusion_fac,C.controlledFullPatchMap_fac,C.originalPatchMap_fac]

theorem controlledFullPatchMap_open (a : C.Index) : IsOpenImmersion (C.controlledFullPatchMap a) := by
  letI : IsOpenImmersion (C.fullPatchMap a) := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i (C.element a)))))
    infer_instance
  letI : IsOpenImmersion (C.controlledFullPatchMap a ≫ (originalControlledFullOpen R i O).ι) := by
    rw [C.controlledFullPatchMap_fac]
    infer_instance
  exact IsOpenImmersion.of_comp (C.controlledFullPatchMap a) (originalControlledFullOpen R i O).ι

end OriginalSaturatedPrincipalCover
end VasiuICM.StandardModularUniversalProjectiveCurve
