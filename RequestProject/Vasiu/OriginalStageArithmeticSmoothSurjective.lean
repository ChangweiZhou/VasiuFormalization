import RequestProject.Vasiu.OriginalCoefficientArithmeticSurjective
import RequestProject.Vasiu.OriginalSaturatedExtensibleOpen
import RequestProject.Vasiu.OriginalPrescribedDrinfeldSurjective
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "originalStageArithmeticMap_smooth"
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "originalStageArithmeticMap_surjective"
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "originalStageArithmeticMap_smooth_flat_surjective"

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem originalStageArithmeticMap_smooth (h3 : IsUnit (3 : R))
    (i : ThreeDivisibleUnitDrinfeldLevel R) : Smooth (originalStageArithmeticMap R i) := by
  let D := originalPrescribedDrinfeldAlgebra R i.val i.property
  letI : Etale D.baseMap := (D.baseMap_finiteEtale i.property).2
  letI : Algebra.Smooth R (CoordinateRing R) := originalCoordinateRing_smooth R h3
  letI : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R)))) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  change Smooth (D.baseMap ≫ _)
  infer_instance

theorem originalStageArithmeticMap_surjective (h3 : IsUnit (3 : R))
    (i : ThreeDivisibleUnitDrinfeldLevel R) : Surjective (originalStageArithmeticMap R i) := by
  let D := originalPrescribedDrinfeldAlgebra R i.val i.property
  letI : Surjective D.baseMap := originalPrescribedDrinfeld_baseMap_surjective R i.property D
  letI : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R)))) :=
    originalCoefficient_arithmetic_surjective R h3
  change Surjective (D.baseMap ≫ _)
  infer_instance

theorem originalStageArithmeticMap_smooth_flat_surjective (h3 : IsUnit (3 : R))
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Smooth (originalStageArithmeticMap R i) ∧ Flat (originalStageArithmeticMap R i) ∧
      Surjective (originalStageArithmeticMap R i) :=
  ⟨originalStageArithmeticMap_smooth R h3 i, originalStageArithmeticMap_flat R h3 i,
    originalStageArithmeticMap_surjective R h3 i⟩
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageArithmeticMap_smooth
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageArithmeticMap_surjective
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageArithmeticMap_smooth_flat_surjective
