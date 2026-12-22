import RequestProject.Vasiu.OriginalSaturatedCanonicalPatchMaps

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

/-- The two literal localization routes to the original full scheme coincide. -/
theorem fullPair_routes (a b : C.Index) :
    Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (C.element a) (C.element b))) ≫
      C.fullPatchMap b =
    Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (C.element a) (C.element b))) ≫
      C.fullPatchMap a := by
  have h : (actualLocalizedFullProductRight R i (C.element a) (C.element b)).comp
      (algebraMap (originalPrescribedDrinfeldLimitRing R)
        (actualLocalizedFullRing R i (C.element b))) =
    (actualLocalizedFullProductLeft R i (C.element a) (C.element b)).comp
      (algebraMap (originalPrescribedDrinfeldLimitRing R)
        (actualLocalizedFullRing R i (C.element a))) := by
    apply RingHom.ext
    intro x
    exact (actualLocalizedFullProductRight_numerator R i (C.element a) (C.element b) x).trans
      (actualLocalizedFullProductLeft_numerator R i (C.element a) (C.element b) x).symm
  dsimp only [fullPatchMap]
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h

theorem originalPair_right (a b : C.Index) :
    Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (C.element a) (C.element b))) ≫
      C.originalPatchMap b = C.originalPairMap a b := by
  apply (cancel_mono O.ι).mp
  change (Spec.map (CommRingCat.ofHom
      (actualLocalizedFullProductRight R i (C.element a) (C.element b))) ≫ C.originalPatchMap b) ≫ O.ι =
    (Spec.map (CommRingCat.ofHom
      (actualLocalizedFullProductLeft R i (C.element a) (C.element b))) ≫ C.originalPatchMap a) ≫ O.ι
  rw [Category.assoc,Category.assoc,C.originalPatchMap_fac,C.originalPatchMap_fac]
  exact C.fullPair_routes a b

end OriginalSaturatedPrincipalCover
end VasiuICM.StandardModularUniversalProjectiveCurve
