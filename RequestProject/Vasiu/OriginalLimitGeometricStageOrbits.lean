import RequestProject.Vasiu.OriginalPrescribedDrinfeldGeometricKernelOrbit
import RequestProject.Vasiu.OriginalCompatibleKernelLimitMaps

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual finite-stage unique orbits of two geometric points of the literal
limit having equal level-three projection. No independent bases are supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K]
variable (u v : Spec (CommRingCat.of K) ⟶ originalPrescribedDrinfeldLimitScheme R)

theorem originalLimit_projection_three_eq_of_projection_eq
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (hi : u ≫ originalPrescribedDrinfeldLimitProjection R i =
      v ≫ originalPrescribedDrinfeldLimitProjection R i) :
    u ≫ originalPrescribedDrinfeldLimitProjection R (originalUnitDrinfeldLevelThree R) =
      v ≫ originalPrescribedDrinfeldLimitProjection R (originalUnitDrinfeldLevelThree R) := by
  have hh := congrArg (fun f => f ≫ originalPrescribedDrinfeldTransitionMap R
    (i := (originalUnitDrinfeldLevelThree R).val) i.property (dvd_refl 3)
    (originalPrescribedDrinfeldAlgebra R (originalUnitDrinfeldLevelThree R).val (dvd_refl 3))
    (originalPrescribedDrinfeldAlgebra R i.val i.property)) hi
  try dsimp only at hh
  have hc := originalPrescribedDrinfeldLimitProjection_compat R
    (i := originalUnitDrinfeldLevelThree R) (j := i) i.property
  simp only [Category.assoc] at hh
  rw [hc] at hh
  exact hh

theorem originalLimit_geometric_stage_unique_orbit
    (hu : u ≫ originalPrescribedDrinfeldLimitBase R =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)))
    (hv : v ≫ originalPrescribedDrinfeldLimitBase R =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)))
    (h3 : u ≫ originalPrescribedDrinfeldLimitProjection R (originalUnitDrinfeldLevelThree R) =
      v ≫ originalPrescribedDrinfeldLimitProjection R (originalUnitDrinfeldLevelThree R))
    (j : ThreeDivisibleUnitDrinfeldLevel R) :
    ∃! C : OriginalThreeKernel R j,
      (u ≫ originalPrescribedDrinfeldLimitProjection R j) ≫
        originalReductionKernelMap R (i := (originalUnitDrinfeldLevelThree R).val)
          j.property (dvd_refl 3) (originalPrescribedDrinfeldAlgebra R j.val j.property) C =
      v ≫ originalPrescribedDrinfeldLimitProjection R j := by
  apply originalPrescribedDrinfeld_geometric_unique_kernel_orbit R K
    (i := (originalUnitDrinfeldLevelThree R).val) j.property (dvd_refl 3)
    (originalPrescribedDrinfeldAlgebra R (originalUnitDrinfeldLevelThree R).val (dvd_refl 3))
    (originalPrescribedDrinfeldAlgebra R j.val j.property)
  · rw [Category.assoc,originalPrescribedDrinfeldLimitProjection_over]
    exact hu
  · rw [Category.assoc,originalPrescribedDrinfeldLimitProjection_over]
    exact hv
  · have hc := originalPrescribedDrinfeldLimitProjection_compat R
      (i := originalUnitDrinfeldLevelThree R) (j := j) j.property
    simp only [Category.assoc]
    rw [hc]
    exact h3

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalLimit_projection_three_eq_of_projection_eq
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalLimit_geometric_stage_unique_orbit
