import RequestProject.Vasiu.WeierstrassCubicCoefficientCommutativeTriangle
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeStage
import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelRingAction
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeProjection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The original kernel action is literally coefficient-linear. Its SAME native
curve and coefficient projection are retained under its actual ring map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (E : OriginalPrescribedDrinfeldAlgebra R j) (C : drinfeldReductionKernel hij)

theorem originalStageNativeCurve_kernelReindex :
    (originalStageNativeCurve R E).map
      (originalReductionKernelRingMap R hij hthree E C).toRingHom =
      originalStageNativeCurve R E := by
  dsimp only [originalStageNativeCurve]
  rw [WeierstrassCurve.map_map]
  congr 1
  ext x
  exact (originalReductionKernelRingMap R hij hthree E C).commutes x

@[reassoc] theorem originalStageNativeKernelCoefficient_triangle :
    projectiveCoefficientMap (originalStageNativeCurve R E)
      (originalReductionKernelRingMap R hij hthree E C).toRingHom ≫
        originalStageNativeProjection R E =
    eqToHom (congrArg projectiveScheme
      (originalStageNativeCurve_kernelReindex R hij hthree E C)) ≫
        originalStageNativeProjection R E := by
  have hk : (originalReductionKernelRingMap R hij hthree E C).toRingHom.comp
      (algebraMap (CoordinateRing R) E.carrier) =
      algebraMap (CoordinateRing R) E.carrier := by
    ext x
    exact (originalReductionKernelRingMap R hij hthree E C).commutes x
  exact projectiveCoefficientMap_comp_of_comp_eq (universalCurve R)
    (algebraMap (CoordinateRing R) E.carrier)
    (originalReductionKernelRingMap R hij hthree E C).toRingHom
    (algebraMap (CoordinateRing R) E.carrier) hk
    (originalStageNativeCurve_kernelReindex R hij hthree E C)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeKernelCoefficient_triangle

#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeCurve_kernelReindex
