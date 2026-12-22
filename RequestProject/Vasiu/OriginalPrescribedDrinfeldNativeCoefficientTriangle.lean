import RequestProject.Vasiu.WeierstrassCubicCoefficientCommutativeTriangle
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeCurveTransition
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeProjection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual scalar transition square for the original finite-stage native
curves. Only the original algebra transition and its literal curve equality
occur; no replacement family or coefficient marking is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)

@[reassoc] theorem originalStageNativeCoefficient_triangle :
    projectiveCoefficientMap (originalStageNativeCurve R D)
      (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom ≫
        originalStageNativeProjection R D =
    eqToHom (congrArg projectiveScheme
      (originalStageNativeCurve_transition R hij hthree D E)) ≫
        originalStageNativeProjection R E := by
  have hk : (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.comp
      (algebraMap (CoordinateRing R) D.carrier) =
      algebraMap (CoordinateRing R) E.carrier := by
    ext x
    exact (originalPrescribedDrinfeldTransition R hij hthree D E).commutes x
  exact projectiveCoefficientMap_comp_of_comp_eq (universalCurve R)
    (algebraMap (CoordinateRing R) D.carrier)
    (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom
    (algebraMap (CoordinateRing R) E.carrier) hk
    (originalStageNativeCurve_transition R hij hthree D E)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeCoefficient_triangle
