import RequestProject.Vasiu.OriginalPrescribedStageSwapSquareBase
import RequestProject.Vasiu.OriginalPrescribedStageSwapSquareFirst
import RequestProject.Vasiu.OriginalPrescribedStageSwapSquareSecond
import RequestProject.Vasiu.OriginalMarkedClassifierProjectionBaseChange
import RequestProject.Vasiu.OriginalPrescribedDrinfeldPointsExt

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Two actual reclassifications after exchanging the markings recover the
original point. This is not a supplied inverse or a rational-coordinate formula. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)
local instance originalStageSwapInvolutionGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

theorem originalStageSwapMap_involution :
    originalStageSwapMap R D ≫ originalStageSwapMap R D = 𝟙 _ := by
  apply D.points_ext (originalStageSwapMap R D ≫ originalStageSwapMap R D) (𝟙 _)
  · exact (originalStageSwapMap_square_base R D).trans D.baseMap_eq_spec
  · exact (Category.id_comp _).trans D.baseMap_eq_spec
  · rw [Category.id_comp,Category.assoc,(originalStageSwapMap_spec R D).2.1]
    exact (originalStageSwapMap_square_first_readback R D).symm
  · rw [Category.id_comp,Category.assoc,(originalStageSwapMap_spec R D).2.2]
    exact (originalStageSwapMap_square_second_readback R D).symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSwapMap_involution
