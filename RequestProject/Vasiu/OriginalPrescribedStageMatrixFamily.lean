import RequestProject.Vasiu.OriginalMarkedFamilyMatrix
import RequestProject.Vasiu.OriginalPrescribedStageMarkedFamily

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Matrix re-marking at an arbitrary original invertible level. The
full-three matrix is the actual reduction of the same higher-level matrix. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j)
local instance stageMatrixLevel : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩

def originalStageMatrixMarkedFamily (hthree : 3 ∣ j.val)
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val)) : OriginalMarkedFamily D.carrier :=
  (originalStageMarkedFamily R D).matrix (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) A)

def originalStageMatrixFirst (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val)) :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of D.carrier))) (originalStageMarkedFamily R D).family.hom :=
  (originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _)
    (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) A.val

def originalStageMatrixSecond (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val)) :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of D.carrier))) (originalStageMarkedFamily R D).family.hom :=
  (originalStageMarkedFamily R D).family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _)
    (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) A.val

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixMarkedFamily
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixSecond
