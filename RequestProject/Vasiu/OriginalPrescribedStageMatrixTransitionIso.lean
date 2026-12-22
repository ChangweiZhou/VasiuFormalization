import RequestProject.Vasiu.OriginalPrescribedStageMatrixFamily
import RequestProject.Vasiu.OriginalPrescribedStageFamilyMarkedComparison
import RequestProject.Vasiu.GeneralLinearResidueMapComposition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The SAME unchanged original-family transition is the carrier comparison
for arbitrary compatible matrix re-markings. The mod-three equality is
produced from literal higher residue compatibility. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
  (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val))
  (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))

def originalStageMatrixTransitionIso :
    (originalStageMatrixMarkedFamily R E (hthree.trans hij) B).family.carrier ≅
      ((originalStageMatrixMarkedFamily R D hthree A).baseChange
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom).family.carrier :=
  originalStageFamilyBaseChangeIso R hij hthree D E

theorem originalStageMatrixTransition_modThree
    (hAB : Matrix.GeneralLinearGroup.map (ZMod.castHom hij (ZMod i.val)) B = A) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom (hthree.trans hij) (ZMod 3)) B =
      Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) A := by
  calc
    _ = Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3))
      (Matrix.GeneralLinearGroup.map (ZMod.castHom hij (ZMod i.val)) B) :=
      (generalLinearResidueMap_comp hthree hij (hthree.trans hij) B).symm
    _ = _ := congrArg (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3))) hAB

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixTransitionIso
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixTransition_modThree
