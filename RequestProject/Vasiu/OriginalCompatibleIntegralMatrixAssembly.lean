import RequestProject.Vasiu.OriginalCompatibleLocalMatrixReconstruction
import RequestProject.Vasiu.MatrixUnitPiAssembly

/-! Actual GL2 over the SAME integral product, reconstructed from a coherent
finite-kernel family. Arbitrary-level CRT readback remains a separate theorem. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance (v : RationalAwayFromPPlaces p) :
    Fact (Rat.HeightOneSpectrum.primesEquiv v.val).val.Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v.val).property⟩

def originalCompatibleLocalMatrix
    (c : OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing))
    (v : RationalAwayFromPPlaces p) :
    Matrix.GeneralLinearGroup (Fin 2) (v.val.adicCompletionIntegers ℚ) :=
  (originalCompatibleLocalMatrix_exists p hp hp5 c v).choose

theorem originalCompatibleLocalMatrix_spec
    (c : OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing))
    (v : RationalAwayFromPPlaces p) (k : ℕ) :
    Matrix.GeneralLinearGroup.map
      ((PadicInt.toZModPow k).comp (rationalAwayLocalPadicEquiv p v).toRingHom)
      (originalCompatibleLocalMatrix p hp hp5 c v) =
        originalCompatiblePrimePowerMatrix p hp hp5 c v k :=
  (originalCompatibleLocalMatrix_exists p hp hp5 c v).choose_spec k

def originalCompatibleIntegralMatrix
    (c : OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing)) :
    Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPIntegralProduct p) :=
  matrixUnitPi (fun v : RationalAwayFromPPlaces p => v.val.adicCompletionIntegers ℚ)
    (originalCompatibleLocalMatrix p hp hp5 c)

theorem originalCompatibleIntegralMatrix_eval
    (c : OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing))
    (v : RationalAwayFromPPlaces p) :
    Matrix.GeneralLinearGroup.map
      (Pi.evalRingHom (fun v : RationalAwayFromPPlaces p => v.val.adicCompletionIntegers ℚ) v)
      (originalCompatibleIntegralMatrix p hp hp5 c) = originalCompatibleLocalMatrix p hp hp5 c v :=
  matrixUnitPi_eval _ _ v

end VasiuICM
#print axioms VasiuICM.originalCompatibleLocalMatrix_spec
#print axioms VasiuICM.originalCompatibleIntegralMatrix
#print axioms VasiuICM.originalCompatibleIntegralMatrix_eval
