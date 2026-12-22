import RequestProject.Vasiu.OriginalCompatiblePrimePowerMatrices
import RequestProject.Vasiu.PadicCompatibleMatrixEquivReconstruction

/-! Actual local GL2 matrices on the ORIGINAL completion-integer carriers,
reconstructed from the original coherent finite-kernel family. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
local instance (p : ℕ) (v : RationalAwayFromPPlaces p) :
    Fact (Rat.HeightOneSpectrum.primesEquiv v.val).val.Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v.val).property⟩

def rationalAwayLocalPadicEquiv (p : ℕ) (v : RationalAwayFromPPlaces p) :
    v.val.adicCompletionIntegers ℚ ≃+* PadicInt (Rat.HeightOneSpectrum.primesEquiv v.val).val := by
  letI : Algebra ℤ (v.val.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  exact (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v.val).toRingEquiv

theorem originalCompatibleLocalMatrix_exists (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (c : OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing))
    (v : RationalAwayFromPPlaces p) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 2) (v.val.adicCompletionIntegers ℚ),
      ∀ k, Matrix.GeneralLinearGroup.map
        ((PadicInt.toZModPow k).comp (rationalAwayLocalPadicEquiv p v).toRingHom) M =
          originalCompatiblePrimePowerMatrix p hp hp5 c v k := by
  letI : Fact (Rat.HeightOneSpectrum.primesEquiv v.val).val.Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v.val).property⟩
  exact padicCompatibleMatrices_overRingEquiv_exists (rationalAwayLocalPadicEquiv p v)
    (originalCompatiblePrimePowerMatrix p hp hp5 c v)
    (fun k => originalCompatiblePrimePowerMatrix_reduce p hp hp5 c v (Nat.le_succ k))

end VasiuICM
#print axioms VasiuICM.rationalAwayLocalPadicEquiv
#print axioms VasiuICM.originalCompatibleLocalMatrix_exists
