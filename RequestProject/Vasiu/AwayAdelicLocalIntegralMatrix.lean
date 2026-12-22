import RequestProject.Vasiu.AwayAdelicMatrixFiniteBadPlaces
import RequestProject.Vasiu.MatrixUnitSubringLift

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

/-! Outside the actual finite bad-place set, the actual evaluated GL2
matrix lifts to GL2 of the completion-integer ring, with exact map-back.
No local diagonal factorization at the remaining places is assumed. -/
noncomputable section
open scoped RestrictedProduct
namespace VasiuICM
variable (p : ℕ) (hp : p.Prime)
variable (g : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))

def awayAdelicLocalMatrix (v : RationalAwayFromPPlaces p) :
    Matrix.GeneralLinearGroup (Fin 2) (v.1.adicCompletion ℚ) :=
  Matrix.GeneralLinearGroup.map (RestrictedProduct.evalRingHom _ v) g

theorem awayAdelicLocalMatrix_integralLift (v : RationalAwayFromPPlaces p)
    (hval : ∀ a b : Fin 2, (g.val a b) v ∈ v.1.adicCompletionIntegers ℚ)
    (hinv : ∀ a b : Fin 2, ((g⁻¹).val a b) v ∈ v.1.adicCompletionIntegers ℚ) :
    ∃ G : Matrix.GeneralLinearGroup (Fin 2) (v.1.adicCompletionIntegers ℚ),
      Matrix.GeneralLinearGroup.map (v.1.adicCompletionIntegers ℚ).subtype G =
        awayAdelicLocalMatrix p hp g v := by
  let S := (v.1.adicCompletionIntegers ℚ).toSubring
  have hv : ∀ a b, (awayAdelicLocalMatrix p hp g v).val a b ∈ S := hval
  have hi : ∀ a b, ((awayAdelicLocalMatrix p hp g v)⁻¹).val a b ∈ S := by
    intro a b
    simpa only [awayAdelicLocalMatrix, ← map_inv] using! hinv a b
  exact ⟨matrixUnitSubringLift S (awayAdelicLocalMatrix p hp g v) hv hi,
    matrixUnitSubringLift_map S (awayAdelicLocalMatrix p hp g v) hv hi⟩

theorem awayAdelicLocalMatrix_eventually_integralLift :
    ∀ᶠ v : RationalAwayFromPPlaces p in Filter.cofinite,
      ∃ G : Matrix.GeneralLinearGroup (Fin 2) (v.1.adicCompletionIntegers ℚ),
        Matrix.GeneralLinearGroup.map (v.1.adicCompletionIntegers ℚ).subtype G =
          awayAdelicLocalMatrix p hp g v := by
  filter_upwards [awayAdelicMatrix_eventually_integral_inverse p hp g] with v hv
  exact awayAdelicLocalMatrix_integralLift p hp g v hv.1 hv.2

end VasiuICM
#print axioms VasiuICM.awayAdelicLocalMatrix_integralLift
#print axioms VasiuICM.awayAdelicLocalMatrix_eventually_integralLift
