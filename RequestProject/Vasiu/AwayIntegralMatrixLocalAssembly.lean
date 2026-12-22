import RequestProject.Vasiu.MatrixUnitPiAssembly
import RequestProject.Vasiu.AwayAdelicLocalIntegralMatrix
import RequestProject.Vasiu.StandardModularGL2AwayFromPCompactness

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Assemble actual local integral GL2 factors into the EXISTING integral
adelic matrix subgroup, retaining both inverses and exact local readbacks. The canonical pointwise
unit assembler is imported, not redeclared, so this module interoperates
with the original compact-open quotient tower. -/
noncomputable section
namespace VasiuICM

variable (p : ℕ) (hp : p.Prime)
variable (L : ∀ v : RationalAwayFromPPlaces p,
  Matrix.GeneralLinearGroup (Fin 2) (v.1.adicCompletionIntegers ℚ))

def awayIntegralMatrixLocalAssembly :
    generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp) := by
  let G := matrixUnitPi (fun v : RationalAwayFromPPlaces p => v.1.adicCompletionIntegers ℚ) L
  refine ⟨Matrix.GeneralLinearGroup.map
    (GeneralLinearTwoAwayFromPCompactness.integralRingHom (ell:=p) (hell:=hp)) G, ?_⟩
  constructor
  · intro a b
    exact ⟨fun v => (L v).val a b, rfl⟩
  · intro a b
    exact ⟨fun v => ((L v)⁻¹).val a b, rfl⟩

theorem awayIntegralMatrixLocalAssembly_evaluate (v : RationalAwayFromPPlaces p) :
    awayAdelicLocalMatrix p hp (awayIntegralMatrixLocalAssembly p hp L).val v =
      Matrix.GeneralLinearGroup.map (v.1.adicCompletionIntegers ℚ).subtype (L v) := by
  apply Units.ext
  rfl

end VasiuICM
#print axioms VasiuICM.awayIntegralMatrixLocalAssembly
#print axioms VasiuICM.awayIntegralMatrixLocalAssembly_evaluate
