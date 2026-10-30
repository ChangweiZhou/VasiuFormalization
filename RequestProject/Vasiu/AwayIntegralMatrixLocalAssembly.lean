import RequestProject.Vasiu.AwayAdelicLocalIntegralMatrix
import RequestProject.Vasiu.StandardModularGL2AwayFromPCompactness

/-! Assemble actual local integral GL2 factors into the EXISTING integral
adelic matrix subgroup, retaining both inverses and exact local readbacks. -/
noncomputable section
namespace VasiuICM

def matrixUnitPi {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)]
    (G : ∀ i, Matrix.GeneralLinearGroup (Fin 2) (R i)) :
    Matrix.GeneralLinearGroup (Fin 2) (∀ i, R i) where
  val := fun a b i => (G i).val a b
  inv := fun a b i => ((G i)⁻¹).val a b
  val_inv := by
    ext a b i
    by_cases hab : a=b <;> simpa [Matrix.mul_apply, Matrix.one_apply, hab] using
      congrArg (fun M => M a b) (G i).val_inv
  inv_val := by
    ext a b i
    by_cases hab : a=b <;> simpa [Matrix.mul_apply, Matrix.one_apply, hab] using
      congrArg (fun M => M a b) (G i).inv_val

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
