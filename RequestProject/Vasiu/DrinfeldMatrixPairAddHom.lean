import RequestProject.Vasiu.DrinfeldMatrixPairIndex
import Mathlib.Algebra.Group.Subgroup.Basic

/-! The literal two-coordinate matrix map as an additive homomorphism. -/
noncomputable section
namespace VasiuICM.DrinfeldMatrixIndex
variable {R : Type*} [CommRing R]

def pairAddHom (A : Matrix (Fin 2) (Fin 2) R) : (R × R) →+ (R × R) where
  toFun := pairMap A
  map_zero' := by ext <;> simp [pairMap]
  map_add' x y := by ext <;> simp [pairMap] <;> ring

@[simp] theorem pairAddHom_apply (A : Matrix (Fin 2) (Fin 2) R) (z : R × R) :
    pairAddHom A z = pairMap A z := rfl

end VasiuICM.DrinfeldMatrixIndex
#print axioms VasiuICM.DrinfeldMatrixIndex.pairAddHom
