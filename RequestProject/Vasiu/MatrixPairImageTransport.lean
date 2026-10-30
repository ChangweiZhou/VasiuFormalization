import RequestProject.Vasiu.DrinfeldMatrixPairAddHom
import Mathlib.Algebra.Group.Subgroup.Ker

/-! Left source change transports the actual matrix image; invertible right
target change preserves that image without dropping its ordered columns. -/
namespace VasiuICM.DrinfeldMatrixIndex
variable {R : Type*} [CommRing R]

theorem pairAddHom_mul (A B : Matrix (Fin 2) (Fin 2) R) :
    pairAddHom (A*B) = (pairAddHom A).comp (pairAddHom B) := by
  apply AddMonoidHom.ext
  intro z
  exact pairMap_mul A B z

theorem pairAddHom_range_map_left (A B : Matrix (Fin 2) (Fin 2) R) :
    (pairAddHom B).range.map (pairAddHom A) = (pairAddHom (A*B)).range := by
  rw [AddMonoidHom.map_range,← pairAddHom_mul]

theorem pairAddHom_range_rightGL (A : Matrix (Fin 2) (Fin 2) R)
    (Q : Matrix.GeneralLinearGroup (Fin 2) R) :
    (pairAddHom (A*Q.val)).range=(pairAddHom A).range := by
  apply le_antisymm
  · rintro x ⟨z,rfl⟩
    exact ⟨pairMap Q.val z,(pairMap_mul A Q.val z).symm⟩
  · rintro x ⟨z,rfl⟩
    refine ⟨pairMap Q.inv z,?_⟩
    change pairMap (A*Q.val) (pairMap Q.inv z)=pairMap A z
    rw [pairMap_mul,← pairMap_mul Q.val Q.inv,Q.val_inv,pairMap_one]

end VasiuICM.DrinfeldMatrixIndex
#print axioms VasiuICM.DrinfeldMatrixIndex.pairAddHom_mul
#print axioms VasiuICM.DrinfeldMatrixIndex.pairAddHom_range_map_left
#print axioms VasiuICM.DrinfeldMatrixIndex.pairAddHom_range_rightGL
