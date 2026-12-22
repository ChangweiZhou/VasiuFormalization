import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.BilinearMap

/-! A linear map over a surjective coefficient algebra is already linear
over that algebra. Used only with the actual polynomial chart ring isomorphism. -/
namespace VasiuICM
variable {P H M N : Type*} [CommRing P] [CommRing H] [Algebra P H]
  [AddCommGroup M] [AddCommGroup N] [Module P M] [Module H M]
  [Module P N] [Module H N] [IsScalarTower P H M] [IsScalarTower P H N]

def linearMapOverSurjectiveScalars (h : Function.Surjective (algebraMap P H))
    (L : M →ₗ[P] N) : M →ₗ[H] N where
  toFun := L
  map_add' := L.map_add
  map_smul' a x := by
    obtain ⟨p, rfl⟩ := h a
    simpa only [RingHom.id_apply, algebraMap_smul] using! L.map_smul p x

@[simp] theorem linearMapOverSurjectiveScalars_apply
    (h : Function.Surjective (algebraMap P H)) (L : M →ₗ[P] N) (x : M) :
    linearMapOverSurjectiveScalars h L x = L x := rfl
end VasiuICM
#print axioms VasiuICM.linearMapOverSurjectiveScalars
