import RequestProject.Verified.FaithfullyFlatAmitsur
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Tactic.Abel

/-! Explicit degree-zero/one Amitsur differentials with arbitrary module
coefficients. Tensor products and every linear map retain the ground scalar R. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FaithfullyFlatAmitsurCoefficients
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable (M : Type u) [AddCommGroup M] [Module R M]

def oneTensor : M →ₗ[R] S ⊗[R] M := TensorProduct.mk R S M 1

@[simp] theorem oneTensor_apply (m : M) : oneTensor R S M m = 1 ⊗ₜ[R] m := rfl

def differentialZero : S ⊗[R] M →ₗ[R] S ⊗[R] (S ⊗[R] M) :=
  oneTensor R S (S ⊗[R] M) - LinearMap.lTensor S (oneTensor R S M)

def differentialOne : S ⊗[R] (S ⊗[R] M) →ₗ[R] S ⊗[R] (S ⊗[R] (S ⊗[R] M)) :=
  oneTensor R S (S ⊗[R] (S ⊗[R] M)) -
    LinearMap.lTensor S (oneTensor R S (S ⊗[R] M)) +
      LinearMap.lTensor S (LinearMap.lTensor S (oneTensor R S M))

@[simp] theorem differentialZero_tmul (s : S) (m : M) :
    differentialZero R S M (s ⊗ₜ[R] m) =
      1 ⊗ₜ[R] (s ⊗ₜ[R] m) - s ⊗ₜ[R] (1 ⊗ₜ[R] m) := by
  simp [differentialZero]

@[simp] theorem differentialOne_tmul (s t : S) (m : M) :
    differentialOne R S M (s ⊗ₜ[R] (t ⊗ₜ[R] m)) =
      1 ⊗ₜ[R] (s ⊗ₜ[R] (t ⊗ₜ[R] m)) -
        s ⊗ₜ[R] (1 ⊗ₜ[R] (t ⊗ₜ[R] m)) +
          s ⊗ₜ[R] (t ⊗ₜ[R] (1 ⊗ₜ[R] m)) := by
  simp [differentialOne]

def multiplyFront : S ⊗[R] (S ⊗[R] M) →ₗ[R] S ⊗[R] M :=
  TensorProduct.lift
    (Algebra.lsmul R R (S ⊗[R] M) : S →ₐ[R] Module.End R (S ⊗[R] M)).toLinearMap

@[simp] theorem multiplyFront_tmul (s t : S) (m : M) :
    multiplyFront R S M (s ⊗ₜ[R] (t ⊗ₜ[R] m)) = (s * t) ⊗ₜ[R] m := by
  change s • (t ⊗ₜ[R] m) = (s * t) ⊗ₜ[R] m
  rw [TensorProduct.smul_tmul']
  rfl

theorem differentialOne_comp_differentialZero :
    (differentialOne R S M).comp (differentialZero R S M) = 0 := by
  apply TensorProduct.ext'
  intro s m
  change differentialOne R S M (differentialZero R S M (s ⊗ₜ[R] m)) = 0
  rw [differentialZero_tmul,map_sub,differentialOne_tmul,differentialOne_tmul]
  abel

end VasiuICM.FaithfullyFlatAmitsurCoefficients
#print axioms VasiuICM.FaithfullyFlatAmitsurCoefficients.differentialOne_comp_differentialZero
