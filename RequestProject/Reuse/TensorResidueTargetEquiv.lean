import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.Algebra.Epi
noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uA uB uV
variable (R : Type uR) (A : Type uA) (B : Type uB)
  [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  [Algebra.IsEpi R A]
  (V : Type uV) [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
/-- Both actions are the given compatible actions; no arbitrary target identification. -/
def tensorResidueTargetEquiv : (B ⊗[R] V) ≃ₗ[B] (B ⊗[A] V) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B V).symm.trans
    (LinearEquiv.baseChange A B (A ⊗[R] V) V (TensorProduct.lid' R A V))

theorem tensorResidueTargetEquiv_tmul (b : B) (v : V) :
    tensorResidueTargetEquiv R A B V (b ⊗ₜ[R] v) = b ⊗ₜ[A] v := by
  change (LinearEquiv.baseChange A B (A ⊗[R] V) V (TensorProduct.lid' R A V))
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B V).symm
      (b ⊗ₜ[R] v)) = _
  rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearEquiv.baseChange_tmul]
  change b ⊗ₜ[A] ((1 : A) • v) = _
  rw [one_smul]
end VasiuICM
