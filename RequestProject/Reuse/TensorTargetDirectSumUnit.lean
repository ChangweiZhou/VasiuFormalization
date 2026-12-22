import Mathlib.LinearAlgebra.DirectSum.TensorProduct
noncomputable section
open TensorProduct DirectSum
namespace VasiuICM
universe uA uI uM uV
variable (A : Type uA) [CommRing A]
  (ι : Type uI) [DecidableEq ι] (M : ι → Type uM)
  [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
  (V : Type uV) [AddCommGroup V] [Module A V]

def tensorTargetDirectSumLeft : (⨁ i, M i) ⊗[A] V ≃ₗ[A] ⨁ i, M i ⊗[A] V := by
  exact TensorProduct.directSumLeft A A M V

theorem tensorTargetDirectSumLeft_summand (i : ι) (m : M i) (v : V) :
  tensorTargetDirectSumLeft A ι M V (DirectSum.lof A ι M i m ⊗ₜ[A] v) = DirectSum.lof A ι (fun i => M i ⊗[A] V) i (m ⊗ₜ[A] v) := by
  exact TensorProduct.directSumLeft_tmul_lof (R := A) (S := A) i m v

def tensorTargetDirectSumRight : V ⊗[A] (⨁ i, M i) ≃ₗ[A] ⨁ i, V ⊗[A] M i := by
  exact TensorProduct.directSumRight A A V M

theorem tensorTargetDirectSumRight_summand (i : ι) (m : M i) (v : V) :
  tensorTargetDirectSumRight A ι M V (v ⊗ₜ[A] DirectSum.lof A ι M i m) = DirectSum.lof A ι (fun i => V ⊗[A] M i) i (v ⊗ₜ[A] m) := by
  exact TensorProduct.directSumRight_tmul_lof (R := A) (S := A) v i m

def tensorTargetUnit : A ⊗[A] V ≃ₗ[A] V := by
  exact TensorProduct.lid A V

theorem tensorTargetUnit_tmul (a : A) (v : V) : tensorTargetUnit A V (a ⊗ₜ[A] v) = a • v := by
  rfl

end VasiuICM
set_option pp.universes true
#check @VasiuICM.tensorTargetDirectSumLeft
#print axioms VasiuICM.tensorTargetDirectSumLeft
#check @VasiuICM.tensorTargetDirectSumLeft_summand
#print axioms VasiuICM.tensorTargetDirectSumLeft_summand
#check @VasiuICM.tensorTargetDirectSumRight
#print axioms VasiuICM.tensorTargetDirectSumRight
#check @VasiuICM.tensorTargetDirectSumRight_summand
#print axioms VasiuICM.tensorTargetDirectSumRight_summand
#check @VasiuICM.tensorTargetUnit
#print axioms VasiuICM.tensorTargetUnit
#check @VasiuICM.tensorTargetUnit_tmul
#print axioms VasiuICM.tensorTargetUnit_tmul
