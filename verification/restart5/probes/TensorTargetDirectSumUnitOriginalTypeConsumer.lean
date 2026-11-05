import RequestProject.Reuse.TensorTargetDirectSumUnit
set_option pp.universes true
noncomputable section
open TensorProduct DirectSum
namespace VasiuICM
universe uA uI uM uV
variable (A : Type uA) [CommRing A]
  (ι : Type uI) [DecidableEq ι] (M : ι → Type uM)
  [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
  (V : Type uV) [AddCommGroup V] [Module A V]

def consume_tensorTargetDirectSumLeft : (⨁ i, M i) ⊗[A] V ≃ₗ[A] ⨁ i, M i ⊗[A] V := tensorTargetDirectSumLeft A ι M V

theorem consume_tensorTargetDirectSumLeft_summand (i : ι) (m : M i) (v : V) :
  tensorTargetDirectSumLeft A ι M V (DirectSum.lof A ι M i m ⊗ₜ[A] v) = DirectSum.lof A ι (fun i => M i ⊗[A] V) i (m ⊗ₜ[A] v) := tensorTargetDirectSumLeft_summand A ι M V i m v

def consume_tensorTargetDirectSumRight : V ⊗[A] (⨁ i, M i) ≃ₗ[A] ⨁ i, V ⊗[A] M i := tensorTargetDirectSumRight A ι M V

theorem consume_tensorTargetDirectSumRight_summand (i : ι) (m : M i) (v : V) :
  tensorTargetDirectSumRight A ι M V (v ⊗ₜ[A] DirectSum.lof A ι M i m) = DirectSum.lof A ι (fun i => V ⊗[A] M i) i (v ⊗ₜ[A] m) := tensorTargetDirectSumRight_summand A ι M V i m v

def consume_tensorTargetUnit : A ⊗[A] V ≃ₗ[A] V := tensorTargetUnit A V

theorem consume_tensorTargetUnit_tmul (a : A) (v : V) : tensorTargetUnit A V (a ⊗ₜ[A] v) = a • v := tensorTargetUnit_tmul A V a v
end VasiuICM
