import RequestProject.Reuse.TensorTargetCanonicalDirectSum
set_option pp.universes true
noncomputable section
open TensorProduct DirectSum
namespace VasiuICM
universe uA uI uM uV uG uH
variable (A : Type uA) [CommRing A]
  (ι : Type uI) [DecidableEq ι] (M : ι → Type uM)
  [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
  (V : Type uV) [AddCommGroup V] [Module A V]
variable (G : ι → Type uG) [∀ i, AddCommGroup (G i)]
  (H : Type uH) [AddCommGroup H]
  (e : ∀ i, G i ≃+ M i ⊗[A] V) (E : H ≃+ (⨁ i, M i) ⊗[A] V)
  (f : ∀ i, G i →+ H)
  (hf : ∀ i x, E (f i x) = TensorProduct.map (DirectSum.lof A ι M i) (LinearMap.id : V →ₗ[A] V) (e i x))

theorem consume_tensorTargetDirectSumLeft_map_inclusion (i : ι) (z : M i ⊗[A] V) :
  (tensorTargetDirectSumLeft A ι M V) (TensorProduct.map (DirectSum.lof A ι M i) (LinearMap.id : V →ₗ[A] V) z) = DirectSum.lof A ι (fun i => M i ⊗[A] V) i z := tensorTargetDirectSumLeft_map_inclusion A ι M V i z

include hf in
theorem consume_tensorTargetCanonicalDirectSum_square (z : ⨁ i, G i) :
  (tensorTargetDirectSumLeft A ι M V) (E ((DirectSum.toAddMonoid f) z)) = (DFinsupp.mapRange.addEquiv e) z := tensorTargetCanonicalDirectSum_square A ι M V G H e E f hf z

include hf in
theorem consume_tensorTargetCanonicalDirectSum_bijective : Function.Bijective (DirectSum.toAddMonoid f) := tensorTargetCanonicalDirectSum_bijective A ι M V G H e E f hf
end VasiuICM
