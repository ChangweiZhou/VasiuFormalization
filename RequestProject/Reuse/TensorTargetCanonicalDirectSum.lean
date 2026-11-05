import RequestProject.Reuse.TensorTargetDirectSumUnit
noncomputable section
open TensorProduct DirectSum
namespace VasiuICM
universe uA uI uM uV uG uH
variable (A : Type uA) [CommRing A]
  (ι : Type uI) [DecidableEq ι] (M : ι → Type uM)
  [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
  (V : Type uV) [AddCommGroup V] [Module A V]
theorem tensorTargetDirectSumLeft_map_inclusion (i : ι) (z : M i ⊗[A] V) :
  (tensorTargetDirectSumLeft A ι M V) (TensorProduct.map (DirectSum.lof A ι M i) (LinearMap.id : V →ₗ[A] V) z) = DirectSum.lof A ι (fun i => M i ⊗[A] V) i z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul m v => exact tensorTargetDirectSumLeft_summand A ι M V i m v
  | add z w hz hw => simp only [map_add, hz, hw]
variable (G : ι → Type uG) [∀ i, AddCommGroup (G i)]
  (H : Type uH) [AddCommGroup H]
  (e : ∀ i, G i ≃+ M i ⊗[A] V) (E : H ≃+ (⨁ i, M i) ⊗[A] V)
  (f : ∀ i, G i →+ H)
  (hf : ∀ i x, E (f i x) = TensorProduct.map (DirectSum.lof A ι M i) (LinearMap.id : V →ₗ[A] V) (e i x))

include hf in
theorem tensorTargetCanonicalDirectSum_square (z : ⨁ i, G i) :
  (tensorTargetDirectSumLeft A ι M V) (E ((DirectSum.toAddMonoid f) z)) = (DFinsupp.mapRange.addEquiv e) z := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of i x =>
    rw [DirectSum.toAddMonoid_of, hf, tensorTargetDirectSumLeft_map_inclusion]
    exact (DFinsupp.mapRange_single (f := fun i x => e i x) (hf := fun i => (e i).map_zero)).symm
  | add z w hz hw => simp only [map_add, hz, hw]

include hf in
theorem tensorTargetCanonicalDirectSum_bijective : Function.Bijective (DirectSum.toAddMonoid f) := by
  constructor
  · intro z w h
    apply (DFinsupp.mapRange.addEquiv e).injective
    rw [← tensorTargetCanonicalDirectSum_square A ι M V G H e E f hf z, ← tensorTargetCanonicalDirectSum_square A ι M V G H e E f hf w, h]
  · intro y
    refine ⟨(DFinsupp.mapRange.addEquiv e).symm ((tensorTargetDirectSumLeft A ι M V) (E y)), ?_⟩
    apply E.injective
    apply (tensorTargetDirectSumLeft A ι M V).injective
    rw [tensorTargetCanonicalDirectSum_square A ι M V G H e E f hf, AddEquiv.apply_symm_apply]

end VasiuICM
set_option pp.universes true
#check @VasiuICM.tensorTargetDirectSumLeft_map_inclusion
#print axioms VasiuICM.tensorTargetDirectSumLeft_map_inclusion
#check @VasiuICM.tensorTargetCanonicalDirectSum_square
#print axioms VasiuICM.tensorTargetCanonicalDirectSum_square
#check @VasiuICM.tensorTargetCanonicalDirectSum_bijective
#print axioms VasiuICM.tensorTargetCanonicalDirectSum_bijective
