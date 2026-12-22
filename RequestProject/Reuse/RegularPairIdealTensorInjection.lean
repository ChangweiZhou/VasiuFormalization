import RequestProject.Reuse.RegularPairSyzygy
import Mathlib.RingTheory.Ideal.Span
import Mathlib.LinearAlgebra.TensorProduct.Map

noncomputable section
namespace VasiuICM
open TensorProduct

theorem regularPair_ideal_rTensor_injective
    {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (x y : A) (hx : IsSMulRegular M x) (hy : IsSMulRegular (QuotSMulTop x M) y)
    (I : Ideal A) (hI : I = Ideal.span ({x,y} : Set A)) :
    Function.Injective (I.subtype.rTensor M : I ⊗[A] M →ₗ[A] A ⊗[A] M) := by
  have hxI : x ∈ I := hI ▸ Ideal.subset_span (by simp)
  have hyI : y ∈ I := hI ▸ Ideal.subset_span (by simp)
  let xi : I := ⟨x,hxI⟩
  let yi : I := ⟨y,hyI⟩
  have repr (z : I ⊗[A] M) : ∃ a b : M, z = xi ⊗ₜ[A] a + yi ⊗ₜ[A] b := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0,0,by simp⟩
    | tmul r m =>
      obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp (show (r : A) ∈ Ideal.span ({x,y} : Set A) by rw [← hI]; exact r.property)
      have hr : r = a • xi + b • yi := Subtype.ext hab.symm
      refine ⟨a • m,b • m,?_⟩
      rw [hr, add_tmul, smul_tmul, smul_tmul, tmul_smul, tmul_smul]
    | add z w hz hw =>
      obtain ⟨a,b,rfl⟩ := hz
      obtain ⟨c,d,rfl⟩ := hw
      exact ⟨a+c,b+d,by simp only [tmul_add]; abel⟩
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  obtain ⟨a,b,rfl⟩ := repr z
  have hab : x • a + y • b = 0 := by
    have hh := congrArg (TensorProduct.lid A M) hz
    simpa [xi, yi] using! hh
  obtain ⟨c,⟨ha,hb⟩,_⟩ := regularPair_syzygy_unique x y hx hy a b hab
  have hxy : y • xi = x • yi := Subtype.ext (mul_comm y x)
  simp only [ha,hb,tmul_neg,tmul_smul]
  change -((y • xi) ⊗ₜ[A] c) + (x • yi) ⊗ₜ[A] c = 0
  rw [hxy]
  exact neg_add_cancel _

end VasiuICM
#print axioms VasiuICM.regularPair_ideal_rTensor_injective
