import RequestProject.Vasiu.FiniteTensorElementDescent
import RequestProject.Vasiu.FinitePresentationMapCoefficientDescent

noncomputable section
universe u v w z
open scoped TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} {B : Type w}
  [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra R B]

 theorem tensorCoefficientMap_eq_rTensor (E : Subalgebra R S) (z : E ⊗[R] B) :
    tensorCoefficientMap E z = LinearMap.rTensor B E.val.toLinearMap z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul e b => rfl
  | add x y hx hy => simp only [map_add,hx,hy]

 theorem finite_tensor_ring_elements_descend
    {ι : Type z} [Fintype ι] (D : Subalgebra R S) (hD : D.FG)
    (x : ι → S ⊗[R] B) :
    ∃ E : Subalgebra R S, D ≤ E ∧ E.FG ∧
      ∃ y : ι → E ⊗[R] B, ∀ i, tensorCoefficientMap E (y i) = x i := by
  classical
  obtain ⟨E,hDE,hE,hy⟩ := finite_tensor_elements_descend Finset.univ D hD x
  choose y hy using fun i => hy i (Finset.mem_univ i)
  exact ⟨E,hDE,hE,y,fun i => (tensorCoefficientMap_eq_rTensor E (y i)).trans (hy i)⟩

end VasiuICM
#print axioms VasiuICM.tensorCoefficientMap_eq_rTensor
#print axioms VasiuICM.finite_tensor_ring_elements_descend
