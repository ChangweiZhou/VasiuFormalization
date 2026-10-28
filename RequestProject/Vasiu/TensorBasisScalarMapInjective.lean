import RequestProject.Vasiu.TensorFiniteBasisScalarCoordinates

noncomputable section
open scoped TensorProduct
namespace VasiuICM
variable {k A C D ι : Type*} [CommRing k] [CommRing A] [CommRing C] [CommRing D]
variable [Algebra k A] [Algebra k C] [Algebra k D]

theorem tensorBasis_scalarMap_injective (b : Module.Basis ι k A)
    (f : C →ₐ[k] D) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map f (AlgHom.id k A)) := by
  intro x y h
  apply (b.baseChange C).repr.injective
  ext i
  apply hf
  rw [← tensorBasis_scalarMap_repr b f x i,
    ← tensorBasis_scalarMap_repr b f y i, h]

theorem tensorScalarMap_eq_rTensor (f : C →ₐ[k] D) (x : C ⊗[k] A) :
    Algebra.TensorProduct.map f (AlgHom.id k A) x =
      LinearMap.rTensor A f.toLinearMap x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c a => rfl
  | add x y hx hy => simp only [map_add,hx,hy]

end VasiuICM
#print axioms VasiuICM.tensorBasis_scalarMap_injective
#print axioms VasiuICM.tensorScalarMap_eq_rTensor
