import RequestProject.Vasiu.TensorFiniteBasisScalarCoordinates

/-! A unit coordinate prevents a tensor from vanishing under any scalar
specialization to a nontrivial ring. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {k A C D ι : Type u} [CommRing k] [CommRing A] [CommRing C] [CommRing D]
variable [Algebra k A] [Algebra k C] [Algebra k D] [Nontrivial D]

theorem tensor_scalarMap_ne_zero_of_unit_coordinate
    (b : Module.Basis ι k A) (f : C →ₐ[k] D) (z : C ⊗[k] A) (i : ι)
    (hi : IsUnit ((b.baseChange C).repr z i)) :
    Algebra.TensorProduct.map f (AlgHom.id k A) z ≠ 0 := by
  intro hz
  have hc := congrArg (fun x : D ⊗[k] A => (b.baseChange D).repr x i) hz
  try dsimp only at hc
  rw [tensorBasis_scalarMap_repr] at hc
  simp only [map_zero,Finsupp.zero_apply] at hc
  exact (hi.map f).ne_zero hc

theorem tensor_scalarMap_ne_one_of_unit_coordinate
    (b : Module.Basis ι k A) (f : C →ₐ[k] D) (z : C ⊗[k] A) (i : ι)
    (hi : IsUnit ((b.baseChange C).repr (z-1) i)) :
    Algebra.TensorProduct.map f (AlgHom.id k A) z ≠ 1 := by
  intro hz
  apply tensor_scalarMap_ne_zero_of_unit_coordinate b f (z-1) i hi
  rw [map_sub,map_one,hz,sub_self]

end VasiuICM
#print axioms VasiuICM.tensor_scalarMap_ne_zero_of_unit_coordinate
#print axioms VasiuICM.tensor_scalarMap_ne_one_of_unit_coordinate
