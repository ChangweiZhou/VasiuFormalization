import RequestProject.Vasiu.TensorIdempotentUnitCoordinateDescent
import RequestProject.Vasiu.TensorUnitCoordinateSpecialization
import RequestProject.Vasiu.FiniteResidueSpecialization
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Nontrivial idempotents after ANY field extension are detected after a
produced finite field extension. Neither separability nor algebraicity of
the given ambient extension, nor finite dimensionality of A, is assumed. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable (k K A : Type u) [Field k] [Field K] [CommRing A]
variable [Algebra k K] [Algebra k A]

theorem tensor_idempotent_detected_over_finite_field
    (e : K ⊗[k] A) (he : IsIdempotentElem e) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧ ∃ z : L ⊗[k] A,
        IsIdempotentElem z ∧ z ≠ 0 ∧ z ≠ 1 := by
  let b := Module.Basis.ofVectorSpace k A
  obtain ⟨C,hC,z,hread,hz,i,j,hi,hj⟩ :=
    exists_fg_tensor_idempotent_unit_coordinates k K A b e he he0 he1
  obtain ⟨m,hm,hfin⟩ := fg_subalgebra_exists_finite_residue k K C hC
  letI : m.IsMaximal := hm
  letI : Field (C ⧸ m) := Ideal.Quotient.field m
  let f : C →ₐ[k] (C ⧸ m) := Ideal.Quotient.mkₐ k m
  let F := Algebra.TensorProduct.map f (AlgHom.id k A)
  refine ⟨C ⧸ m,inferInstance,inferInstance,hfin,F z,hz.map F,?_,?_⟩
  · exact tensor_scalarMap_ne_zero_of_unit_coordinate b f z i hi
  · exact tensor_scalarMap_ne_one_of_unit_coordinate b f z j hj

end VasiuICM
#print axioms VasiuICM.tensor_idempotent_detected_over_finite_field
