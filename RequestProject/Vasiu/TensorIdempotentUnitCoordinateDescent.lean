import RequestProject.Vasiu.FiniteUnitWitnessSubalgebra
import RequestProject.Vasiu.FiniteTensorElementDescent
import RequestProject.Vasiu.TensorBasisScalarMapInjective

/-! A nontrivial ambient tensor idempotent descends to one genuinely
produced finitely generated coefficient subalgebra, with two UNIT coordinate
witnesses. The basis may be infinite: only one tensor and two inverses descend. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable (k K A : Type u) [Field k] [Field K] [CommRing A]
variable [Algebra k K] [Algebra k A]
variable {ι : Type u} (b : Module.Basis ι k A)

theorem exists_fg_tensor_idempotent_unit_coordinates
    (e : K ⊗[k] A) (he : IsIdempotentElem e) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    ∃ C : Subalgebra k K, C.FG ∧ ∃ z : C ⊗[k] A,
      Algebra.TensorProduct.map C.val (AlgHom.id k A) z = e ∧
      IsIdempotentElem z ∧ ∃ i j : ι,
        IsUnit ((b.baseChange C).repr z i) ∧
        IsUnit ((b.baseChange C).repr (z-1) j) := by
  classical
  obtain ⟨i,hi⟩ := tensorBasis_exists_nonzero_coordinate b e he0
  obtain ⟨j,hj⟩ := tensorBasis_exists_nonzero_coordinate b (e-1) (sub_ne_zero.mpr he1)
  obtain ⟨C₀,hC₀,c,d,hc,hd,hcu,hdu⟩ := exists_fg_subalgebra_two_units k K
    ((b.baseChange K).repr e i) ((b.baseChange K).repr (e-1) j) hi hj
  obtain ⟨C,h₀C,hC,hlift⟩ := finite_tensor_elements_descend
    ({0} : Finset ℕ) C₀ hC₀ (fun _ => e)
  obtain ⟨z,hz⟩ := hlift 0 (by simp)
  have hz' : Algebra.TensorProduct.map C.val (AlgHom.id k A) z = e :=
    (tensorScalarMap_eq_rTensor C.val z).trans hz
  have hinj := tensorBasis_scalarMap_injective b C.val Subtype.val_injective
  have hze : IsIdempotentElem z := by
    change z*z=z
    apply hinj
    rw [map_mul,hz']
    exact he
  let c' : C := Subalgebra.inclusion h₀C c
  let d' : C := Subalgebra.inclusion h₀C d
  have hc' : C.val c' = (b.baseChange K).repr e i := hc
  have hd' : C.val d' = (b.baseChange K).repr (e-1) j := hd
  have hzi : (b.baseChange C).repr z i = c' := by
    apply Subtype.val_injective
    change C.val ((b.baseChange C).repr z i) = C.val c'
    rw [← tensorBasis_scalarMap_repr b C.val z i,hz',hc']
  have hzj : (b.baseChange C).repr (z-1) j = d' := by
    apply Subtype.val_injective
    change C.val ((b.baseChange C).repr (z-1) j) = C.val d'
    rw [← tensorBasis_scalarMap_repr b C.val (z-1) j,map_sub,map_one,hz',hd']
  refine ⟨C,hC,z,hz',hze,i,j,?_,?_⟩
  · rw [hzi]
    exact hcu.map (Subalgebra.inclusion h₀C)
  · rw [hzj]
    exact hdu.map (Subalgebra.inclusion h₀C)

end VasiuICM
#print axioms VasiuICM.exists_fg_tensor_idempotent_unit_coordinates
