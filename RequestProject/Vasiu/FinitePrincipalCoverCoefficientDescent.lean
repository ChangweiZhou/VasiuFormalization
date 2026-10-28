import RequestProject.Vasiu.FinitePresentationMapCoefficientDescent
import Mathlib.RingTheory.Ideal.Operations

/-! A finite principal-cover unit-ideal witness descends over ONE finite
coefficient enlargement. The same supplied elements are mapped to the stage;
only coefficients and one actual equality are descended. -/
noncomputable section
universe u v w z
open TensorProduct
open scoped BigOperators
namespace VasiuICM
variable {R : Type u} {S : Type v} {B : Type w}
  [CommRing R] [CommRing S] [Algebra R S] [CommRing B] [Algebra R B]

private theorem cover_tensor_map_apply
    {C : Type*} {D : Type*} [CommRing C] [CommRing D] [Algebra R C] [Algebra R D]
    (f : C →ₐ[R] D) (x : C ⊗[R] B) :
    Algebra.TensorProduct.map f (AlgHom.id R B) x = LinearMap.rTensor B f.toLinearMap x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c b => rfl
  | add x y hx hy => simp only [map_add,hx,hy]

/-- Lift the finite Bezout coefficients to one stage, retaining the exact ambient equation. -/
theorem finite_principal_cover_coefficient_witness_lift
    {ι : Type z} [Fintype ι] (A : Subalgebra R S) (hA : A.FG)
    (f : ι → A ⊗[R] B)
    (hcover : Ideal.span (Set.range (fun i => tensorCoefficientMap A (f i))) = ⊤) :
    ∃ (C : Subalgebra R S) (hAC : A ≤ C), C.FG ∧
      ∃ c0 : ι → C ⊗[R] B,
        tensorCoefficientMap C (∑ i, c0 i *
          Algebra.TensorProduct.map (Subalgebra.inclusion hAC) (AlgHom.id R B) (f i)) = 1 := by
  classical
  have hone : (1 : S ⊗[R] B) ∈
      Ideal.span (Set.range (fun i => tensorCoefficientMap A (f i))) := by
    rw [hcover]
    simp
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hone
  obtain ⟨C,hAC,hC,hlift⟩ := finite_tensor_elements_descend Finset.univ A hA c
  choose c0 hc0 using fun i : ι => hlift i (Finset.mem_univ i)
  let j : A ⊗[R] B →ₐ[R] C ⊗[R] B :=
    Algebra.TensorProduct.map (Subalgebra.inclusion hAC) (AlgHom.id R B)
  have hj (x : A ⊗[R] B) : tensorCoefficientMap C (j x) = tensorCoefficientMap A x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => simp only [map_add,hx,hy]
  have hcoeff (i : ι) : tensorCoefficientMap C (c0 i) = c i := by
    change Algebra.TensorProduct.map C.val (AlgHom.id R B) (c0 i) = _
    rw [cover_tensor_map_apply]
    exact hc0 i
  refine ⟨C,hAC,hC,c0,?_⟩
  change tensorCoefficientMap C (∑ i, c0 i * j (f i)) = 1
  simp only [map_sum,map_mul,hcoeff,hj]
  exact hc

/-- No finite-presentation or flatness hypothesis is needed for descending
this finite cover certificate itself. -/
theorem finite_principal_cover_coefficients_descend
    {ι : Type z} [Fintype ι] (A : Subalgebra R S) (hA : A.FG)
    (f : ι → A ⊗[R] B)
    (hcover : Ideal.span (Set.range (fun i => tensorCoefficientMap A (f i))) = ⊤) :
    ∃ (D : Subalgebra R S) (hAD : A ≤ D), D.FG ∧
      Ideal.span (Set.range (fun i =>
        Algebra.TensorProduct.map (Subalgebra.inclusion hAD) (AlgHom.id R B) (f i))) = ⊤ := by
  classical
  obtain ⟨C,hAC,hC,c0,hambient⟩ := finite_principal_cover_coefficient_witness_lift A hA f hcover
  let j : A ⊗[R] B →ₐ[R] C ⊗[R] B :=
    Algebra.TensorProduct.map (Subalgebra.inclusion hAC) (AlgHom.id R B)
  let z : C ⊗[R] B := ∑ i, c0 i * j (f i)
  have hz : LinearMap.rTensor B C.val.toLinearMap z =
      LinearMap.rTensor B C.val.toLinearMap (1 : C ⊗[R] B) := by
    rw [← cover_tensor_map_apply,← cover_tensor_map_apply]
    change tensorCoefficientMap C z = tensorCoefficientMap C 1
    rw [map_one]
    exact hambient
  obtain ⟨D,hCD,hD,hkill⟩ := TensorProduct.Algebra.eq_of_fg_of_subtype_eq hC hz
  let k : C ⊗[R] B →ₐ[R] D ⊗[R] B :=
    Algebra.TensorProduct.map (Subalgebra.inclusion hCD) (AlgHom.id R B)
  let l : A ⊗[R] B →ₐ[R] D ⊗[R] B :=
    Algebra.TensorProduct.map (Subalgebra.inclusion (hAC.trans hCD)) (AlgHom.id R B)
  have hcomp (x : A ⊗[R] B) : k (j x) = l x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => simp only [map_add,hx,hy]
  have hsum : ∑ i, k (c0 i) * l (f i) = 1 := by
    have hh : k z = k 1 := by
      dsimp only [k]
      rw [cover_tensor_map_apply,cover_tensor_map_apply]
      exact hkill
    calc
      _ = k z := by
        dsimp only [z]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [map_mul,hcomp]
      _ = 1 := hh.trans (map_one k)
  refine ⟨D,hAC.trans hCD,hD,?_⟩
  apply (Ideal.eq_top_iff_one _).mpr
  apply Ideal.mem_span_range_iff_exists_fun.mpr
  exact ⟨fun i => k (c0 i),hsum⟩

end VasiuICM
#print axioms VasiuICM.finite_principal_cover_coefficient_witness_lift
#print axioms VasiuICM.finite_principal_cover_coefficients_descend
