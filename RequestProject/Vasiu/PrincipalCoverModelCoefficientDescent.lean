import RequestProject.Vasiu.FinitePrincipalCoverCoefficientDescent

/-! Produce the finite-stage denominators themselves from an actual model
isomorphism and an actual principal-cover unit-ideal certificate. -/
noncomputable section
universe u v w z t
open TensorProduct
open scoped BigOperators
namespace VasiuICM
variable {R : Type u} {S : Type v} {B : Type w}
  [CommRing R] [CommRing S] [Algebra R S] [CommRing B] [Algebra R B]

private theorem cover_coefficient_map_rTensor (C : Subalgebra R S) (x : C ⊗[R] B) :
    tensorCoefficientMap C x = LinearMap.rTensor B C.val.toLinearMap x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c b => rfl
  | add x y hx hy => simp only [map_add,hx,hy]

/-- Actual ambient denominators, rather than assumed stage elements, descend
with their unit-ideal certificate to one enlarged coefficient algebra. -/
theorem finite_ambient_principal_cover_descend
    {ι : Type z} [Fintype ι] (A : Subalgebra R S) (hA : A.FG)
    (f : ι → S ⊗[R] B) (hcover : Ideal.span (Set.range f) = ⊤) :
    ∃ D : Subalgebra R S, A ≤ D ∧ D.FG ∧
      ∃ fD : ι → D ⊗[R] B,
        (∀ i, tensorCoefficientMap D (fD i) = f i) ∧ Ideal.span (Set.range fD) = ⊤ := by
  classical
  obtain ⟨C,hAC,hC,hlift⟩ := finite_tensor_elements_descend Finset.univ A hA f
  choose fC hfC using fun i : ι => hlift i (Finset.mem_univ i)
  have hc (i : ι) : tensorCoefficientMap C (fC i) = f i := by
    rw [cover_coefficient_map_rTensor]
    exact hfC i
  have hcspan : Ideal.span (Set.range (fun i => tensorCoefficientMap C (fC i))) = ⊤ := by
    have he : (fun i => tensorCoefficientMap C (fC i)) = f := funext hc
    rw [he]
    exact hcover
  obtain ⟨D,hCD,hD,hspan⟩ := finite_principal_cover_coefficients_descend C hC fC hcspan
  let j : C ⊗[R] B →ₐ[R] D ⊗[R] B :=
    Algebra.TensorProduct.map (Subalgebra.inclusion hCD) (AlgHom.id R B)
  have hj (x : C ⊗[R] B) : tensorCoefficientMap D (j x) = tensorCoefficientMap C x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c b => rfl
    | add x y hx hy => simp only [map_add,hx,hy]
  refine ⟨D,hAC.trans hCD,hD,fun i => j (fC i),?_,hspan⟩
  intro i
  exact (hj (fC i)).trans (hc i)

/-- Pull a genuine cover through the supplied actual model isomorphism,
then produce its stage denominators with exact readback and unit-ideal witness. -/
theorem principal_cover_model_coefficients_descend
    {ι : Type z} [Fintype ι] {T : Type t} [CommRing T]
    (A : Subalgebra R S) (hA : A.FG)
    (e : S ⊗[R] B ≃+* T) (f : ι → T)
    (hcover : Ideal.span (Set.range f) = ⊤) :
    ∃ D : Subalgebra R S, A ≤ D ∧ D.FG ∧
      ∃ fD : ι → D ⊗[R] B,
        (∀ i, e (tensorCoefficientMap D (fD i)) = f i) ∧
        Ideal.span (Set.range fD) = ⊤ := by
  classical
  have hone : (1 : T) ∈ Ideal.span (Set.range f) := by rw [hcover]; simp
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hone
  have hback : Ideal.span (Set.range (fun i => e.symm (f i))) = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    apply Ideal.mem_span_range_iff_exists_fun.mpr
    refine ⟨fun i => e.symm (c i),?_⟩
    simpa only [map_sum,map_mul,map_one] using! congrArg e.symm hc
  obtain ⟨D,hAD,hD,fD,hread,hspan⟩ :=
    finite_ambient_principal_cover_descend A hA (fun i => e.symm (f i)) hback
  refine ⟨D,hAD,hD,fD,?_,hspan⟩
  intro i
  rw [hread i,e.apply_symm_apply]

end VasiuICM
#print axioms VasiuICM.finite_ambient_principal_cover_descend
#print axioms VasiuICM.principal_cover_model_coefficients_descend
