import RequestProject.Vasiu.FiniteTensorEqualityDescent

noncomputable section
universe u v w
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} {N : Type w}
  [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup N] [Module R N]

/-- All finite generator images lift over one finite coefficient extension,
which contains the already chosen coefficient algebra A. -/
theorem finite_tensor_elements_descend
    {ι : Type*} (F : Finset ι) (A : Subalgebra R S) (hA : A.FG)
    (x : ι → S ⊗[R] N) :
    ∃ (B : Subalgebra R S), A ≤ B ∧ B.FG ∧
      ∀ i ∈ F, ∃ y : B ⊗[R] N,
        LinearMap.rTensor N B.val.toLinearMap y = x i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨A,le_rfl,hA,by simp⟩
  | @insert i F hi ih =>
    obtain ⟨B,hAB,hB,hBeq⟩ := ih
    obtain ⟨C,hC,z,hz⟩ := TensorProduct.Algebra.exists_of_fg (x i)
    refine ⟨B ⊔ C,hAB.trans le_sup_left,hB.sup hC,?_⟩
    have hleft (y : B ⊗[R] N) :
        LinearMap.rTensor N (B ⊔ C).val.toLinearMap
          (LinearMap.rTensor N (Subalgebra.inclusion (show B ≤ B ⊔ C from le_sup_left)).toLinearMap y) =
        LinearMap.rTensor N B.val.toLinearMap y := by
      rw [← LinearMap.rTensor_comp_apply]
      rfl
    have hright (y : C ⊗[R] N) :
        LinearMap.rTensor N (B ⊔ C).val.toLinearMap
          (LinearMap.rTensor N (Subalgebra.inclusion (show C ≤ B ⊔ C from le_sup_right)).toLinearMap y) =
        LinearMap.rTensor N C.val.toLinearMap y := by
      rw [← LinearMap.rTensor_comp_apply]
      rfl
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨LinearMap.rTensor N (Subalgebra.inclusion le_sup_right).toLinearMap z,
        (hright z).trans hz⟩
    · obtain ⟨y,hy⟩ := hBeq j hj
      exact ⟨LinearMap.rTensor N (Subalgebra.inclusion le_sup_left).toLinearMap y,
        (hleft y).trans hy⟩

end VasiuICM
#print axioms VasiuICM.finite_tensor_elements_descend
