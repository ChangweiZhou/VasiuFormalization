import Mathlib.RingTheory.TensorProduct.DirectLimitFG

/-! Finite actual tensor equalities descend simultaneously to one finitely
generated coefficient subalgebra. This is the relation/equality step of
coefficient descent; no scheme or family descent is asserted here. -/
noncomputable section
universe u v w
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} {N : Type w}
  [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup N] [Module R N]

private theorem tensor_inclusion_eq_upward
    {A B C : Subalgebra R S} (hAB : A ≤ B) (hBC : B ≤ C)
    {x y : A ⊗[R] N}
    (h : LinearMap.rTensor N (Subalgebra.inclusion hAB).toLinearMap x =
      LinearMap.rTensor N (Subalgebra.inclusion hAB).toLinearMap y) :
    LinearMap.rTensor N (Subalgebra.inclusion (hAB.trans hBC)).toLinearMap x =
      LinearMap.rTensor N (Subalgebra.inclusion (hAB.trans hBC)).toLinearMap y := by
  have hc : (Subalgebra.inclusion hBC).toLinearMap.comp
      (Subalgebra.inclusion hAB).toLinearMap =
      (Subalgebra.inclusion (hAB.trans hBC)).toLinearMap := by
    ext z
    rfl
  have hh := congrArg (LinearMap.rTensor N (Subalgebra.inclusion hBC).toLinearMap) h
  simpa only [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hc] using! hh

/-- One enlarged finite coefficient algebra realizes ALL supplied finite tensor
equalities, not separate incompatible choices for each relation. -/
theorem finite_tensor_equalities_descend
    {ι : Type*} (F : Finset ι) (A : Subalgebra R S) (hA : A.FG)
    (x y : ι → A ⊗[R] N)
    (h : ∀ i ∈ F, LinearMap.rTensor N A.val.toLinearMap (x i) =
      LinearMap.rTensor N A.val.toLinearMap (y i)) :
    ∃ (B : Subalgebra R S) (hAB : A ≤ B), B.FG ∧
      ∀ i ∈ F, LinearMap.rTensor N (Subalgebra.inclusion hAB).toLinearMap (x i) =
        LinearMap.rTensor N (Subalgebra.inclusion hAB).toLinearMap (y i) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨A,le_rfl,hA,by simp⟩
  | @insert i F hi ih =>
    obtain ⟨B,hAB,hB,hBeq⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨C,hAC,hC,hCeq⟩ :=
      TensorProduct.Algebra.eq_of_fg_of_subtype_eq hA (h i (Finset.mem_insert_self i F))
    refine ⟨B ⊔ C,hAB.trans le_sup_left,hB.sup hC,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact tensor_inclusion_eq_upward hAC le_sup_right hCeq
    · exact tensor_inclusion_eq_upward hAB le_sup_left (hBeq j hj)

end VasiuICM
#print axioms VasiuICM.finite_tensor_equalities_descend
