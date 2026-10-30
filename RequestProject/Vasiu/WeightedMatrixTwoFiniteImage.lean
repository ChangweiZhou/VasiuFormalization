import RequestProject.Vasiu.WeightedMatrixTwoFiniteColumns

/-! The produced two-generator subgroup is the actual image of the full
weighted matrix, using the inverse of a genuine GL element at full level. -/
noncomputable section
namespace VasiuICM
open DrinfeldMatrixIndex
variable (e m s d : ℕ) [NeZero (e*m)] (hms : m=s*d)
  (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*m)))

def fullMiddleMatrixCoefficientSpan : AddSubgroup (ZMod (e*m) × ZMod (e*m)) :=
  AddSubgroup.closure {middleCyclicCoefficientFirst e m,
    ((s : ZMod (e*m))*A.val 0 0,(s : ZMod (e*m))*(e : ZMod (e*m))*A.val 1 0)}

include hms in
theorem fullMiddleMatrixCoefficientSpan_eq_range :
    fullMiddleMatrixCoefficientSpan e m s A = (pairAddHom (weightedMatrixTwo e d s A.val)).range := by
  let F := pairAddHom (weightedMatrixTwo e d s A.val)
  let H := fullMiddleMatrixCoefficientSpan e m s A
  have hfirst : middleCyclicCoefficientFirst e m ∈ F.range := by
    refine ⟨((d : ZMod (e*m))*A.inv 0 0,A.inv 1 0),?_⟩
    change pairMap (weightedMatrixTwo e d s A.val) _ = middleCyclicCoefficientFirst e m
    rw [weightedMatrixTwo_first_preimage]
    simp only [middleCyclicCoefficientFirst,← Nat.cast_mul,← hms]
  have hsecond : ((s : ZMod (e*m))*A.val 0 0,(s : ZMod (e*m))*e*A.val 1 0) ∈ F.range := by
    refine ⟨(1,0),?_⟩
    change pairMap (weightedMatrixTwo e d s A.val) (1,0) = _
    simp only [weightedMatrixTwo_pairMap,mul_one,mul_zero,add_zero]
  have hv1 : middleCyclicCoefficientFirst e m ∈ H := AddSubgroup.subset_closure (by simp [H,fullMiddleMatrixCoefficientSpan])
  have hv2 : ((s : ZMod (e*m))*A.val 0 0,(s : ZMod (e*m))*e*A.val 1 0) ∈ H :=
    AddSubgroup.subset_closure (by simp [H,fullMiddleMatrixCoefficientSpan])
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with hx|hx
    · subst x; exact hfirst
    · subst x; exact hsecond
  · intro x hx
    obtain ⟨z,rfl⟩ := hx
    change pairMap (weightedMatrixTwo e d s A.val) z ∈ H
    rw [pairMap_eq_columns,weightedMatrixTwo_columnFirst e m s d A.val,
      weightedMatrixTwo_columnSecond e m s d hms A.val]
    exact H.add_mem (H.nsmul_mem hv2 z.1.val)
      (H.nsmul_mem (H.nsmul_mem hv1 (A.val 0 1).val) z.2.val)

end VasiuICM
#print axioms VasiuICM.fullMiddleMatrixCoefficientSpan_eq_range
