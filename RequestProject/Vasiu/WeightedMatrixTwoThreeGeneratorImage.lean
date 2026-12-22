import RequestProject.Vasiu.WeightedMatrixTwoSecondPreimage

/-! Three exact generators for the full weighted matrix image at ANY
finite modulus. The second generator need not vanish: this is the scalar
padding generalization needed beyond equal-product two-stage words. -/
noncomputable section
namespace VasiuICM
open DrinfeldMatrixIndex
variable (m e d s : ℕ) [NeZero m]
variable (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod m))

def weightedMatrixThreeGeneratorSpan : AddSubgroup (ZMod m × ZMod m) :=
  AddSubgroup.closure {((s:ZMod m)*d,0), (0,(s:ZMod m)*e*d),
    ((s:ZMod m)*A.val 0 0,(s:ZMod m)*e*A.val 1 0)}

theorem weightedMatrixThreeGeneratorSpan_eq_range :
    weightedMatrixThreeGeneratorSpan m e d s A =
      (pairAddHom (weightedMatrixTwo e d s A.val)).range := by
  let F := pairAddHom (weightedMatrixTwo e d s A.val)
  let H := weightedMatrixThreeGeneratorSpan m e d s A
  have hfirst : ((s:ZMod m)*d,0) ∈ F.range :=
    ⟨((d:ZMod m)*A.inv 0 0,A.inv 1 0),weightedMatrixTwo_first_preimage e d s A⟩
  have hsecond : (0,(s:ZMod m)*e*d) ∈ F.range :=
    ⟨((d:ZMod m)*A.inv 0 1,A.inv 1 1),weightedMatrixTwo_second_preimage e d s A⟩
  have hthird : ((s:ZMod m)*A.val 0 0,(s:ZMod m)*e*A.val 1 0) ∈ F.range := by
    refine ⟨(1,0),?_⟩
    change pairMap (weightedMatrixTwo e d s A.val) (1,0) = _
    simp only [weightedMatrixTwo_pairMap,mul_one,mul_zero,add_zero]
  have h1 : ((s:ZMod m)*d,0) ∈ H := AddSubgroup.subset_closure (by simp [H,weightedMatrixThreeGeneratorSpan])
  have h2 : (0,(s:ZMod m)*e*d) ∈ H := AddSubgroup.subset_closure (by simp [H,weightedMatrixThreeGeneratorSpan])
  have h3 : ((s:ZMod m)*A.val 0 0,(s:ZMod m)*e*A.val 1 0) ∈ H :=
    AddSubgroup.subset_closure (by simp [H,weightedMatrixThreeGeneratorSpan])
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with hx|hx|hx
    · subst x; exact hfirst
    · subst x; exact hsecond
    · subst x; exact hthird
  · have hc1 : ((weightedMatrixTwo e d s A.val) 0 0,
        (weightedMatrixTwo e d s A.val) 1 0) =
        ((s:ZMod m)*A.val 0 0,(s:ZMod m)*e*A.val 1 0) := by
      have hh := weightedMatrixTwo_pairMap e d s A.val 1 0
      simpa only [pairMap,mul_one,mul_zero,add_zero] using! hh
    have hc2 : ((weightedMatrixTwo e d s A.val) 0 1,
        (weightedMatrixTwo e d s A.val) 1 1) =
        (A.val 0 1).val • ((s:ZMod m)*d,0) +
          (A.val 1 1).val • (0,(s:ZMod m)*e*d) := by
      have hh := weightedMatrixTwo_pairMap e d s A.val 0 1
      simp only [pairMap,mul_zero,mul_one,zero_add] at hh
      rw [hh]
      ext <;> simp [nsmul_eq_mul,ZMod.natCast_zmod_val] <;> ring
    intro x hx
    obtain ⟨z,rfl⟩ := hx
    change pairMap (weightedMatrixTwo e d s A.val) z ∈ H
    rw [pairMap_eq_columns,hc1,hc2]
    exact H.add_mem (H.nsmul_mem h3 z.1.val)
      (H.nsmul_mem (H.add_mem (H.nsmul_mem h1 (A.val 0 1).val)
        (H.nsmul_mem h2 (A.val 1 1).val)) z.2.val)

end VasiuICM
#print axioms VasiuICM.weightedMatrixThreeGeneratorSpan_eq_range
