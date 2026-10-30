import RequestProject.Vasiu.TwoGeneratorAdditiveSpanChange
import Mathlib.Tactic.Abel

namespace VasiuICM
variable {A : Type*} [AddCommGroup A]

theorem threeGeneratorAdditiveSpan_eq_of_shift (u v w w' : A) (k l : ℤ)
    (hw : w' = w + k • u + l • v) :
    AddSubgroup.closure ({u,v,w} : Set A) = AddSubgroup.closure ({u,v,w'} : Set A) := by
  have hle (x y : A) (i j : ℤ) (hxy : y=x+i•u+j•v) :
      AddSubgroup.closure ({u,v,y} : Set A) ≤ AddSubgroup.closure ({u,v,x} : Set A) := by
    let H := AddSubgroup.closure ({u,v,x} : Set A)
    have hu : u∈H := AddSubgroup.subset_closure (by simp)
    have hv : v∈H := AddSubgroup.subset_closure (by simp)
    have hx : x∈H := AddSubgroup.subset_closure (by simp)
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl
    · exact hu
    · exact hv
    · rw [hxy]
      exact H.add_mem (H.add_mem hx (H.zsmul_mem hu i)) (H.zsmul_mem hv j)
  apply le_antisymm
  · apply hle w' w (-k) (-l)
    rw [hw,neg_zsmul,neg_zsmul]
    abel
  · exact hle w w' k l hw

end VasiuICM
#print axioms VasiuICM.threeGeneratorAdditiveSpan_eq_of_shift
