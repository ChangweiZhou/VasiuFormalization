import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! # Actual sections extend uniquely across an open with zero module sheaf

This is a direct two-open gluing argument in the original module sheaf.
The overlap compatibility and uniqueness follow from actual local vanishing.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

theorem restriction_bijective_across_zero_open {X : Scheme.{u}} (M : X.Modules)
    (U W V : X.Opens) (hUV : U ≤ V) (hWV : W ≤ V) (hcover : V ≤ U ⊔ W)
    (hzero : ∀ T : X.Opens, T ≤ W → ∀ s : Γ(M, T), s = 0) :
    Function.Bijective (M.presheaf.map (homOfLE hUV).op) := by
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩
  let cover : Bool → X.Opens := fun i => match i with | false => U | true => W
  have hle (i : Bool) : cover i ≤ V := by
    cases i
    · exact hUV
    · exact hWV
  have hcov : V ≤ ⨆ i, cover i := by
    intro x hx
    rcases hcover hx with h | h
    · exact Opens.mem_iSup.mpr ⟨false, h⟩
    · exact Opens.mem_iSup.mpr ⟨true, h⟩
  constructor
  · intro a b hab
    apply F.eq_of_locally_eq' cover V (fun i => homOfLE (hle i)) hcov
    intro i
    cases i
    · exact hab
    · exact (hzero W le_rfl _).trans (hzero W le_rfl _).symm
  · intro s
    let t (i : Bool) : Γ(M, cover i) := match i with | false => s | true => 0
    have ht : TopCat.Presheaf.IsCompatible F.1 cover t := by
      intro i j
      cases i <;> cases j
      · rfl
      · change M.presheaf.map (homOfLE inf_le_left).op s =
          M.presheaf.map (homOfLE inf_le_right).op (0 : Γ(M, W))
        rw [map_zero]
        exact hzero (U ⊓ W) inf_le_right _
      · change M.presheaf.map (homOfLE inf_le_left).op (0 : Γ(M, W)) =
          M.presheaf.map (homOfLE inf_le_right).op s
        rw [map_zero]
        exact (hzero (W ⊓ U) inf_le_left _).symm
      · rfl
    obtain ⟨a, ha, _⟩ := F.existsUnique_gluing' cover V
      (fun i => homOfLE (hle i)) hcov t ht
    exact ⟨a, ha false⟩

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.restriction_bijective_across_zero_open
