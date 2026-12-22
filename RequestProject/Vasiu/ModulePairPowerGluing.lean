import RequestProject.Vasiu.ModulePairFramePowerKernel

/-! # Gluing actual local sections after a common power

A power which kills the literal overlap difference makes the correspondingly
scaled local sections glue in the original module sheaf.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules)

theorem pair_exists_gluing_of_pow_smul_overlap_eq_zero
    (T U V : X.Opens) (hUT : U ≤ T) (hVT : V ≤ T) (hcover : T ≤ U ⊔ V)
    (f : Γ(X, T)) (x : Γ(M, U)) (y : Γ(M, V)) (n : ℕ)
    (hxy : (X.presheaf.map (homOfLE (show U ⊓ V ≤ T from inf_le_left.trans hUT)).op f) ^ n •
      (M.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op x -
        M.presheaf.map (homOfLE (show U ⊓ V ≤ V from inf_le_right)).op y) = 0) :
    ∃ z : Γ(M, T),
      M.presheaf.map (homOfLE hUT).op z =
        (X.presheaf.map (homOfLE hUT).op f) ^ n • x ∧
      M.presheaf.map (homOfLE hVT).op z =
        (X.presheaf.map (homOfLE hVT).op f) ^ n • y := by
  let x' : Γ(M, U) := (X.presheaf.map (homOfLE hUT).op f) ^ n • x
  let y' : Γ(M, V) := (X.presheaf.map (homOfLE hVT).op f) ^ n • y
  have heq : M.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op x' =
      M.presheaf.map (homOfLE (show U ⊓ V ≤ V from inf_le_right)).op y' := by
    dsimp only [x', y']
    rw [M.map_smul, M.map_smul, map_pow, map_pow, RGlue.res_res', RGlue.res_res']
    apply sub_eq_zero.mp
    rw [← smul_sub]
    exact hxy
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩
  let cover : Bool → X.Opens := fun i => match i with | false => U | true => V
  have hle (i : Bool) : cover i ≤ T := by cases i; exact hUT; exact hVT
  have hcov : T ≤ ⨆ i, cover i := by
    intro p hp
    rcases hcover hp with h | h
    · exact Opens.mem_iSup.mpr ⟨false, h⟩
    · exact Opens.mem_iSup.mpr ⟨true, h⟩
  let t (i : Bool) : Γ(M, cover i) := match i with | false => x' | true => y'
  have ht : TopCat.Presheaf.IsCompatible F.1 cover t := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact heq
    · have hrev := congrArg (M.presheaf.map
        (homOfLE (show V ⊓ U ≤ U ⊓ V from le_inf inf_le_right inf_le_left)).op) heq
      simpa only [RGlue.res_res] using! hrev.symm
    · rfl
  obtain ⟨z, hz, _⟩ := F.existsUnique_gluing' cover T
    (fun i => homOfLE (hle i)) hcov t ht
  exact ⟨z, hz false, hz true⟩

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.pair_exists_gluing_of_pow_smul_overlap_eq_zero
