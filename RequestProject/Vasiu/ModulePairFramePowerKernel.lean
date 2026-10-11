import RequestProject.Vasiu.ModuleFrameBasicOpenClearing
import RequestProject.Reuse.AnthropicAffineSectionBases

/-! # Power torsion on an actual two-frame cover

Vanishing on the two localized frame charts yields one common power killing
the original section. This is the kernel part of localization on the cover.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules)

theorem section_eq_zero_of_pair_restrictions
    (T U V : X.Opens) (hUT : U ≤ T) (hVT : V ≤ T) (hcover : T ≤ U ⊔ V)
    (x : Γ(M, T))
    (hU : M.presheaf.map (homOfLE hUT).op x = 0)
    (hV : M.presheaf.map (homOfLE hVT).op x = 0) : x = 0 := by
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩
  let cover : Bool → X.Opens := fun i => match i with | false => U | true => V
  have hle (i : Bool) : cover i ≤ T := by cases i; exact hUT; exact hVT
  have hcov : T ≤ ⨆ i, cover i := by
    intro p hp
    rcases hcover hp with h | h
    · exact Opens.mem_iSup.mpr ⟨false, h⟩
    · exact Opens.mem_iSup.mpr ⟨true, h⟩
  apply F.eq_of_locally_eq' cover T (fun i => homOfLE (hle i)) hcov
  intro i
  rw [map_zero]
  cases i
  · exact hU
  · exact hV

/-- A common power kills the actual original section on the whole two-chart cover. -/
theorem pair_frame_exists_pow_smul_eq_zero
    (T U V : X.Opens) (hUT : U ≤ T) (hVT : V ≤ T) (hcover : T ≤ U ⊔ V)
    (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U) (hU : IsCompact U.1)
    (η : Γ(M, V)) (hη : IsFrameOn η V) (hV : IsCompact V.1)
    (f : Γ(X, T)) (x : Γ(M, T))
    (hxU : M.presheaf.map
      (homOfLE (X.basicOpen_le (X.presheaf.map (homOfLE hUT).op f))).op
      (M.presheaf.map (homOfLE hUT).op x) = 0)
    (hxV : M.presheaf.map
      (homOfLE (X.basicOpen_le (X.presheaf.map (homOfLE hVT).op f))).op
      (M.presheaf.map (homOfLE hVT).op x) = 0) :
    ∃ n : ℕ, f ^ n • x = 0 := by
  obtain ⟨m, hm⟩ := frame_exists_pow_smul_eq_zero ξ hξ hU
    (X.presheaf.map (homOfLE hUT).op f) (M.presheaf.map (homOfLE hUT).op x) hxU
  obtain ⟨n, hn⟩ := frame_exists_pow_smul_eq_zero η hη hV
    (X.presheaf.map (homOfLE hVT).op f) (M.presheaf.map (homOfLE hVT).op x) hxV
  refine ⟨m + n, section_eq_zero_of_pair_restrictions M T U V hUT hVT hcover _ ?_ ?_⟩
  · rw [M.map_smul, map_pow, pow_add, mul_comm, mul_smul, hm, smul_zero]
  · rw [M.map_smul, map_pow, pow_add, mul_smul, hn, smul_zero]

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.pair_frame_exists_pow_smul_eq_zero
