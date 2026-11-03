import RequestProject.Reuse.FrameKernelSubmoduleCertificate

noncomputable section
namespace VasiuICM
variable (A P P' : Type*) [CommRing A] [AddCommGroup P] [Module A P]
    [AddCommGroup P'] [Module A P'] (I : Ideal A)

theorem idealModuleProduct_map_le (g : P →ₗ[A] P') :
    (idealModuleProduct A P I).map g ≤ idealModuleProduct A P' I := by
  rintro _ ⟨v,hv,rfl⟩
  refine Submodule.smul_induction_on hv ?_ ?_
  · intro a ha x hx
    rw [map_smul]
    exact Submodule.smul_mem_smul ha (show g x ∈ (⊤ : Submodule A P') from trivial)
  · intro x y hx hy
    rw [map_add]
    exact (idealModuleProduct A P' I).add_mem hx hy

theorem idealModuleProduct_equiv_map (e : P ≃ₗ[A] P') :
    (idealModuleProduct A P I).map e.toLinearMap = idealModuleProduct A P' I := by
  apply le_antisymm (idealModuleProduct_map_le A P P' I e.toLinearMap)
  intro v hv
  have hh : e.symm v ∈ idealModuleProduct A P I :=
    idealModuleProduct_map_le A P' P I e.symm.toLinearMap ⟨v,hv,rfl⟩
  exact ⟨e.symm v,hh,e.apply_symm_apply v⟩
end VasiuICM
