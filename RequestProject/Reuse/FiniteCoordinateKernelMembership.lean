import RequestProject.Reuse.FiniteCoordinateReductionKernel

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (r : A →+* B)
  (l t : Type*) [Fintype l] [Fintype t]

theorem finiteCoordinateReduction_mem_kernel_product
    (v : (l → A) × (t → A)) :
    v ∈ idealModuleProduct A ((l → A) × (t → A)) (RingHom.ker r) ↔
      finiteCoordinateReduction A B r l t v = 0 := by
  rw [← finiteCoordinateReduction_kernel A B r l t]
  rfl

end VasiuICM
