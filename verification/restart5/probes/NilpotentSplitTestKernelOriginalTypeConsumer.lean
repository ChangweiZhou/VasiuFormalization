import RequestProject.Reuse.NilpotentSplitTestKernel
noncomputable section
namespace VasiuNilpotentSplitTest
universe uA uN uN'
variable (A : Type uA) [CommRing A]
  (N : Type uN) [NonUnitalCommRing N] [Module A N]
  [IsScalarTower A N N] [SMulCommClass A N N]
  (N' : Type uN') [NonUnitalCommRing N'] [Module A N']
  [IsScalarTower A N' N'] [SMulCommClass A N' N']
  (φ : N →ₙₐ[A] N')
def kernelAlgebra_originalType : NonUnitalSubalgebra A N := by
  exact kernelAlgebra A N N' φ

def kernelMap_originalType : Unitization A (kernelAlgebra A N N' φ) →+* Unitization A N := by
  exact kernelMap A N N' φ

theorem map_injective_originalType (hφ : Function.Injective φ) : Function.Injective (map A N N' φ) := by
  exact map_injective A N N' φ hφ

theorem map_kernel_iff_originalType (x : Unitization A N) :
    x ∈ RingHom.ker (map A N N' φ) ↔ x.fst = 0 ∧ φ x.snd = 0 := by
  exact map_kernel_iff A N N' φ x

theorem kernelMap_injective_originalType : Function.Injective (kernelMap A N N' φ) := by
  exact kernelMap_injective A N N' φ

theorem kernelMap_augmentation_lift_originalType (y : Unitization A N)
    (hy : y ∈ RingHom.ker (map A N N' φ)) :
    ∃ x : Unitization A (kernelAlgebra A N N' φ),
      x ∈ RingHom.ker (augmentation A (kernelAlgebra A N N' φ)) ∧ kernelMap A N N' φ x = y := by
  exact kernelMap_augmentation_lift A N N' φ y hy

theorem kernelMap_augmentation_mem_originalType (x : Unitization A (kernelAlgebra A N N' φ))
    (hx : x ∈ RingHom.ker (augmentation A (kernelAlgebra A N N' φ))) :
    kernelMap A N N' φ x ∈ RingHom.ker (map A N N' φ) := by
  exact kernelMap_augmentation_mem A N N' φ x hx

theorem kernelMap_augmentation_ideal_originalType :
    Ideal.map (kernelMap A N N' φ) (RingHom.ker (augmentation A (kernelAlgebra A N N' φ))) =
      RingHom.ker (map A N N' φ) := by
  exact kernelMap_augmentation_ideal A N N' φ

theorem map_comp_kernelMap_originalType :
    (map A N N' φ).comp (kernelMap A N N' φ) =
      (sectionMap A N').comp (augmentation A (kernelAlgebra A N N' φ)) := by
  exact map_comp_kernelMap A N N' φ

end VasiuNilpotentSplitTest
