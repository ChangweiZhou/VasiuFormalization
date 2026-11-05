import RequestProject.Reuse.NilpotentSplitTestKernelNilpotent
noncomputable section
namespace VasiuNilpotentSplitTest
universe uA uN uN'
variable (A : Type uA) [CommRing A]
  (N : Type uN) [NonUnitalCommRing N] [Module A N]
  [IsScalarTower A N N] [SMulCommClass A N N]
  (N' : Type uN') [NonUnitalCommRing N'] [Module A N']
  [IsScalarTower A N' N'] [SMulCommClass A N' N']
  (φ : N →ₙₐ[A] N')
theorem map_kernel_le_augmentation_original_type :
    RingHom.ker (map A N N' φ) ≤ RingHom.ker (augmentation A N) := by
  exact map_kernel_le_augmentation A N N' φ

theorem map_kernel_pow_eq_bot_original_type (d : ℕ)
    (hd : (RingHom.ker (augmentation A N))^d = ⊥) :
    (RingHom.ker (map A N N' φ))^d = ⊥ := by
  exact map_kernel_pow_eq_bot A N N' φ d hd

theorem kernel_augmentation_pow_eq_bot_original_type (d : ℕ)
    (hd : (RingHom.ker (augmentation A N))^d = ⊥) :
    (RingHom.ker (augmentation A (kernelAlgebra A N N' φ)))^d = ⊥ := by
  exact kernel_augmentation_pow_eq_bot A N N' φ d hd

end VasiuNilpotentSplitTest
