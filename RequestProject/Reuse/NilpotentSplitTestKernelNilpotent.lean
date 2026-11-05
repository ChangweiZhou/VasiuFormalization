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
/-- The genuine map kernel is contained in the augmentation ideal. -/
theorem map_kernel_le_augmentation :
    RingHom.ker (map A N N' φ) ≤ RingHom.ker (augmentation A N) := by
  intro x hx
  exact ((map_kernel_iff A N N' φ x).mp hx).1

/-- The same augmentation nilpotence bound controls the genuine map kernel. -/
theorem map_kernel_pow_eq_bot (d : ℕ)
    (hd : (RingHom.ker (augmentation A N))^d = ⊥) :
    (RingHom.ker (map A N N' φ))^d = ⊥ := by
  apply le_antisymm _ bot_le
  rw [← hd]
  exact pow_le_pow_left' (map_kernel_le_augmentation A N N' φ) d

/-- The actual nonunital kernel's augmentation ideal inherits the same bound. -/
theorem kernel_augmentation_pow_eq_bot (d : ℕ)
    (hd : (RingHom.ker (augmentation A N))^d = ⊥) :
    (RingHom.ker (augmentation A (kernelAlgebra A N N' φ)))^d = ⊥ := by
  apply (Ideal.map_eq_bot_iff_of_injective (kernelMap_injective A N N' φ)).mp
  rw [Ideal.map_pow, kernelMap_augmentation_ideal]
  exact map_kernel_pow_eq_bot A N N' φ d hd

end VasiuNilpotentSplitTest
