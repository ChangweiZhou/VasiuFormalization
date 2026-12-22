import RequestProject.Reuse.NilpotentSplitTestMap
noncomputable section
namespace VasiuNilpotentSplitTest
universe uA uN uN'
variable (A : Type uA) [CommRing A]
  (N : Type uN) [NonUnitalCommRing N] [Module A N]
  [IsScalarTower A N N] [SMulCommClass A N N]
  (N' : Type uN') [NonUnitalCommRing N'] [Module A N']
  [IsScalarTower A N' N'] [SMulCommClass A N' N']
  (φ : N →ₙₐ[A] N')
/-- The actual nonunital algebra kernel, not a square-zero replacement. -/
abbrev kernelAlgebra : NonUnitalSubalgebra A N :=
  NonUnitalSubalgebra.comap φ (⊥ : NonUnitalSubalgebra A N')
/-- The genuine unitization of the kernel maps to the original unitization. -/
def kernelMap : Unitization A (kernelAlgebra A N N' φ) →+* Unitization A N :=
  map A (kernelAlgebra A N N' φ) N (NonUnitalSubalgebraClass.subtype (kernelAlgebra A N N' φ))
/-- Unitization preserves injectivity of the original algebra homomorphism. -/
theorem map_injective (hφ : Function.Injective φ) : Function.Injective (map A N N' φ) := by
  intro x y h
  apply Unitization.ext
  · simpa only [map_fst] using! congrArg (fun x : Unitization _ _ => x.fst) h
  · apply hφ
    simpa only [map_snd] using! congrArg (fun x : Unitization _ _ => x.snd) h
/-- The unitization map's kernel has zero base coordinate and actual nonunital-kernel coordinate. -/
theorem map_kernel_iff (x : Unitization A N) :
    x ∈ RingHom.ker (map A N N' φ) ↔ x.fst = 0 ∧ φ x.snd = 0 := by
  constructor
  · intro h
    exact ⟨by simpa only [map_fst, Unitization.fst_zero] using! congrArg (fun x : Unitization _ _ => x.fst) h,
      by simpa only [map_snd, Unitization.snd_zero] using! congrArg (fun x : Unitization _ _ => x.snd) h⟩
  · rintro ⟨hf, hs⟩
    apply Unitization.ext
    · simpa only [map_fst, Unitization.fst_zero] using! hf
    · simpa only [map_snd, Unitization.snd_zero] using! hs
/-- The kernel's unitization inclusion is genuinely injective. -/
theorem kernelMap_injective : Function.Injective (kernelMap A N N' φ) :=
  map_injective A (kernelAlgebra A N N' φ) N _ Subtype.val_injective
/-- On augmentation ideals, kernel inclusion has exactly the actual map kernel as image. -/
theorem kernelMap_augmentation_lift (y : Unitization A N)
    (hy : y ∈ RingHom.ker (map A N N' φ)) :
    ∃ x : Unitization A (kernelAlgebra A N N' φ),
      x ∈ RingHom.ker (augmentation A (kernelAlgebra A N N' φ)) ∧ kernelMap A N N' φ x = y := by
  obtain ⟨hf, hs⟩ := (map_kernel_iff A N N' φ y).mp hy
  let z : kernelAlgebra A N N' φ := ⟨y.snd, by
    change φ y.snd ∈ (⊥ : NonUnitalSubalgebra A N')
    exact NonUnitalAlgebra.mem_bot.mpr hs⟩
  refine ⟨(z : Unitization A (kernelAlgebra A N N' φ)), rfl, ?_⟩
  apply Unitization.ext
  · simpa only [kernelMap, map_fst, Unitization.fst_inr] using! hf.symm
  · simp only [kernelMap, map_snd, Unitization.snd_inr]
    rfl
/-- Every augmentation-kernel element lands in the actual map kernel. -/
theorem kernelMap_augmentation_mem (x : Unitization A (kernelAlgebra A N N' φ))
    (hx : x ∈ RingHom.ker (augmentation A (kernelAlgebra A N N' φ))) :
    kernelMap A N N' φ x ∈ RingHom.ker (map A N N' φ) := by
  apply (map_kernel_iff A N N' φ _).mpr
  constructor
  · simpa only [kernelMap, map_fst] using! hx
  · simp only [kernelMap, map_snd]
    change φ (x.snd : N) = 0
    exact NonUnitalAlgebra.mem_bot.mp x.snd.property
/-- The genuine kernel inclusion identifies the augmentation ideal with the map kernel. -/
theorem kernelMap_augmentation_ideal :
    Ideal.map (kernelMap A N N' φ) (RingHom.ker (augmentation A (kernelAlgebra A N N' φ))) =
      RingHom.ker (map A N N' φ) := by
  apply le_antisymm
  · apply (Ideal.map_le_iff_le_comap).mpr
    intro x hx
    exact kernelMap_augmentation_mem A N N' φ x hx
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := kernelMap_augmentation_lift A N N' φ y hy
    rw [← hxy]
    exact Ideal.mem_map_of_mem (kernelMap A N N' φ) hx
/-- The kernel's actual map to the quotient test algebra factors through augmentation. -/
theorem map_comp_kernelMap :
    (map A N N' φ).comp (kernelMap A N N' φ) =
      (sectionMap A N').comp (augmentation A (kernelAlgebra A N N' φ)) := by
  apply RingHom.ext
  intro x
  apply Unitization.ext
  · simp only [RingHom.comp_apply, map_fst, kernelMap]
    rfl
  · simp only [RingHom.comp_apply, kernelMap, map_snd]
    change φ (x.snd : N) = 0
    exact NonUnitalAlgebra.mem_bot.mp x.snd.property
end VasiuNilpotentSplitTest
