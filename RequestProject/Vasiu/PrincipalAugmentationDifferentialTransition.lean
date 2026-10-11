import RequestProject.Vasiu.PrincipalAugmentationDifferentialBasis
import RequestProject.Vasiu.WeierstrassCubicOriginNeighborhoodIdeal

/-! # Regular parameter changes in the actual first-jet basis

Two regular generators of the same augmentation kernel differ by a unit.
After pullback to the identity, their differential bases therefore differ by
the augmentation of that unit. The multiplier is constructed, not assumed.
-/

noncomputable section
open nonZeroDivisors
open scoped TensorProduct

namespace VasiuICM

variable {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
  (σ : C →ₐ[B] B)

theorem augmentationDifferential_mul {t : C} (ht : σ t = 0) (a : C) :
    letI : Algebra C B := σ.toRingHom.toAlgebra
    (1 : B) ⊗ₜ[C] KaehlerDifferential.D B C (a * t) =
      σ a • ((1 : B) ⊗ₜ[C] KaehlerDifferential.D B C t) := by
  letI : Algebra C B := σ.toRingHom.toAlgebra
  rw [Derivation.leibniz, TensorProduct.tmul_add,
    TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  simp only [TensorProduct.smul_tmul']
  change (σ a * 1) ⊗ₜ[C] KaehlerDifferential.D B C t +
      (σ t * 1) ⊗ₜ[C] KaehlerDifferential.D B C a =
    (σ a * 1) ⊗ₜ[C] KaehlerDifferential.D B C t
  simp only [ht, zero_mul, TensorProduct.zero_tmul, add_zero]

/-- The basis change between two regular equations of the same actual
augmentation kernel is multiplication by a unit of the coefficient ring. -/
theorem principalAugmentationDifferentialEquiv_transition {s t : C}
    (hs : s ∈ nonZeroDivisors C) (ht : t ∈ nonZeroDivisors C)
    (hIs : RingHom.ker σ.toRingHom = Ideal.span {s})
    (hIt : RingHom.ker σ.toRingHom = Ideal.span {t}) :
    letI : Algebra C B := σ.toRingHom.toAlgebra
    ∃ a : Bˣ, principalAugmentationDifferentialEquiv σ hs hIs 1 =
      (a : B) • principalAugmentationDifferentialEquiv σ ht hIt 1 := by
  letI : Algebra C B := σ.toRingHom.toAlgebra
  obtain ⟨u, hu⟩ := WeierstrassCubic.exists_unit_mul_of_regular_span_eq
    (isRegular_iff_mem_nonZeroDivisors.mpr ht) (hIs.symm.trans hIt)
  have ht0 : σ t = 0 := by
    change t ∈ RingHom.ker σ.toRingHom
    rw [hIt]
    exact Ideal.mem_span_singleton_self t
  refine ⟨Units.map σ.toMonoidHom u, ?_⟩
  rw [principalAugmentationDifferentialEquiv_one,
    principalAugmentationDifferentialEquiv_one]
  change (1 : B) ⊗ₜ[C] KaehlerDifferential.D B C s =
    σ (u : C) • ((1 : B) ⊗ₜ[C] KaehlerDifferential.D B C t)
  rw [hu, mul_comm t (u : C)]
  exact augmentationDifferential_mul σ ht0 (u : C)

end VasiuICM

#print axioms VasiuICM.augmentationDifferential_mul
#print axioms VasiuICM.principalAugmentationDifferentialEquiv_transition
