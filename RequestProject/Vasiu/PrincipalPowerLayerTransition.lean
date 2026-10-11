import RequestProject.Vasiu.RegularPrincipalPowerLayers
import RequestProject.Vasiu.PrincipalAugmentationDifferentialTransition

/-! # Parameter changes on all successive identity-jet layers

The unit comparing two regular equations of the same augmentation kernel
acts on the nth successive layer by the nth power of its augmentation.
This keeps the original quotient and its actual coefficient action.
-/

noncomputable section
open nonZeroDivisors

namespace VasiuICM

variable {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
  (σ : C →ₐ[B] B)

theorem augmentationPowerLayer_mul {t : C}
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (n : ℕ) (a : C) :
    Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) (a * t ^ n) =
      σ a • Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) (t ^ n) := by
  have ha : a - algebraMap B C (σ a) ∈ RingHom.ker σ.toRingHom := by
    change σ (a - algebraMap B C (σ a)) = 0
    simp
  have ht : t ^ n ∈ (RingHom.ker σ.toRingHom) ^ n := by
    rw [hI, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  change (Submodule.Quotient.mk (a * t ^ n) :
      C ⧸ (RingHom.ker σ.toRingHom) ^ (n + 1)) =
    σ a • Submodule.Quotient.mk (t ^ n)
  rw [← Submodule.Quotient.mk_smul, Algebra.smul_def]
  apply Ideal.Quotient.eq.mpr
  rw [← sub_mul, pow_succ']
  exact Ideal.mul_mem_mul ha ht

/-- A single constructed coefficient unit controls every successive layer.
Its first power is the existing differential-frame transition scalar. -/
theorem principalAugmentationPowerLayerEquiv_transition {s t : C}
    (hs : s ∈ nonZeroDivisors C) (ht : t ∈ nonZeroDivisors C)
    (hIs : RingHom.ker σ.toRingHom = Ideal.span {s})
    (hIt : RingHom.ker σ.toRingHom = Ideal.span {t}) :
    ∃ a : Bˣ, ∀ n : ℕ,
      principalAugmentationPowerLayerEquiv σ hs hIs n 1 =
        (a : B) ^ n • principalAugmentationPowerLayerEquiv σ ht hIt n 1 := by
  obtain ⟨u, hu⟩ := WeierstrassCubic.exists_unit_mul_of_regular_span_eq
    (isRegular_iff_mem_nonZeroDivisors.mpr ht) (hIs.symm.trans hIt)
  refine ⟨Units.map σ.toMonoidHom u, fun n => ?_⟩
  apply Subtype.ext
  simp only [Submodule.coe_smul_of_tower, principalAugmentationPowerLayerEquiv_one]
  change Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) (s ^ n) =
    σ (u : C) ^ n •
      Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) (t ^ n)
  rw [hu, mul_pow, mul_comm (t ^ n) ((u : C) ^ n), ← map_pow]
  exact augmentationPowerLayer_mul σ hIt n ((u : C) ^ n)

end VasiuICM

#print axioms VasiuICM.augmentationPowerLayer_mul
#print axioms VasiuICM.principalAugmentationPowerLayerEquiv_transition
