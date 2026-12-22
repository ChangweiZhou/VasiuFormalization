import RequestProject.Vasiu.PrincipalAugmentationDivision
import Mathlib.Tactic.Ring

/-! # Product and parameter identities of the actual divided remainder -/

noncomputable section
open nonZeroDivisors

namespace VasiuICM

variable {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]

theorem regularParameter_mul_left_cancel {t x y : C}
    (ht : t ∈ nonZeroDivisors C) (h : t * x = t * y) : x = y := by
  apply sub_eq_zero.mp
  apply (mem_nonZeroDivisors_iff.mp ht).1
  rw [mul_sub, h, sub_self]

variable (σ : C →ₐ[B] B) {t : C}
  (ht : t ∈ nonZeroDivisors C) (hI : RingHom.ker σ.toRingHom = Ideal.span {t})

theorem principalAugmentationDividedRemainder_constant (b : B) :
    principalAugmentationDividedRemainder σ ht hI (algebraMap B C b) = 0 := by
  apply regularParameter_mul_left_cancel ht
  rw [mul_zero]
  have h := principalAugmentationDividedRemainder_spec σ ht hI (algebraMap B C b)
  simp only [σ.commutes, Algebra.algebraMap_self] at h
  exact add_eq_left.mp h

theorem principalAugmentationDividedRemainder_parameter_mul (x : C) :
    principalAugmentationDividedRemainder σ ht hI (t * x) = x := by
  apply regularParameter_mul_left_cancel ht
  have ht0 : σ t = 0 := by
    change t ∈ RingHom.ker σ.toRingHom
    rw [hI]
    exact Ideal.mem_span_singleton_self t
  simpa [ht0] using! principalAugmentationDividedRemainder_spec σ ht hI (t * x)

/-- The literal divided remainder satisfies its one-sided product rule. -/
theorem principalAugmentationDividedRemainder_mul (x y : C) :
    principalAugmentationDividedRemainder σ ht hI (x * y) =
      principalAugmentationDividedRemainder σ ht hI x * y +
        algebraMap B C (σ x) * principalAugmentationDividedRemainder σ ht hI y := by
  apply regularParameter_mul_left_cancel ht
  apply add_left_cancel (a := algebraMap B C (σ (x * y)))
  calc
    algebraMap B C (σ (x * y)) +
        t * principalAugmentationDividedRemainder σ ht hI (x * y) = x * y :=
      principalAugmentationDividedRemainder_spec σ ht hI (x * y)
    _ = (algebraMap B C (σ x) + t * principalAugmentationDividedRemainder σ ht hI x) * y := by
      rw [principalAugmentationDividedRemainder_spec]
    _ = algebraMap B C (σ x) *
          (algebraMap B C (σ y) + t * principalAugmentationDividedRemainder σ ht hI y) +
        t * principalAugmentationDividedRemainder σ ht hI x * y := by
      rw [principalAugmentationDividedRemainder_spec σ ht hI y]
      ring
    _ = algebraMap B C (σ (x * y)) + t *
        (principalAugmentationDividedRemainder σ ht hI x * y +
          algebraMap B C (σ x) * principalAugmentationDividedRemainder σ ht hI y) := by
      simp only [map_mul]
      ring

end VasiuICM

#print axioms VasiuICM.principalAugmentationDividedRemainder_parameter_mul
#print axioms VasiuICM.principalAugmentationDividedRemainder_mul
