import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Ideal.Maps

/-! # Canonical division after subtracting the actual augmentation

A regular principal augmentation kernel gives the literal decomposition
x = sigma(x) + t times the divided remainder. The divided remainder is a
linear operator, constructed from the actual multiplication map, and will
supply successive Taylor coefficients without selecting arbitrary jet bases.
-/

noncomputable section
open nonZeroDivisors

namespace VasiuICM

variable {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]

/-- Add a structural constant to a parameter multiple in the original ring. -/
def principalAugmentationDivisionStep (t : C) : (B × C) →ₗ[B] C :=
  (Algebra.linearMap B C).coprod (LinearMap.mul B C t)

@[simp]
theorem principalAugmentationDivisionStep_apply (t : C) (b : B) (x : C) :
    principalAugmentationDivisionStep t (b, x) = algebraMap B C b + t * x := rfl

theorem principalAugmentationDivisionStep_bijective (σ : C →ₐ[B] B) {t : C}
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) :
    Function.Bijective (principalAugmentationDivisionStep (B := B) t) := by
  have ht0 : σ t = 0 := by
    change t ∈ RingHom.ker σ.toRingHom
    rw [hI]
    exact Ideal.mem_span_singleton_self t
  constructor
  · rintro ⟨b, x⟩ ⟨c, y⟩ h
    change algebraMap B C b + t * x = algebraMap B C c + t * y at h
    have hbc : b = c := by
      have hs := congrArg σ h
      simpa [ht0] using! hs
    subst c
    have hmul : t * x = t * y := add_left_cancel h
    have hdiff : t * (x - y) = 0 := by rw [mul_sub, hmul, sub_self]
    have hxy : x = y := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp ht).1 _ hdiff)
    exact Prod.ext rfl hxy
  · intro x
    have hx : x - algebraMap B C (σ x) ∈ Ideal.span {t} := by
      rw [← hI]
      change σ (x - algebraMap B C (σ x)) = 0
      simp
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
    refine ⟨(σ x, y), ?_⟩
    rw [principalAugmentationDivisionStep_apply, ← hy, add_sub_cancel]

/-- Unique structural constant and divided remainder of an actual element. -/
def principalAugmentationDivisionEquiv (σ : C →ₐ[B] B) {t : C}
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) : C ≃ₗ[B] B × C :=
  (LinearEquiv.ofBijective (principalAugmentationDivisionStep t)
    (principalAugmentationDivisionStep_bijective σ ht hI)).symm

/-- The actual divided remainder is linear over the original coefficient ring. -/
def principalAugmentationDividedRemainder (σ : C →ₐ[B] B) {t : C}
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) : C →ₗ[B] C :=
  (LinearMap.snd B B C).comp (principalAugmentationDivisionEquiv σ ht hI).toLinearMap

theorem principalAugmentationDivisionEquiv_decomposition (σ : C →ₐ[B] B) {t : C}
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (x : C) :
    algebraMap B C (principalAugmentationDivisionEquiv σ ht hI x).1 +
      t * principalAugmentationDividedRemainder σ ht hI x = x :=
  (principalAugmentationDivisionEquiv σ ht hI).symm_apply_apply x

theorem principalAugmentationDivisionEquiv_fst (σ : C →ₐ[B] B) {t : C}
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (x : C) :
    (principalAugmentationDivisionEquiv σ ht hI x).1 = σ x := by
  have ht0 : σ t = 0 := by
    change t ∈ RingHom.ker σ.toRingHom
    rw [hI]
    exact Ideal.mem_span_singleton_self t
  have h := congrArg σ (principalAugmentationDivisionEquiv_decomposition σ ht hI x)
  simpa [ht0] using! h

/-- Subtracting the actual section value leaves the literal parameter multiple. -/
theorem principalAugmentationDividedRemainder_spec (σ : C →ₐ[B] B) {t : C}
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (x : C) :
    algebraMap B C (σ x) + t * principalAugmentationDividedRemainder σ ht hI x = x := by
  simpa only [principalAugmentationDivisionEquiv_fst] using!
    principalAugmentationDivisionEquiv_decomposition σ ht hI x

end VasiuICM

#print axioms VasiuICM.principalAugmentationDivisionEquiv
#print axioms VasiuICM.principalAugmentationDividedRemainder_spec
