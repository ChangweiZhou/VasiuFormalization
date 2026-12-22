import RequestProject.Vasiu.PrincipalAugmentationJetSplit
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Fin

/-! # Coefficients of a regular principal augmentation jet

Iterating the canonical constant-term splitting identifies the nth jet with
its n coefficients in the original base ring.
-/

noncomputable section
open nonZeroDivisors
open scoped BigOperators

namespace VasiuICM

variable {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
    (σ : C →ₐ[B] B) {t : C}

/-- A regular principal split augmentation has unique coefficients through
degree `n - 1`. The recursion uses its actual constant-term splitting. -/
def principalAugmentationJetCoefficientsEquiv
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) :
    (n : ℕ) → (C ⧸ (RingHom.ker σ.toRingHom) ^ n) ≃ₗ[B] (Fin n → B)
  | 0 => by
      haveI : Subsingleton (C ⧸ (RingHom.ker σ.toRingHom) ^ 0) :=
        Submodule.Quotient.subsingleton_iff.mpr (by simp)
      exact LinearEquiv.ofSubsingleton _ _
  | n + 1 =>
      principalAugmentationJetSplitEquiv σ ht hI n ≪≫ₗ
        (LinearEquiv.refl B B).prodCongr
          (principalAugmentationJetCoefficientsEquiv ht hI n) ≪≫ₗ
        Fin.consLinearEquiv B (fun _ : Fin (n + 1) => B)

/-- The inverse recursion adds the constant coefficient and the parameter
times the jet represented by the remaining coefficients. -/
theorem principalAugmentationJetCoefficientsEquiv_symm_succ
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t})
    (n : ℕ) (a : Fin (n + 1) → B) :
    (principalAugmentationJetCoefficientsEquiv σ ht hI (n + 1)).symm a =
      (principalAugmentationJetSplitEquiv σ ht hI n).symm
        (a 0, (principalAugmentationJetCoefficientsEquiv σ ht hI n).symm
          (fun i => a i.succ)) := by
  rfl

/-- The inverse coefficient map is the actual truncated polynomial in the
regular parameter, with coefficients embedded using the given algebra map. -/
theorem principalAugmentationJetCoefficientsEquiv_symm_apply
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t})
    (n : ℕ) (a : Fin n → B) :
    (principalAugmentationJetCoefficientsEquiv σ ht hI n).symm a =
      Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ n)
        (∑ i : Fin n, algebraMap B C (a i) * t ^ (i : ℕ)) := by
  induction n with
  | zero =>
      change (0 : C ⧸ (RingHom.ker σ.toRingHom) ^ 0) = _
      simp
      all_goals exact (map_zero _).symm
  | succ n ih =>
      rw [principalAugmentationJetCoefficientsEquiv_symm_succ, ih,
        principalAugmentationJetSplitEquiv_symm_apply_mk]
      congr 1
      simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
        Fin.val_succ, pow_succ, Finset.sum_mul, mul_assoc]

/-- Reading the coefficients of the actual truncated polynomial recovers
the supplied vector. -/
theorem principalAugmentationJetCoefficientsEquiv_apply_sum
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t})
    (n : ℕ) (a : Fin n → B) :
    principalAugmentationJetCoefficientsEquiv σ ht hI n
        (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ n)
          (∑ i : Fin n, algebraMap B C (a i) * t ^ (i : ℕ))) = a := by
  rw [← principalAugmentationJetCoefficientsEquiv_symm_apply σ ht hI n a]
  exact (principalAugmentationJetCoefficientsEquiv σ ht hI n).apply_symm_apply a

end VasiuICM

#print axioms VasiuICM.principalAugmentationJetCoefficientsEquiv
#print axioms VasiuICM.principalAugmentationJetCoefficientsEquiv_symm_succ
#print axioms VasiuICM.principalAugmentationJetCoefficientsEquiv_symm_apply
#print axioms VasiuICM.principalAugmentationJetCoefficientsEquiv_apply_sum
