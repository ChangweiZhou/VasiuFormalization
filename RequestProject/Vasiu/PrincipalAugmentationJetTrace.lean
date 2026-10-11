import RequestProject.Vasiu.PrincipalAugmentationJetCoefficients
import Mathlib.Algebra.Algebra.Bilinear

/-! # The actual product/top-coefficient trace on a principal jet algebra

The top coefficient is read from the accepted literal truncated-polynomial
coordinates. The pairing is defined using multiplication in the original
ideal-power quotient, not by transporting an arbitrary perfect pairing.
No global residue or cohomological trace statement is made here.
-/

noncomputable section
open nonZeroDivisors

namespace VasiuICM

variable {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
  (σ : C →ₐ[B] B) {t : C}
  (ht : t ∈ nonZeroDivisors C)
  (hI : RingHom.ker σ.toRingHom = Ideal.span {t})

/-- The top coefficient of the actual length n+1 quotient in the regular parameter. -/
def principalAugmentationJetTopCoefficient (n : ℕ) :
    C ⧸ (RingHom.ker σ.toRingHom) ^ (n + 1) →ₗ[B] B :=
  (LinearMap.proj (Fin.last n)).comp
    (principalAugmentationJetCoefficientsEquiv σ ht hI (n + 1)).toLinearMap

/-- Multiply in the original quotient, then extract its actual top coefficient. -/
def principalAugmentationJetTracePairing (n : ℕ) :
    C ⧸ (RingHom.ker σ.toRingHom) ^ (n + 1) →ₗ[B]
      C ⧸ (RingHom.ker σ.toRingHom) ^ (n + 1) →ₗ[B] B :=
  (LinearMap.mul B (C ⧸ (RingHom.ker σ.toRingHom) ^ (n + 1))).compr₂
    (principalAugmentationJetTopCoefficient σ ht hI n)

/-- Coefficients of the actual low parameter monomials are Kronecker vectors. -/
theorem principalAugmentationJetCoefficientsEquiv_monomial
    (n : ℕ) (i : Fin (n + 1)) :
    principalAugmentationJetCoefficientsEquiv σ ht hI (n + 1)
      (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) (t ^ (i : ℕ))) =
      Pi.single i 1 := by
  have h := principalAugmentationJetCoefficientsEquiv_apply_sum σ ht hI
    (n + 1) (Pi.single i (1 : B))
  have hs : (∑ j : Fin (n + 1), algebraMap B C ((Pi.single i (1 : B) : Fin (n + 1) → B) j) *
      t ^ (j : ℕ)) = t ^ (i : ℕ) := by
    classical
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [Pi.single_apply, hji, Ne.symm hji]
    · simp
  rw [hs] at h
  exact h

/-- The trace of a parameter monomial is one exactly at the top degree. -/
theorem principalAugmentationJetTopCoefficient_monomial (n m : ℕ) :
    principalAugmentationJetTopCoefficient σ ht hI n
      (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) (t ^ m)) =
      if m = n then 1 else 0 := by
  by_cases hm : m ≤ n
  · let i : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
    change principalAugmentationJetCoefficientsEquiv σ ht hI (n + 1)
      (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1))
        (t ^ (i : ℕ))) (Fin.last n) = _
    rw [principalAugmentationJetCoefficientsEquiv_monomial]
    simp [i, Pi.single_apply, Fin.ext_iff, eq_comm]
  · have hmn : n + 1 ≤ m := by omega
    have hp : t ^ m ∈ (RingHom.ker σ.toRingHom) ^ (n + 1) := by
      rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact pow_dvd_pow t hmn
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
    exact (if_neg (by omega)).symm

/-- The product pairing has the literal reverse-identity matrix on parameter powers. -/
theorem principalAugmentationJetTracePairing_monomials (n i j : ℕ) :
    principalAugmentationJetTracePairing σ ht hI n
      (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) (t ^ i))
      (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) (t ^ j)) =
      if i + j = n then 1 else 0 := by
  change principalAugmentationJetTopCoefficient σ ht hI n
    (Ideal.Quotient.mk _ (t ^ i) * Ideal.Quotient.mk _ (t ^ j)) = _
  rw [← map_mul, ← pow_add]
  exact principalAugmentationJetTopCoefficient_monomial σ ht hI n (i + j)

end VasiuICM

#print axioms VasiuICM.principalAugmentationJetTopCoefficient
#print axioms VasiuICM.principalAugmentationJetTracePairing_monomials
