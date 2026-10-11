import RequestProject.Vasiu.PrincipalAugmentationTaylor
import RequestProject.Vasiu.PrincipalAugmentationJetTrace

/-! # The formal Taylor coefficients are the actual finite-jet coefficients

The infinite expansion and the accepted finite quotient coordinates are
proved to agree on each original ring element. In particular, the actual
finite-jet trace is the corresponding coefficient of the formal expansion.
-/

noncomputable section
open nonZeroDivisors

namespace VasiuICM

variable {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
  (σ : C →ₐ[B] B) {t : C}
  (ht : t ∈ nonZeroDivisors C)
  (hI : RingHom.ker σ.toRingHom = Ideal.span {t})

theorem principalAugmentationJetSplitEquiv_apply_mk_division (n : ℕ) (x : C) :
    principalAugmentationJetSplitEquiv σ ht hI n
      (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) x) =
        (σ x, Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ n)
          (principalAugmentationDividedRemainder σ ht hI x)) := by
  apply (principalAugmentationJetSplitEquiv σ ht hI n).symm.injective
  rw [LinearEquiv.symm_apply_apply, principalAugmentationJetSplitEquiv_symm_apply_mk]
  congr 1
  rw [mul_comm, principalAugmentationDividedRemainder_spec]

/-- The original finite-jet coordinate vector is given by actual repeated division. -/
theorem principalAugmentationJetCoefficientsEquiv_apply_mk_division
    (n : ℕ) (x : C) :
    principalAugmentationJetCoefficientsEquiv σ ht hI n
      (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ n) x) =
        fun i : Fin n => principalAugmentationTaylorCoefficient σ ht hI (i : ℕ) x := by
  induction n generalizing x with
  | zero =>
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      change Fin.cons (α := fun _ : Fin (n + 1) => B)
        (principalAugmentationJetSplitEquiv σ ht hI n
          (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) x)).1
        (principalAugmentationJetCoefficientsEquiv σ ht hI n
          (principalAugmentationJetSplitEquiv σ ht hI n
            (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) x)).2) = _
      rw [principalAugmentationJetSplitEquiv_apply_mk_division, ih]
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl

/-- The accepted genuine finite-jet trace is a coefficient of the literal Taylor map. -/
theorem principalAugmentationJetTopCoefficient_eq_taylor_coeff (n : ℕ) (x : C) :
    principalAugmentationJetTopCoefficient σ ht hI n
      (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) x) =
        PowerSeries.coeff n (principalAugmentationTaylor σ ht hI x) := by
  change principalAugmentationJetCoefficientsEquiv σ ht hI (n + 1)
    (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) x) (Fin.last n) = _
  rw [principalAugmentationJetCoefficientsEquiv_apply_mk_division,
    principalAugmentationTaylor_coeff]
  rfl

end VasiuICM

#print axioms VasiuICM.principalAugmentationJetCoefficientsEquiv_apply_mk_division
#print axioms VasiuICM.principalAugmentationJetTopCoefficient_eq_taylor_coeff
