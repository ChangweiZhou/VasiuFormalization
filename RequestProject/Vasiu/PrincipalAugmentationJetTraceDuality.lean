import RequestProject.Vasiu.PrincipalAugmentationJetTrace
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Data.Fin.Rev

/-! # Perfectness of the actual principal-jet product trace

The original parameter monomials form the accepted jet basis. The literal
product/top-coefficient pairing has the reverse-identity matrix in that
basis, so its induced map to the algebraic dual is an isomorphism over any
commutative coefficient ring. This is local algebraic duality only.
-/

noncomputable section
open nonZeroDivisors Module

namespace VasiuICM

/-- Reverse the coefficient vector; this is its own linear inverse. -/
def jetReverseCoordinates (B : Type*) [CommRing B] (n : ℕ) :
    (Fin n → B) ≃ₗ[B] (Fin n → B) where
  toFun a i := a i.rev
  invFun a i := a i.rev
  left_inv a := by ext i; exact congrArg a (Fin.rev_rev i)
  right_inv a := by ext i; exact congrArg a (Fin.rev_rev i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem jetReverseCoordinates_single (B : Type*) [CommRing B]
    (n : ℕ) (i : Fin n) :
    jetReverseCoordinates B n (Pi.single i (1 : B)) = Pi.single i.rev 1 := by
  ext j
  change (Pi.single i (1 : B) : Fin n → B) j.rev =
    (Pi.single i.rev (1 : B) : Fin n → B) j
  by_cases h : j = i.rev
  · subst j
    calc
      (Pi.single i (1 : B) : Fin n → B) i.rev.rev =
          (Pi.single i (1 : B) : Fin n → B) i :=
        congrArg (Pi.single i (1 : B) : Fin n → B) (Fin.rev_rev i)
      _ = 1 := Pi.single_eq_same (M := fun _ : Fin n => B) i 1
      _ = (Pi.single i.rev (1 : B) : Fin n → B) i.rev :=
        (Pi.single_eq_same (M := fun _ : Fin n => B) i.rev 1).symm
  · have h' : j.rev ≠ i := by
      intro he
      apply h
      simpa only [Fin.rev_rev] using! congrArg Fin.rev he
    simp [h, h']

variable {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
  (σ : C →ₐ[B] B) {t : C}
  (ht : t ∈ nonZeroDivisors C)
  (hI : RingHom.ker σ.toRingHom = Ideal.span {t})

/-- The basis consists of the actual parameter monomials in the original quotient. -/
def principalAugmentationJetBasis (n : ℕ) :
    Basis (Fin (n + 1)) B (C ⧸ (RingHom.ker σ.toRingHom) ^ (n + 1)) :=
  Basis.ofEquivFun (principalAugmentationJetCoefficientsEquiv σ ht hI (n + 1))

theorem principalAugmentationJetBasis_coefficients (n : ℕ) (i : Fin (n + 1)) :
    principalAugmentationJetCoefficientsEquiv σ ht hI (n + 1)
      (principalAugmentationJetBasis σ ht hI n i) = Pi.single i 1 := by
  simp only [principalAugmentationJetBasis, Basis.coe_ofEquivFun,
    LinearEquiv.apply_symm_apply]

theorem principalAugmentationJetBasis_apply (n : ℕ) (i : Fin (n + 1)) :
    principalAugmentationJetBasis σ ht hI n i =
      Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) (t ^ (i : ℕ)) := by
  apply (principalAugmentationJetCoefficientsEquiv σ ht hI (n + 1)).injective
  rw [principalAugmentationJetBasis_coefficients,
    principalAugmentationJetCoefficientsEquiv_monomial]

/-- An explicit inverse exists for the map with the computed reverse-identity matrix. -/
def principalAugmentationJetPerfectEquiv (n : ℕ) :
    (C ⧸ (RingHom.ker σ.toRingHom) ^ (n + 1)) ≃ₗ[B]
      Module.Dual B (C ⧸ (RingHom.ker σ.toRingHom) ^ (n + 1)) :=
  principalAugmentationJetCoefficientsEquiv σ ht hI (n + 1) ≪≫ₗ
    jetReverseCoordinates B (n + 1) ≪≫ₗ
    (principalAugmentationJetCoefficientsEquiv σ ht hI (n + 1)).symm ≪≫ₗ
    (principalAugmentationJetBasis σ ht hI n).toDualEquiv

theorem principalAugmentationJetPerfectEquiv_basis
    (n : ℕ) (i j : Fin (n + 1)) :
    principalAugmentationJetPerfectEquiv σ ht hI n
      (principalAugmentationJetBasis σ ht hI n i)
      (principalAugmentationJetBasis σ ht hI n j) =
      if (i : ℕ) + (j : ℕ) = n then 1 else 0 := by
  let E := principalAugmentationJetCoefficientsEquiv σ ht hI (n + 1)
  let b := principalAugmentationJetBasis σ ht hI n
  have hr : E.symm (jetReverseCoordinates B (n + 1) (E (b i))) = b i.rev := by
    apply E.injective
    rw [E.apply_symm_apply]
    change jetReverseCoordinates B (n + 1)
      (principalAugmentationJetCoefficientsEquiv σ ht hI (n + 1)
        (principalAugmentationJetBasis σ ht hI n i)) =
      principalAugmentationJetCoefficientsEquiv σ ht hI (n + 1)
        (principalAugmentationJetBasis σ ht hI n i.rev)
    rw [principalAugmentationJetBasis_coefficients,
      principalAugmentationJetBasis_coefficients, jetReverseCoordinates_single]
  change b.toDual (E.symm (jetReverseCoordinates B (n + 1) (E (b i)))) (b j) = _
  rw [hr, b.toDual_apply]
  have hc : i.rev = j ↔ (i : ℕ) + (j : ℕ) = n := by
    rw [Fin.ext_iff]
    simp only [Fin.val_rev]
    omega
  simp only [hc]

/-- The explicit perfect equivalence is the literal product/top-coefficient pairing. -/
theorem principalAugmentationJetTracePairing_eq_perfect (n : ℕ) :
    principalAugmentationJetTracePairing σ ht hI n =
      (principalAugmentationJetPerfectEquiv σ ht hI n).toLinearMap := by
  apply (principalAugmentationJetBasis σ ht hI n).ext
  intro i
  apply (principalAugmentationJetBasis σ ht hI n).ext
  intro j
  change principalAugmentationJetTracePairing σ ht hI n
      (principalAugmentationJetBasis σ ht hI n i)
      (principalAugmentationJetBasis σ ht hI n j) =
    principalAugmentationJetPerfectEquiv σ ht hI n
      (principalAugmentationJetBasis σ ht hI n i)
      (principalAugmentationJetBasis σ ht hI n j)
  rw [principalAugmentationJetPerfectEquiv_basis,
    principalAugmentationJetBasis_apply, principalAugmentationJetBasis_apply,
    principalAugmentationJetTracePairing_monomials]

/-- Local perfectness is proved over the original commutative base ring. -/
theorem principalAugmentationJetTracePairing_bijective (n : ℕ) :
    Function.Bijective (principalAugmentationJetTracePairing σ ht hI n) := by
  rw [principalAugmentationJetTracePairing_eq_perfect]
  exact (principalAugmentationJetPerfectEquiv σ ht hI n).bijective

end VasiuICM

#print axioms VasiuICM.principalAugmentationJetTracePairing_eq_perfect
#print axioms VasiuICM.principalAugmentationJetTracePairing_bijective
