import RequestProject.Vasiu.RegularPrincipalConormal
import RequestProject.Vasiu.SplitAugmentationConormal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The differential basis of a regular principal augmentation

The coefficient ring itself is identified with the conormal module and then
with the identity pullback of differentials. One maps to the literal first
derivative of the produced regular parameter.
-/

noncomputable section
open nonZeroDivisors
open scoped TensorProduct

namespace VasiuICM

variable {B C : Type*} [CommRing B] [CommRing C]

def principalIdealConormalEquiv (I : Ideal C) {t : C}
    (ht : t ∈ nonZeroDivisors C) (hI : I = Ideal.span {t}) :
    (C ⧸ I) ≃ₗ[C] I.Cotangent := by
  subst I
  exact regularPrincipalConormalEquiv ht

theorem principalIdealConormalEquiv_one (I : Ideal C) {t : C}
    (ht : t ∈ nonZeroDivisors C) (hI : I = Ideal.span {t}) :
    principalIdealConormalEquiv I ht hI 1 =
      I.toCotangent ⟨t, by rw [hI]; exact Ideal.mem_span_singleton_self t⟩ := by
  subst I
  exact regularPrincipalConormalEquiv_one ht

variable [Algebra B C] (σ : C →ₐ[B] B) {t : C}

def principalAugmentationConormalEquiv
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) :
    B ≃ₗ[B] (RingHom.ker σ.toRingHom).Cotangent :=
  (Ideal.quotientKerAlgEquivOfRightInverse
      (f := σ) (g := algebraMap B C) (fun b => σ.commutes b)).symm.toLinearEquiv ≪≫ₗ
    (principalIdealConormalEquiv (RingHom.ker σ.toRingHom) ht hI).restrictScalars B

theorem principalAugmentationConormalEquiv_one
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) :
    principalAugmentationConormalEquiv σ ht hI 1 =
      (RingHom.ker σ.toRingHom).toCotangent
        ⟨t, by rw [hI]; exact Ideal.mem_span_singleton_self t⟩ := by
  change principalIdealConormalEquiv (RingHom.ker σ.toRingHom) ht hI
      ((Ideal.quotientKerAlgEquivOfRightInverse
        (f := σ) (g := algebraMap B C) (fun b => σ.commutes b)).symm 1) = _
  rw [map_one]
  exact principalIdealConormalEquiv_one (RingHom.ker σ.toRingHom) ht hI

def principalAugmentationDifferentialEquiv
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) :
    letI : Algebra C B := σ.toRingHom.toAlgebra
    B ≃ₗ[B] B ⊗[C] Ω[C⁄B] := by
  letI : Algebra C B := σ.toRingHom.toAlgebra
  exact (principalAugmentationConormalEquiv σ ht hI).trans
    (splitAugmentationConormalEquiv σ)

theorem principalAugmentationDifferentialEquiv_one
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) :
    letI : Algebra C B := σ.toRingHom.toAlgebra
    principalAugmentationDifferentialEquiv σ ht hI 1 =
      (1 : B) ⊗ₜ[C] KaehlerDifferential.D B C t := by
  letI : Algebra C B := σ.toRingHom.toAlgebra
  change splitAugmentationConormalEquiv σ
    (principalAugmentationConormalEquiv σ ht hI 1) = _
  rw [principalAugmentationConormalEquiv_one]
  exact splitAugmentationConormalEquiv_toCotangent σ _

end VasiuICM

#print axioms VasiuICM.principalAugmentationDifferentialEquiv
#print axioms VasiuICM.principalAugmentationDifferentialEquiv_one
