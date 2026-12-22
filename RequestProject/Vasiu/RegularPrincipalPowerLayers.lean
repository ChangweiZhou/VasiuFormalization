import RequestProject.Reuse.AnthropicDivisorProductAlgebra
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-! # Successive layers of a regular principal augmentation

Multiplication by the nth power of a regular generator identifies `C / I`
with the image of `I ^ n` in `C / I ^ (n + 1)`. For a split augmentation
`C →ₐ[B] B`, this identifies the layer with the actual coefficient ring `B`.
The image of one is the literal class of the nth parameter power.

These are successive infinitesimal layers, not global sections of divisor
line bundles or a Riemann--Roch theorem.
-/

noncomputable section
open nonZeroDivisors

namespace VasiuICM

variable {C : Type*} [CommRing C]

/-- The image of the nth ideal power is the kernel of the actual quotient
transition from the (n + 1)st thickening to the nth thickening. -/
theorem idealPowerLayer_eq_ker_factor (I : Ideal C) (n : ℕ) :
    Submodule.map (I ^ (n + 1)).mkQ (I ^ n) =
      (RingHom.ker (Ideal.Quotient.factorPowSucc I n)).restrictScalars C :=
  AnthropicDivisorSum.map_mkQ_eq_ker_factor
    (Ideal.pow_le_pow_right (Nat.le_succ n))

/-- Multiplication by `t ^ n` identifies `C / I` with `I ^ n / I ^ (n + 1)`.
The quotient layer is represented as its actual image in `C / I ^ (n + 1)`. -/
def regularPrincipalPowerLayerEquiv (I : Ideal C) {t : C}
    (ht : t ∈ nonZeroDivisors C) (hI : I = Ideal.span {t}) (n : ℕ) :
    (C ⧸ I) ≃ₗ[C] ↥(Submodule.map (I ^ (n + 1)).mkQ (I ^ n)) := by
  have hpow : I ^ n = Ideal.span {t ^ n} := by
    rw [hI, Ideal.span_singleton_pow]
  have hcolon : I = (I ^ (n + 1)).colon {t ^ n} := by
    rw [pow_succ, hpow,
      AnthropicDivisorSum.colon_span_singleton_mul ((nonZeroDivisors C).pow_mem ht n)]
  exact (Submodule.quotEquivOfEq _ _ hcolon).trans
    ((AnthropicDivisorSum.quotColonEquivMapSpan (I ^ (n + 1)) (t ^ n)).trans
      (LinearEquiv.ofEq _ _
        (congrArg (fun J : Ideal C => Submodule.map (I ^ (n + 1)).mkQ J) hpow.symm)))

theorem regularPrincipalPowerLayerEquiv_apply_mk (I : Ideal C) {t : C}
    (ht : t ∈ nonZeroDivisors C) (hI : I = Ideal.span {t}) (n : ℕ) (x : C) :
    (regularPrincipalPowerLayerEquiv I ht hI n (Ideal.Quotient.mk I x) :
        C ⧸ I ^ (n + 1)) =
      Ideal.Quotient.mk (I ^ (n + 1)) (x * t ^ n) := by
  rfl

theorem regularPrincipalPowerLayerEquiv_one (I : Ideal C) {t : C}
    (ht : t ∈ nonZeroDivisors C) (hI : I = Ideal.span {t}) (n : ℕ) :
    (regularPrincipalPowerLayerEquiv I ht hI n 1 : C ⧸ I ^ (n + 1)) =
      Ideal.Quotient.mk (I ^ (n + 1)) (t ^ n) := by
  simpa only [map_one, one_mul] using!
    regularPrincipalPowerLayerEquiv_apply_mk I ht hI n 1

variable {B : Type*} [CommRing B] [Algebra B C] (σ : C →ₐ[B] B) {t : C}

/-- A split augmentation identifies every successive regular-principal layer
with its original coefficient ring, using the given structure algebra. -/
def principalAugmentationPowerLayerEquiv
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (n : ℕ) :
    B ≃ₗ[B] ↥(Submodule.map ((RingHom.ker σ.toRingHom) ^ (n + 1)).mkQ
      ((RingHom.ker σ.toRingHom) ^ n)) :=
  (Ideal.quotientKerAlgEquivOfRightInverse
      (f := σ) (g := algebraMap B C) (fun b => σ.commutes b)).symm.toLinearEquiv ≪≫ₗ
    (regularPrincipalPowerLayerEquiv (RingHom.ker σ.toRingHom) ht hI n).restrictScalars B

theorem principalAugmentationPowerLayerEquiv_one
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (n : ℕ) :
    (principalAugmentationPowerLayerEquiv σ ht hI n 1 :
        C ⧸ (RingHom.ker σ.toRingHom) ^ (n + 1)) =
      Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) (t ^ n) := by
  change (regularPrincipalPowerLayerEquiv (RingHom.ker σ.toRingHom) ht hI n
      ((Ideal.quotientKerAlgEquivOfRightInverse
        (f := σ) (g := algebraMap B C) (fun b => σ.commutes b)).symm 1) :
      C ⧸ (RingHom.ker σ.toRingHom) ^ (n + 1)) = _
  rw [map_one]
  exact regularPrincipalPowerLayerEquiv_one (RingHom.ker σ.toRingHom) ht hI n

end VasiuICM

#print axioms VasiuICM.idealPowerLayer_eq_ker_factor
#print axioms VasiuICM.regularPrincipalPowerLayerEquiv
#print axioms VasiuICM.principalAugmentationPowerLayerEquiv
#print axioms VasiuICM.principalAugmentationPowerLayerEquiv_one
