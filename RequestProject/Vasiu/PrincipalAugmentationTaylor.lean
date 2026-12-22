import RequestProject.Vasiu.PrincipalAugmentationDivisionRules
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! # The formal Taylor homomorphism from actual repeated division

The nth coefficient is the original augmentation after n applications of
the canonical divided remainder. The proved product rule gives the literal
Cauchy coefficient formula, hence an algebra homomorphism to formal power
series. No completeness or residue theorem is assumed.
-/

noncomputable section
open nonZeroDivisors
open scoped BigOperators

namespace VasiuICM

variable {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
  (σ : C →ₐ[B] B) {t : C}

/-- Read the actual constant term after successively dividing off the parameter. -/
def principalAugmentationTaylorCoefficient
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) : ℕ → C →ₗ[B] B
  | 0 => σ.toLinearMap
  | n + 1 => (principalAugmentationTaylorCoefficient ht hI n).comp
      (principalAugmentationDividedRemainder σ ht hI)

theorem principalAugmentationTaylorCoefficient_succ
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (n : ℕ) (x : C) :
    principalAugmentationTaylorCoefficient σ ht hI (n + 1) x =
      principalAugmentationTaylorCoefficient σ ht hI n
        (principalAugmentationDividedRemainder σ ht hI x) := rfl

theorem principalAugmentationTaylorCoefficient_constant
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (n : ℕ) (b : B) :
    principalAugmentationTaylorCoefficient σ ht hI n (algebraMap B C b) =
      if n = 0 then b else 0 := by
  cases n with
  | zero => simp [principalAugmentationTaylorCoefficient]
  | succ n =>
      rw [principalAugmentationTaylorCoefficient_succ,
        principalAugmentationDividedRemainder_constant, map_zero]
      simp

/-- Repeated actual division gives the Cauchy product coefficient formula. -/
theorem principalAugmentationTaylorCoefficient_mul
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (n : ℕ) (x y : C) :
    principalAugmentationTaylorCoefficient σ ht hI n (x * y) =
      ∑ p ∈ Finset.antidiagonal n,
        principalAugmentationTaylorCoefficient σ ht hI p.1 x *
          principalAugmentationTaylorCoefficient σ ht hI p.2 y := by
  induction n generalizing x y with
  | zero => simp [principalAugmentationTaylorCoefficient]
  | succ n ih =>
      rw [principalAugmentationTaylorCoefficient_succ,
        principalAugmentationDividedRemainder_mul, map_add,
        ← Algebra.smul_def, map_smul, ih, Finset.Nat.sum_antidiagonal_succ]
      change
        (∑ p ∈ Finset.antidiagonal n,
          principalAugmentationTaylorCoefficient σ ht hI p.1
              (principalAugmentationDividedRemainder σ ht hI x) *
            principalAugmentationTaylorCoefficient σ ht hI p.2 y) +
            σ x * principalAugmentationTaylorCoefficient σ ht hI n
              (principalAugmentationDividedRemainder σ ht hI y) = _
      exact add_comm _ _

/-- The genuine formal Taylor algebra homomorphism of the original augmented ring. -/
def principalAugmentationTaylor
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) : C →ₐ[B] PowerSeries B where
  toFun x := PowerSeries.mk (fun n => principalAugmentationTaylorCoefficient σ ht hI n x)
  map_zero' := by
    ext n
    simp only [PowerSeries.coeff_mk, map_zero]
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    simpa only [map_one] using!
      principalAugmentationTaylorCoefficient_constant σ ht hI n (1 : B)
  map_add' x y := by
    ext n
    simp only [PowerSeries.coeff_mk, map_add]
  map_mul' x y := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
    exact principalAugmentationTaylorCoefficient_mul σ ht hI n x y
  commutes' b := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.algebraMap_eq, PowerSeries.coeff_C]
    exact principalAugmentationTaylorCoefficient_constant σ ht hI n b

@[simp]
theorem principalAugmentationTaylor_coeff
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (n : ℕ) (x : C) :
    PowerSeries.coeff n (principalAugmentationTaylor σ ht hI x) =
      principalAugmentationTaylorCoefficient σ ht hI n x :=
  PowerSeries.coeff_mk n (fun i => principalAugmentationTaylorCoefficient σ ht hI i x)

end VasiuICM

#print axioms VasiuICM.principalAugmentationTaylorCoefficient_mul
#print axioms VasiuICM.principalAugmentationTaylor
