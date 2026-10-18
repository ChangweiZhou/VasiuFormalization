import RequestProject.Vasiu.PrincipalAugmentationTaylorSeparated
import Mathlib.RingTheory.LaurentSeries

/-! # The actual Taylor map on rational germs

Extend the already constructed Taylor homomorphism of a Noetherian local
augmented domain to its fraction field. This is the rational-germ map needed
to compare the existing principal-part residue with a meromorphic differential.
It is not a global residue theorem or a function-field/stalk comparison.
-/

noncomputable section
open nonZeroDivisors

namespace VasiuICM

variable {B C : Type*} [Field B] [CommRing C] [IsDomain C] [Algebra B C]
  [IsNoetherianRing C] [IsLocalRing C]
  (σ : C →ₐ[B] B) {t : C}
  (ht : t ∈ nonZeroDivisors C)
  (hI : RingHom.ker σ.toRingHom = Ideal.span {t})

/-- The unique fraction-field extension of the literal original Taylor map. -/
def principalAugmentationFractionTaylor : FractionRing C →+* LaurentSeries B :=
  IsFractionRing.lift
    (g := (HahnSeries.ofPowerSeries ℤ B).comp
      (principalAugmentationTaylor σ ht hI).toRingHom)
    (HahnSeries.ofPowerSeries_injective.comp
    (principalAugmentationTaylor_injective σ ht hI))

@[simp]
theorem principalAugmentationFractionTaylor_algebraMap (x : C) :
    principalAugmentationFractionTaylor σ ht hI (algebraMap C (FractionRing C) x) =
      HahnSeries.ofPowerSeries ℤ B (principalAugmentationTaylor σ ht hI x) := by
  exact IsFractionRing.lift_algebraMap _ x

/-- No rational germ is lost by the Laurent expansion. -/
theorem principalAugmentationFractionTaylor_injective :
    Function.Injective (principalAugmentationFractionTaylor σ ht hI) :=
  (principalAugmentationFractionTaylor σ ht hI).injective

/-- The actual pole denominator becomes the literal Laurent monomial. -/
theorem principalAugmentationFractionTaylor_parameter_pole (x : C) (n : ℕ) :
    principalAugmentationFractionTaylor σ ht hI
      (algebraMap C (FractionRing C) x /
        algebraMap C (FractionRing C) t ^ n) =
      HahnSeries.single (-(n : ℤ)) 1 *
        HahnSeries.ofPowerSeries ℤ B (principalAugmentationTaylor σ ht hI x) := by
  rw [map_div₀, map_pow, principalAugmentationFractionTaylor_algebraMap,
    principalAugmentationFractionTaylor_algebraMap, principalAugmentationTaylor_parameter,
    HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, div_eq_mul_inv,
    HahnSeries.inv_single]
  simp only [one_pow, inv_one, nsmul_eq_mul, mul_one]
  exact mul_comm _ _

end VasiuICM

#print axioms VasiuICM.principalAugmentationFractionTaylor_injective
#print axioms VasiuICM.principalAugmentationFractionTaylor_parameter_pole
