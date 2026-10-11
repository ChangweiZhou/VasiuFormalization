import RequestProject.Vasiu.PrincipalAugmentationLaurentResidue
import RequestProject.Vasiu.PrincipalAugmentationTaylorSeparated
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Actual weighted coefficient residues on the original finite jets

A formal differential factor gives a linear functional on the original
augmentation-ideal quotient. Regular parameter division proves that the
formula descends. A unit factor makes this actual residue functional
surjective. This local statement gives no global residue reciprocity or
nonzero connecting obstruction.
-/

noncomputable section
open nonZeroDivisors

namespace VasiuICM

variable {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
  (σ : C →ₐ[B] B) {t : C}
  (ht : t ∈ nonZeroDivisors C)
  (hI : RingHom.ker σ.toRingHom = Ideal.span {t})

/-- Read the weighted Taylor coefficient on an original ring element. -/
def principalAugmentationWeightedCoefficient (n : ℕ) (g : PowerSeries B) : C →ₗ[B] B :=
  ((PowerSeries.coeff n).comp ((LinearMap.mul B (PowerSeries B)).flip g)).comp
    (principalAugmentationTaylor σ ht hI).toLinearMap

@[simp]
theorem principalAugmentationWeightedCoefficient_apply (n : ℕ) (g : PowerSeries B) (x : C) :
    principalAugmentationWeightedCoefficient σ ht hI n g x =
      PowerSeries.coeff n (principalAugmentationTaylor σ ht hI x * g) := rfl

/-- The literal weighted coefficient vanishes on the actual next ideal power. -/
theorem principalAugmentationWeightedCoefficient_eq_zero_of_mem
    (n : ℕ) (g : PowerSeries B) (x : C)
    (hx : x ∈ (RingHom.ker σ.toRingHom) ^ (n + 1)) :
    principalAugmentationWeightedCoefficient σ ht hI n g x = 0 := by
  rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [principalAugmentationWeightedCoefficient_apply,
    map_mul (principalAugmentationTaylor σ ht hI),
    map_pow (principalAugmentationTaylor σ ht hI),
    principalAugmentationTaylor_parameter, mul_assoc, PowerSeries.coeff_X_pow_mul',
    if_neg (Nat.not_succ_le_self n)]

/-- The weighted residue is a linear functional on the original finite-jet quotient. -/
def principalAugmentationWeightedJetResidue (n : ℕ) (g : PowerSeries B) :
    C ⧸ (RingHom.ker σ.toRingHom) ^ (n + 1) →ₗ[B] B := by
  let I := (RingHom.ker σ.toRingHom) ^ (n + 1)
  let p : Submodule B C := I.restrictScalars B
  let f := principalAugmentationWeightedCoefficient σ ht hI n g
  have hp : p ≤ LinearMap.ker f := by
    intro x hx
    exact principalAugmentationWeightedCoefficient_eq_zero_of_mem σ ht hI n g x hx
  exact (p.liftQ f hp).comp (Submodule.Quotient.restrictScalarsEquiv B I).symm.toLinearMap

@[simp]
theorem principalAugmentationWeightedJetResidue_mk (n : ℕ) (g : PowerSeries B) (x : C) :
    principalAugmentationWeightedJetResidue σ ht hI n g
      (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) x) =
        PowerSeries.coeff n (principalAugmentationTaylor σ ht hI x * g) := rfl

/-- The actual class of t^n has residue equal to the original factor's constant term. -/
theorem principalAugmentationWeightedJetResidue_parameter_pow (n : ℕ) (g : PowerSeries B) :
    principalAugmentationWeightedJetResidue σ ht hI n g
      (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) (t ^ n)) =
        PowerSeries.constantCoeff g := by
  rw [principalAugmentationWeightedJetResidue_mk, map_pow,
    principalAugmentationTaylor_parameter, PowerSeries.coeff_X_pow_mul']
  simp only [le_refl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- A unit differential factor makes the actual quotient residue surjective. -/
theorem principalAugmentationWeightedJetResidue_surjective
    (n : ℕ) (g : PowerSeries B) (hg : IsUnit g) :
    Function.Surjective (principalAugmentationWeightedJetResidue σ ht hI n g) := by
  obtain ⟨d, hd⟩ := isUnit_iff_exists_inv.mp (hg.map (PowerSeries.constantCoeff (R := B)))
  intro b
  refine ⟨(b * d) • Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) (t ^ n), ?_⟩
  rw [map_smul, principalAugmentationWeightedJetResidue_parameter_pow, smul_eq_mul]
  calc
    (b * d) * PowerSeries.constantCoeff g = b * (PowerSeries.constantCoeff g * d) := by ring
    _ = b := by rw [hd, mul_one]

/-- The descended original quotient functional is the literal Laurent residue. -/
theorem principalAugmentationWeightedJetResidue_mk_eq_laurent
    (n : ℕ) (g : PowerSeries B) (x : C) :
    principalAugmentationWeightedJetResidue σ ht hI n g
      (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) x) =
        formalDifferentialResidue
          (HahnSeries.single (-((n + 1 : ℕ) : ℤ)) 1 *
            HahnSeries.ofPowerSeries ℤ B (principalAugmentationTaylor σ ht hI x * g)) := by
  rw [principalAugmentationWeightedJetResidue_mk, formalDifferentialResidue_parameter_pole]

end VasiuICM

#print axioms VasiuICM.principalAugmentationWeightedJetResidue_surjective
#print axioms VasiuICM.principalAugmentationWeightedJetResidue_mk_eq_laurent
