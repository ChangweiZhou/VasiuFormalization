import RequestProject.Vasiu.PrincipalAugmentationTaylorJets
import Mathlib.RingTheory.LaurentSeries

/-! # Literal Laurent coefficient residues of the actual principal jets

This is the coefficient residue on formal differential expressions f dX.
Its trace on an actual parameter principal part agrees with the accepted
finite-jet trace. No algebraic target-differential identification or global
residue theorem is asserted.
-/

noncomputable section
open nonZeroDivisors

namespace VasiuICM

variable {B : Type*} [CommRing B]

/-- The coefficient residue of a formal differential expression f dX. -/
def formalDifferentialResidue : LaurentSeries B →ₗ[B] B :=
  HahnSeries.coeff.linearMap (-1 : ℤ)

/-- Formal derivatives have zero coefficient residue, in every characteristic. -/
theorem formalDifferentialResidue_derivative (f : LaurentSeries B) :
    formalDifferentialResidue (LaurentSeries.derivative B f) = 0 := by
  change (LaurentSeries.derivative B f).coeff (-1) = 0
  simp [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]

/-- The literal pole of order n+1 reads the nth regular coefficient. -/
theorem formalDifferentialResidue_parameter_pole (n : ℕ) (f : PowerSeries B) :
    formalDifferentialResidue
      (HahnSeries.single (-((n + 1 : ℕ) : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ B f) =
        PowerSeries.coeff n f := by
  change (HahnSeries.single (-((n + 1 : ℕ) : ℤ)) 1 *
    HahnSeries.ofPowerSeries ℤ B f).coeff (-1) = _
  rw [HahnSeries.coeff_single_mul, one_mul]
  have hi : (-1 : ℤ) - (-((n + 1 : ℕ) : ℤ)) = (n : ℤ) := by omega
  rw [hi, HahnSeries.ofPowerSeries_apply_coeff]

variable {C : Type*} [CommRing C] [Algebra B C]
  (σ : C →ₐ[B] B) {t : C}
  (ht : t ∈ nonZeroDivisors C)
  (hI : RingHom.ker σ.toRingHom = Ideal.span {t})

/-- The accepted genuine jet trace is the literal formal Laurent residue. -/
theorem principalAugmentationJetTopCoefficient_eq_laurent_residue (n : ℕ) (x : C) :
    principalAugmentationJetTopCoefficient σ ht hI n
      (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) x) =
        formalDifferentialResidue
          (HahnSeries.single (-((n + 1 : ℕ) : ℤ)) 1 *
            HahnSeries.ofPowerSeries ℤ B (principalAugmentationTaylor σ ht hI x)) := by
  rw [formalDifferentialResidue_parameter_pole,
    principalAugmentationJetTopCoefficient_eq_taylor_coeff]

end VasiuICM

#print axioms VasiuICM.formalDifferentialResidue_derivative
#print axioms VasiuICM.principalAugmentationJetTopCoefficient_eq_laurent_residue
