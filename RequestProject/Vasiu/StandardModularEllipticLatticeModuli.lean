import RequestProject.Vasiu.StandardModularEllipticLattice

/-!
# The represented period-lattice moduli quotient

This file constructs the actual complex period-lattice quotient needed before
the comparison with algebraic elliptic moduli.  Its equivalence relation is
nonzero complex homothety of the represented lattices; it is not a replacement
for the Weierstrass-model moduli in `StandardModularJLine`.

The exact integral action preserves this quotient by the scaled lattice
equality proved in `StandardModularEllipticLattice`.  The remaining Gate 3C
edge is the classical comparison of this lattice quotient with the actual
complex elliptic Weierstrass moduli, followed by descent to the `j`-line.
-/

namespace VasiuICM
namespace StandardModularEllipticLatticeModuli

open ModularCurveShimura
open StandardModularEllipticLattice
open StandardModularFullLevelReduction
open StandardModularHodgePeriod
open StandardModularRationalHodgeStabilizer

/-- Two actual period pairs define the same complex elliptic lattice up to a
nonzero complex homothety.  The direction records that multiplying the second
lattice by `s` gives the first. -/
def IsHomothetic (L K : PeriodPair) : Prop :=
  ∃ s : ℂ, s ≠ 0 ∧ ∀ w : ℂ, w ∈ K.lattice ↔ s * w ∈ L.lattice

theorem isHomothetic_refl (L : PeriodPair) : IsHomothetic L L := by
  refine ⟨1, one_ne_zero, ?_⟩
  intro w
  simp

theorem isHomothetic_symm {L K : PeriodPair}
    (h : IsHomothetic L K) : IsHomothetic K L := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s⁻¹, inv_ne_zero hs, ?_⟩
  intro w
  have hw := h (s⁻¹ * w)
  rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul] at hw
  exact hw.symm

theorem isHomothetic_trans {L K M : PeriodPair}
    (hLK : IsHomothetic L K) (hKM : IsHomothetic K M) :
    IsHomothetic L M := by
  obtain ⟨s, hs, hLK⟩ := hLK
  obtain ⟨t, ht, hKM⟩ := hKM
  refine ⟨s * t, mul_ne_zero hs ht, ?_⟩
  intro w
  rw [hKM, hLK]
  ring_nf

/-- The actual moduli set of complex period lattices up to homothety. -/
def periodLatticeSetoid : Setoid PeriodPair where
  r := IsHomothetic
  iseqv := ⟨isHomothetic_refl, @isHomothetic_symm, @isHomothetic_trans⟩

abbrev PeriodLatticeModuli := Quotient periodLatticeSetoid

/-- The actual homothety class of the period lattice attached to `J`. -/
noncomputable def periodLatticeModuliClass (J : HodgeDomain) :
    PeriodLatticeModuli :=
  Quotient.mk periodLatticeSetoid (periodPair J)

private theorem integral_period_denominator_ne_zero
    (z : IntegralMatrixGL2) (J : HodgeDomain) :
    ((z 1 1 : ℤ) : ℂ) - ((z 1 0 : ℤ) : ℂ) * period J ≠ 0 := by
  intro hden
  let q : RationalGL2 := integralMatrixPoint z
  let K := rationalConjugateHodgePoint q J
  have hperiod := period_rational_conjugation q J
  have hperiod' : period K =
      (((z 0 0 : ℤ) : ℂ) * period J - (z 0 1 : ℂ)) /
        (((z 1 1 : ℤ) : ℂ) - (z 1 0 : ℂ) * period J) := by
    simpa [K, q, rationalToRealGL2_integralMatrixPoint,
      integralMatrixToReals] using hperiod
  have : period K = 0 := by rw [hperiod', hden]; simp
  exact period_im_ne_zero K (by simp [this])

/-- Exact invariance of the represented period-lattice class under the
represented integral matrix action. -/
theorem periodLatticeModuliClass_integral_invariant
    (z : IntegralMatrixGL2) (J : HodgeDomain) :
    periodLatticeModuliClass
        (rationalConjugateHodgePoint (integralMatrixPoint z) J) =
      periodLatticeModuliClass J := by
  apply Quotient.sound
  have h : IsHomothetic (periodPair J)
      (periodPair (rationalConjugateHodgePoint (integralMatrixPoint z) J)) := by
    refine ⟨((z 1 1 : ℤ) : ℂ) - ((z 1 0 : ℤ) : ℂ) * period J, ?_, ?_⟩
    · exact integral_period_denominator_ne_zero z J
    · intro w
      simpa [periodPair, periodLattice, mul_comm] using!
        (scaled_periodLattice_mem_iff z J (w := w))
  exact isHomothetic_symm h

end StandardModularEllipticLatticeModuli
end VasiuICM
