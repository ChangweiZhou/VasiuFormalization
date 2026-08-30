import RequestProject.Vasiu.StandardModularEllipticLatticeModuli

/-!
# The descended represented period-lattice class

The represented period lattice is already invariant under the exact integral
stabilizer.  This file descends that class through the exact normalized
rational Hodge quotient and transports it across the proved full-level
quotient equivalence.

This is an actual quotient-level object, not the missing comparison with
complex elliptic Weierstrass moduli.  In particular, this file does not choose
a `j`-invariant or assert analytic uniformization.
-/

namespace VasiuICM
namespace StandardModularPeriodLatticeQuotient

open ModularCurveShimura
open StandardModularEllipticLatticeModuli
open StandardModularFullLevelComplexReduction
open StandardModularHodgePeriod
open StandardModularRationalHodgeStabilizer

/-- The actual period-lattice homothety class descended to the exact
normalized rational Hodge quotient. -/
noncomputable def rationalHodgePeriodLatticeModuliClass
    (x : RationalHodgeQuotient) : PeriodLatticeModuli :=
  Quotient.lift periodLatticeModuliClass (by
    intro J K hJK
    obtain ⟨z, hJK⟩ :=
      (rationalHodgeRel_iff_exists_integralMatrixPoint J K).mp hJK
    have hK : K = rationalConjugateHodgePoint (integralMatrixPoint z) J := by
      apply Subtype.ext
      exact hJK
    rw [hK]
    exact (periodLatticeModuliClass_integral_invariant z J).symm) x

@[simp]
theorem rationalHodgePeriodLatticeModuliClass_mk
    (J : HodgeDomain) :
    rationalHodgePeriodLatticeModuliClass
      (Quotient.mk rationalHodgeSetoid J) = periodLatticeModuliClass J := by
  rfl

/-- The descended period-lattice class on the represented full-level complex
quotient. -/
noncomputable def fullLevelPeriodLatticeModuliClass
    (x : ComplexShimuraPoints fullLevel) : PeriodLatticeModuli :=
  rationalHodgePeriodLatticeModuliClass (fullToRationalHodgeQuotient x)

theorem fullLevelPeriodLatticeModuliClass_identityRepresentative
    (x : ComplexShimuraPoints fullLevel) :
    fullLevelPeriodLatticeModuliClass x =
      periodLatticeModuliClass (identityRepresentative x) := by
  rfl

end StandardModularPeriodLatticeQuotient
end VasiuICM
