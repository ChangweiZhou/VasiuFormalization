import RequestProject.Vasiu.StandardModularIntegralAdjointAlgebra
import RequestProject.Foundations.InvolutionFixedLocalization
import RequestProject.Concrete.LocalizedIntegers

/-!
# Actual localization of the integral modular deck quotient

The integral adjoint ring is the fixed subalgebra of the actual deck
involution on the actual integral level-three coordinate ring. The theorem
below identifies its localization with that same fixed algebra over the
localized base. Thus its tensor product with the fraction field really is
the generic quotient algebra, rather than merely a rational specialization
of its defining formulas.

The hypothesis that 2 is a unit is explicit. For the arithmetic application
the base is the localization at a prime p at least 5. No domain assumption
is needed for the algebraic localization statement itself.
-/

noncomputable section
namespace VasiuICM
namespace StandardModularIntegralAdjointQuotient
open StandardModularIntegralLevelThree
open StandardModularIntegralDeckInvolution
open scoped TensorProduct

variable (R : Type) [CommRing R] (K : Type) [CommRing K] [Algebra R K]

/-- The actual coordinate localization map restricted to the deck invariants. -/
def adjointCoordMap : adjointSubalgebra R →+* adjointSubalgebra K :=
  ((coordMap R K).comp (adjointSubalgebra R).val.toRingHom).codRestrict
    (adjointSubalgebra K).toSubring fun a => by
    change sigmaRingHom K (coordMap R K a) = coordMap R K a
    rw [← coordMap_sigmaRingHom]
    exact congrArg (coordMap R K) ((mem_adjointSubalgebra_iff R _).mp a.property)

@[simp] theorem adjointCoordMap_val (a : adjointSubalgebra R) :
    (adjointCoordMap R K a : CoordinateRing K) = coordMap R K (a : CoordinateRing R) := rfl

instance algebraAdjointLocalization : Algebra (adjointSubalgebra R) (adjointSubalgebra K) :=
  (adjointCoordMap R K).toAlgebra

/-- The restricted localization map is compatible with the actual base maps. -/
theorem adjointCoordMap_algebraMap (r : R) :
    adjointCoordMap R K (algebraMap R (adjointSubalgebra R) r) =
      algebraMap K (adjointSubalgebra K) (algebraMap R K r) := by
  apply Subtype.ext
  exact coordMap_algebraMap R K r

/-- The integral deck-invariant ring localizes to the deck-invariant ring
over the localized base, by averaging actual numerators. -/
theorem isLocalization_adjointSubalgebra (M : Submonoid R) [IsLocalization M K]
    (h2 : IsUnit (2 : R)) :
    IsLocalization (Algebra.algebraMapSubmonoid (adjointSubalgebra R) M)
      (adjointSubalgebra K) := by
  letI : Algebra (CoordinateRing R) (CoordinateRing K) := instAlgebraCoordinateRing R K
  letI : SMul (CoordinateRing R) (CoordinateRing K) :=
    (instAlgebraCoordinateRing R K).toSMul
  haveI : IsScalarTower R (CoordinateRing R) (CoordinateRing K) :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := CoordinateRing R)
      (A := CoordinateRing K) fun r => by
      rw [IsScalarTower.algebraMap_apply R K (CoordinateRing K)]
      exact (coordMap_algebraMap R K r).symm
  haveI := isLocalization_coordinateRing R M K
  exact InvolutionFixedLocalization.isLocalization_fixed M
    (sigmaAlg R) ((sigmaAlg K).restrictScalars R)
    (sigmaRingHom_sigmaRingHom R)
    (fun a => (coordMap_sigmaRingHom R K a).symm) h2

/-- The actual generic-base-change algebra of the integral quotient is the
invariant algebra of the generic cover. -/
def adjointTensorEquiv (M : Submonoid R) [IsLocalization M K]
    (h2 : IsUnit (2 : R)) :
    (adjointSubalgebra R ⊗[R] K) ≃ₐ[adjointSubalgebra R] adjointSubalgebra K := by
  haveI := isLocalization_adjointSubalgebra R K M h2
  exact IsLocalization.algEquiv
    (Algebra.algebraMapSubmonoid (adjointSubalgebra R) M) _ _

/-- On the integral quotient algebra, the actual generic equivalence is
exactly the restricted coordinate map. -/
@[simp] theorem adjointTensorEquiv_includeLeft (M : Submonoid R) [IsLocalization M K]
    (h2 : IsUnit (2 : R)) (a : adjointSubalgebra R) :
    adjointTensorEquiv R K M h2
      (algebraMap (adjointSubalgebra R) (adjointSubalgebra R ⊗[R] K) a) =
      adjointCoordMap R K a :=
  (adjointTensorEquiv R K M h2).commutes a

/-- The required averaging denominator is invertible at the actual
arithmetic base for `p ≥ 5`. -/
theorem isUnit_two_intLocalizedAt (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsUnit (2 : IntLocalizedAt p hp) := by
  have hm : (2 : ℤ) ∈ intPrimeCompl p hp := by
    rw [mem_intPrimeCompl_iff hp]
    intro hd
    have hd' : p ∣ 2 := by exact_mod_cast hd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd'
    omega
  simpa using! IsLocalization.map_units (IntLocalizedAt p hp)
    (⟨2, hm⟩ : intPrimeCompl p hp)

/-- At the actual arithmetic ring `ℤ_(p)`, the generic quotient algebra is
the rational deck-invariant algebra. The inverse of 2 is proved to exist
from `p ≥ 5`; no generic-identification hypothesis is supplied. -/
def modularAdjointTensorEquiv (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :=
  adjointTensorEquiv (IntLocalizedAt p hp) ℚ (nonZeroDivisors (IntLocalizedAt p hp))
    (isUnit_two_intLocalizedAt p hp hp5)

end StandardModularIntegralAdjointQuotient
end VasiuICM
#print axioms VasiuICM.StandardModularIntegralAdjointQuotient.isLocalization_adjointSubalgebra
#print axioms VasiuICM.StandardModularIntegralAdjointQuotient.adjointTensorEquiv
#print axioms VasiuICM.StandardModularIntegralAdjointQuotient.modularAdjointTensorEquiv
