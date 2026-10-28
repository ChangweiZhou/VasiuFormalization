import RequestProject.Vasiu.ProjectiveFormalFreeTopCoefficient
import Mathlib.LinearAlgebra.Finsupp.Pi

/-! Explicit finite coefficient coordinates for the ACTUAL top ordered
Laurent quotient. This is a finite free model, not a completion comparison. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] (m : ℕ) (n : ℤ)

def negativeLaurentWeightCoordinateEquiv (N : ℕ) :
    negativeLaurentWeightModule R N n ≃ₗ[R] ((negativeLaurentWeights N n) → R) := by
  letI : Fintype (negativeLaurentWeights N n) := (negativeLaurentWeights_finite N n).fintype
  exact (Finsupp.supportedEquivFinsupp (R := R) (negativeLaurentWeights N n)).trans
    (Finsupp.linearEquivFunOnFinite R R (negativeLaurentWeights N n))

def orderedLaurentTopQuotientFiniteCoordinates :
    (OrderedLaurentWeightTerm R (m+1) (m+1) n ⧸
      LinearMap.range (orderedLaurentWeightDifferential R (m+1) m n)) ≃ₗ[R]
        ((negativeLaurentWeights (m+1) n) → R) :=
  (orderedLaurentTopQuotientEquiv R m n).symm.trans
    (negativeLaurentWeightCoordinateEquiv R n (m+1))

theorem orderedLaurentTopQuotient_free :
    Module.Free R (OrderedLaurentWeightTerm R (m+1) (m+1) n ⧸
      LinearMap.range (orderedLaurentWeightDifferential R (m+1) m n)) := by
  letI : Fintype (negativeLaurentWeights (m+1) n) :=
    (negativeLaurentWeights_finite (m+1) n).fintype
  exact Module.Free.of_equiv (orderedLaurentTopQuotientFiniteCoordinates R m n).symm

end VasiuICM
#print axioms VasiuICM.orderedLaurentTopQuotientFiniteCoordinates
#print axioms VasiuICM.orderedLaurentTopQuotient_free
