import RequestProject.Vasiu.OriginalCyclicProductFiniteRelation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Multiplication of the actual SAME-limit cyclic operations, with the
finite quotient-composition relation produced rather than assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (e d : ℕ) (he : 2 ≤ e) (hd : 2 ≤ d)
  (hue : IsUnit (e : CoordinateRing R)) (hud : IsUnit (d : CoordinateRing R))

theorem originalCyclicOutgoingLimitMap_mul :
    originalCyclicOutgoingLimitMap R e he hue ≫ originalCyclicOutgoingLimitMap R d hd hud =
      originalCyclicOutgoingLimitMap R (e*d) (originalDegreeProduct_two_le e d he hd)
        (originalDegreeProduct_isUnit R e d hue hud) :=
  originalCyclicLimitProduct_of_finiteRelation R e d he hd hue hud
    (originalCyclicProductFiniteRelation_produced R e d he hd hue hud)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingLimitMap_mul
