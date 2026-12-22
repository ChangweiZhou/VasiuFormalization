import RequestProject.Vasiu.OriginalThreeDegreeRaiseComposition
import RequestProject.Vasiu.OriginalCyclicLimitProductProjection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Conditional receiver only: actual finite quotient-composition geometry
must produce the stated relation before multiplicativity is asserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (e d : ℕ) (he : 2 ≤ e) (hd : 2 ≤ d)
  (hue : IsUnit (e : CoordinateRing R)) (hud : IsUnit (d : CoordinateRing R))

def OriginalCyclicProductFiniteRelation : Prop :=
  ∀ i : ThreeDivisibleUnitDrinfeldLevel R,
    originalCyclicRaisedStageMap R e he hue (originalThreeLevelDegreeRaise R d hd hud i) ≫
      originalCyclicRaisedStageMap R d hd hud i =
    originalPrescribedDrinfeldTransitionMap R
      (originalThreeLevelDegreeRaise_product_le_comp R e d he hd hue hud i)
      (originalThreeLevelDegreeRaise R (e*d) (originalDegreeProduct_two_le e d he hd)
        (originalDegreeProduct_isUnit R e d hue hud) i).property
      (originalPrescribedDrinfeldAlgebra R
        (originalThreeLevelDegreeRaise R (e*d) (originalDegreeProduct_two_le e d he hd)
          (originalDegreeProduct_isUnit R e d hue hud) i).val
        (originalThreeLevelDegreeRaise R (e*d) (originalDegreeProduct_two_le e d he hd)
          (originalDegreeProduct_isUnit R e d hue hud) i).property)
      (originalPrescribedDrinfeldAlgebra R
        (originalThreeLevelDegreeRaise R e he hue (originalThreeLevelDegreeRaise R d hd hud i)).val
        (originalThreeLevelDegreeRaise R e he hue (originalThreeLevelDegreeRaise R d hd hud i)).property) ≫
    originalCyclicRaisedStageMap R (e*d) (originalDegreeProduct_two_le e d he hd)
      (originalDegreeProduct_isUnit R e d hue hud) i

theorem originalCyclicLimitProduct_of_finiteRelation
    (hfinite : OriginalCyclicProductFiniteRelation R e d he hd hue hud) :
    originalCyclicOutgoingLimitMap R e he hue ≫ originalCyclicOutgoingLimitMap R d hd hud =
    originalCyclicOutgoingLimitMap R (e*d) (originalDegreeProduct_two_le e d he hd)
      (originalDegreeProduct_isUnit R e d hue hud) := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit R).hom_ext
  intro i
  change _ ≫ originalPrescribedDrinfeldLimitProjection R i.unop =
    _ ≫ originalPrescribedDrinfeldLimitProjection R i.unop
  rw [originalCyclicLimitProduct_projection, hfinite i.unop,
    originalCyclicOutgoingLimitMap_projection]
  rw [← Category.assoc, originalPrescribedDrinfeldLimitProjection_compat R
    (originalThreeLevelDegreeRaise_product_le_comp R e d he hd hue hud i.unop)]
  rfl

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicLimitProduct_of_finiteRelation
