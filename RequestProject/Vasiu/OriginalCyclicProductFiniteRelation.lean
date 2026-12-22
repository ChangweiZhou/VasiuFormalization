import RequestProject.Vasiu.OriginalCyclicNestedFiniteProduct
import RequestProject.Vasiu.OriginalCyclicOutgoingEqualLevelSource
import RequestProject.Vasiu.OriginalDegreeRaisedCyclicDoubleIndex
import RequestProject.Vasiu.OriginalCyclicLimitProductOfFiniteRelation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual nested quotient geometry and the proved equal-level outgoing
square supply the precise finite relation on the original chosen stages. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (e d : ℕ) (he : 2 ≤ e) (hd : 2 ≤ d)
  (hue : IsUnit (e : CoordinateRing R)) (hud : IsUnit (d : CoordinateRing R))

theorem originalCyclicProductFiniteRelation_produced :
    OriginalCyclicProductFiniteRelation R e d he hd hue hud := by
  intro i
  letI : NeZero e := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0<2) he)⟩
  letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0<2) hd)⟩
  letI := originalThreeLevel_div_three_neZero R i
  let k := originalThreeLevelDegreeRaise R d hd hud i
  let j := originalThreeLevelDegreeRaise R e he hue k
  let p := originalThreeLevelDegreeRaise R (e*d) (originalDegreeProduct_two_le e d he hd)
    (originalDegreeProduct_isUnit R e d hue hud) i
  have hj : j.val.val=e*(3*(d*(i.val.val/3))) := by
    dsimp only [j]
    rw [originalThreeLevelDegreeRaise_val]
    exact congrArg (fun n => e*n) (originalThreeLevelDegreeRaise_middleIndex R d hd hud i)
  have h := originalCyclicNested_finiteProduct R
    (originalPrescribedDrinfeldAlgebra R j.val j.property)
    (originalPrescribedDrinfeldAlgebra R k.val k.property)
    e d (i.val.val/3) he hd hj
    (originalThreeLevelDegreeRaise_middleIndex R d hd hud i)
    (originalPrescribedDrinfeldAlgebra R i.val i.property)
    (originalThreeLevel_eq_three_mul_div R i)
  have hs := originalCyclicOutgoingMap_equalLevelSource R
    (originalThreeLevelDegreeRaise_product_le_comp R e d he hd hue hud i) p.property
    (originalPrescribedDrinfeldAlgebra R p.val p.property)
    (originalPrescribedDrinfeldAlgebra R j.val j.property)
    (originalPrescribedDrinfeldAlgebra R i.val i.property)
    (e*d) (i.val.val/3) (originalDegreeProduct_two_le e d he hd)
    (originalThreeLevelDegreeRaise_cyclicIndex R (e*d) (originalDegreeProduct_two_le e d he hd)
      (originalDegreeProduct_isUnit R e d hue hud) i)
    (originalNestedProductIndex e d (i.val.val/3) hj)
    (originalThreeLevel_eq_three_mul_div R i) i.property
  have hh := h.trans hs
  simpa only [originalCyclicRaisedStageMap, originalThreeLevelDegreeRaise_div_three, k, j, p] using! hh

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicProductFiniteRelation_produced
