import RequestProject.Vasiu.OriginalInvertiblePositiveDegrees
import RequestProject.Vasiu.OriginalCyclicOutgoingLimitMultiplication
import RequestProject.Vasiu.OriginalCyclicOutgoingLimitIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Degree one is the identity on the SAME limit; higher degrees are exactly
the proved cyclic operations. The product equation is geometrically produced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsNoetherianRing R]

def originalPositiveDegreeLimitMap (a : originalInvertiblePositiveDegrees R) :
    originalPrescribedDrinfeldLimitScheme R ⟶ originalPrescribedDrinfeldLimitScheme R :=
  if h : a.val=1 then 𝟙 _ else
    originalCyclicOutgoingLimitMap R a.val (originalPositiveDegree_two_le R a h) a.property.2

@[simp] theorem originalPositiveDegreeLimitMap_one :
    originalPositiveDegreeLimitMap R 1 = 𝟙 _ := by
  simp only [originalPositiveDegreeLimitMap, OneMemClass.coe_one, dite_true]

theorem originalPositiveDegreeLimitMap_of_two_le
    (a : originalInvertiblePositiveDegrees R) (ha : 2 ≤ a.val) :
    originalPositiveDegreeLimitMap R a = originalCyclicOutgoingLimitMap R a.val ha a.property.2 := by
  have h : a.val ≠ 1 := by omega
  simp only [originalPositiveDegreeLimitMap, h, dite_false]

theorem originalPositiveDegreeLimitMap_mul (a b : originalInvertiblePositiveDegrees R) :
    originalPositiveDegreeLimitMap R (a*b) =
      originalPositiveDegreeLimitMap R a ≫ originalPositiveDegreeLimitMap R b := by
  by_cases ha : a.val=1
  · have h : a=1 := Subtype.ext ha
    subst a
    simp only [one_mul,originalPositiveDegreeLimitMap_one,Category.id_comp]
  by_cases hb : b.val=1
  · have h : b=1 := Subtype.ext hb
    subst b
    simp only [mul_one,originalPositiveDegreeLimitMap_one,Category.comp_id]
  have ha2 := originalPositiveDegree_two_le R a ha
  have hb2 := originalPositiveDegree_two_le R b hb
  have hab2 : 2 ≤ (a*b).val := originalDegreeProduct_two_le a.val b.val ha2 hb2
  rw [originalPositiveDegreeLimitMap_of_two_le R (a*b) hab2,
    originalPositiveDegreeLimitMap_of_two_le R a ha2,
    originalPositiveDegreeLimitMap_of_two_le R b hb2]
  exact (originalCyclicOutgoingLimitMap_mul R a.val b.val ha2 hb2 a.property.2 b.property.2).symm

theorem originalPositiveDegreeLimitMap_ground (a : originalInvertiblePositiveDegrees R) :
    originalPositiveDegreeLimitMap R a ≫ originalPrescribedDrinfeldLimitBase R ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) =
    originalPrescribedDrinfeldLimitBase R ≫ Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) := by
  by_cases h : a.val=1
  · simp only [originalPositiveDegreeLimitMap,h,dite_true,Category.id_comp]
  · rw [originalPositiveDegreeLimitMap_of_two_le R a (originalPositiveDegree_two_le R a h)]
    exact originalCyclicOutgoingLimitMap_ground R a.val _ a.property.2

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPositiveDegreeLimitMap_mul
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPositiveDegreeLimitMap_ground
