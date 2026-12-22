import RequestProject.Vasiu.OriginalThreeDivisibleDegreeRaise

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual degree-raised original indices. Equal numerical levels are compared
by the existing divisibility arrows, avoiding casts of chosen stage algebras. -/
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem originalDegreeProduct_two_le (e d : ℕ) (he : 2 ≤ e) (hd : 2 ≤ d) :
    2 ≤ e*d := le_trans he (Nat.le_mul_of_pos_right e (lt_of_lt_of_le (by decide) hd))

theorem originalDegreeProduct_isUnit (e d : ℕ)
    (hue : IsUnit (e : CoordinateRing R)) (hud : IsUnit (d : CoordinateRing R)) :
    IsUnit ((e*d : ℕ) : CoordinateRing R) := by
  simpa only [Nat.cast_mul] using! hue.mul hud

theorem originalThreeLevelDegreeRaise_comp_val (e d : ℕ) (he : 2 ≤ e) (hd : 2 ≤ d)
    (hue : IsUnit (e : CoordinateRing R)) (hud : IsUnit (d : CoordinateRing R))
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (originalThreeLevelDegreeRaise R e he hue
      (originalThreeLevelDegreeRaise R d hd hud i)).val.val = (e*d)*i.val.val := by
  simp only [originalThreeLevelDegreeRaise_val, Nat.mul_assoc]

theorem originalThreeLevelDegreeRaise_product_le_comp (e d : ℕ) (he : 2 ≤ e) (hd : 2 ≤ d)
    (hue : IsUnit (e : CoordinateRing R)) (hud : IsUnit (d : CoordinateRing R))
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    originalThreeLevelDegreeRaise R (e*d) (originalDegreeProduct_two_le e d he hd)
      (originalDegreeProduct_isUnit R e d hue hud) i ≤
    originalThreeLevelDegreeRaise R e he hue (originalThreeLevelDegreeRaise R d hd hud i) := by
  change (e*d)*i.val.val ∣ e*(d*i.val.val)
  rw [Nat.mul_assoc]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalThreeLevelDegreeRaise_product_le_comp
