import RequestProject.Vasiu.OriginalDegreeRaisedCyclicDoubleIndex
import RequestProject.Vasiu.NativeScalarPaddedEqualProductInput

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R]
variable (e d b : ℕ) (he : 2≤e) (hd : 2≤d) (hb : 2≤b)
variable (hue : IsUnit (e:CoordinateRing R)) (hud : IsUnit (d:CoordinateRing R))
variable (hub : IsUnit (b:CoordinateRing R))
variable (i : ThreeDivisibleUnitDrinfeldLevel R)

def originalThreeScalarPaddedIndex : ThreeDivisibleUnitDrinfeldLevel R :=
  originalThreeLevelDegreeRaise R (b*b)
    (by have hh := Nat.mul_le_mul hb hb; omega)
    (by simpa only [Nat.cast_mul] using! hub.mul hub)
    (originalThreeLevelDegreeRaise R e he hue (originalThreeLevelDegreeRaise R d hd hud i))

theorem originalThreeScalarPaddedIndex_level :
    (originalThreeScalarPaddedIndex R e d b he hd hb hue hud hub i).val.val =
    (originalThreeLevelDegreeRaise R e he hue (originalThreeLevelDegreeRaise R d hd hud i)).val.val*(b*b) := by
  change (b*b)*(e*(d*i.val.val))=(e*(d*i.val.val))*(b*b)
  ac_rfl

theorem originalThreeScalarPaddedIndex_normalized :
    (originalThreeScalarPaddedIndex R e d b he hd hb hue hud hub i).val.val =
      e*(3*(d*(i.val.val/3)))*(b*b) := by
  rw [originalThreeScalarPaddedIndex_level]
  change (e*(d*i.val.val))*(b*b)=_
  conv_lhs => rw [originalThreeLevel_eq_three_mul_div R i]
  ac_rfl

theorem originalThreeScalarPaddedIndex_over :
    originalThreeLevelDegreeRaise R e he hue (originalThreeLevelDegreeRaise R d hd hud i) ≤
      originalThreeScalarPaddedIndex R e d b he hd hb hue hud hub i := by
  exact originalThreeLevel_le_degreeRaise R (b*b) _ _ _

variable (e' d' b' : ℕ) (he' : 2≤e') (hd' : 2≤d')
variable (hue' : IsUnit (e':CoordinateRing R)) (hud' : IsUnit (d':CoordinateRing R))
variable (h : b*b*(e*d)=b'*b'*(e'*d'))
include h in
theorem originalThreeScalarPaddedIndex_other_level :
    (originalThreeScalarPaddedIndex R e d b he hd hb hue hud hub i).val.val =
    (originalThreeLevelDegreeRaise R e' he' hue' (originalThreeLevelDegreeRaise R d' hd' hud' i)).val.val*(b'*b') := by
  rw [originalThreeScalarPaddedIndex_level]
  change (e*(d*i.val.val))*(b*b)=(e'*(d'*i.val.val))*(b'*b')
  have hh := congrArg (fun n => n*i.val.val) h
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using! hh

include h in
theorem originalThreeScalarPaddedIndex_over_other :
    originalThreeLevelDegreeRaise R e' he' hue' (originalThreeLevelDegreeRaise R d' hd' hud' i) ≤
      originalThreeScalarPaddedIndex R e d b he hd hb hue hud hub i := by
  change (originalThreeLevelDegreeRaise R e' he' hue' (originalThreeLevelDegreeRaise R d' hd' hud' i)).val.val ∣ _
  rw [originalThreeScalarPaddedIndex_other_level R e d b he hd hb hue hud hub i e' d' b' he' hd' hue' hud' h]
  exact dvd_mul_right _ _

include h in
theorem originalThreeScalarPaddedIndex_other_normalized :
    (originalThreeScalarPaddedIndex R e d b he hd hb hue hud hub i).val.val =
      e'*(3*(d'*(i.val.val/3)))*(b'*b') :=
  (originalThreeScalarPaddedIndex_normalized R e d b he hd hb hue hud hub i).trans
    (scalarPaddedMiddle_level_eq h)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalThreeScalarPaddedIndex_over_other
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalThreeScalarPaddedIndex_other_normalized
