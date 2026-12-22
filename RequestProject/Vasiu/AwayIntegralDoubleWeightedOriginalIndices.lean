import RequestProject.Vasiu.AwayIntegralDoubleWeightedRelation
import RequestProject.Vasiu.OriginalThreeDivisibleDegreeRaise

/-! Two equal-product degree factorizations retain their actual nested
original indices. The produced residue comparison uses literal divisibility
transport, not a replacement cofinal sequence or index. -/
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (e d e' d' : ℕ) (he : 2 ≤ e) (hd : 2 ≤ d) (he' : 2 ≤ e') (hd' : 2 ≤ d')
variable (hue : IsUnit (e : CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (hud : IsUnit (d : CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (hue' : IsUnit (e' : CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (hud' : IsUnit (d' : CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (i : ThreeDivisibleUnitDrinfeldLevel (ReflexPrimeDatum.localRing (basePrime p hp)))
variable (h : e*d = e'*d')
local notation "j" => originalThreeLevelDegreeRaise (ReflexPrimeDatum.localRing (basePrime p hp)) e he hue
  (originalThreeLevelDegreeRaise (ReflexPrimeDatum.localRing (basePrime p hp)) d hd hud i)
local notation "j2" => originalThreeLevelDegreeRaise (ReflexPrimeDatum.localRing (basePrime p hp)) e' he' hue'
  (originalThreeLevelDegreeRaise (ReflexPrimeDatum.localRing (basePrime p hp)) d' hd' hud' i)

include h in
theorem originalThreeDoubleDegreeRaise_level_eq : (j).val.val = (j2).val.val := by
  change e*(d*i.val.val) = e'*(d'*i.val.val)
  simpa only [← Nat.mul_assoc] using! congrArg (fun k => k*i.val.val) h

local notation "hl" => originalThreeDoubleDegreeRaise_level_eq p hp e d e' d' he hd he' hd' hue hud hue' hud' i h

variable (g g' : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
variable (hW : weightedDiagonalTwo e * (awayIntegralLevelMatrixHom p hp g⁻¹).val.val * weightedDiagonalTwo d =
  weightedDiagonalTwo e' * (awayIntegralLevelMatrixHom p hp g'⁻¹).val.val * weightedDiagonalTwo d')

include hW in
theorem awayIntegralDoubleRaisedResidue_inverse_weighted :
    (weightedDiagonalTwo e * (awayIntegralLevelOriginalIndexResidue p hp hp5 j g⁻¹).val *
      weightedDiagonalTwo d).map (ZMod.castHom (dvd_of_eq (hl).symm) (ZMod (j2).val.val)) =
      weightedDiagonalTwo e' * (awayIntegralLevelOriginalIndexResidue p hp hp5 j2 g'⁻¹).val *
        weightedDiagonalTwo d' :=
  awayIntegralOriginalIndexResidue_inverse_doubleWeighted_reduce p hp e d e' d' hp5 g g'
    j2 j (dvd_of_eq (hl).symm) hW

end VasiuICM
#print axioms VasiuICM.originalThreeDoubleDegreeRaise_level_eq
#print axioms VasiuICM.awayIntegralDoubleRaisedResidue_inverse_weighted
