import RequestProject.Vasiu.AwayIntegralDoubleWeightedOriginalIndices
import RequestProject.Vasiu.DoubleWeightedEqualModulusTransport
import RequestProject.Vasiu.OriginalDegreeRaisedCyclicDoubleIndex
import RequestProject.Vasiu.NativeCyclicMiddleMatrixWeightedComparison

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

local notation "R" => ReflexPrimeDatum.localRing (basePrime p hp)
local notation "N" => i.val.val/3
local notation "k" => originalThreeLevelDegreeRaise (ReflexPrimeDatum.localRing (basePrime p hp)) d hd hud i
local notation "k2" => originalThreeLevelDegreeRaise (ReflexPrimeDatum.localRing (basePrime p hp)) d' hd' hud' i

theorem originalThreeDoubleDegreeRaise_normalized : (j).val.val=e*(3*(d*N)) := by
  rw [originalThreeLevelDegreeRaise_cyclicIndex, originalThreeLevelDegreeRaise_div_three]

local notation "hj" => originalThreeDoubleDegreeRaise_normalized p hp e d he hd hue hud i
local notation "hj2" => originalThreeDoubleDegreeRaise_normalized p hp e' d' he' hd' hue' hud' i
local notation "hl" => originalThreeDoubleDegreeRaise_level_eq p hp e d e' d' he hd he' hd' hue hud hue' hud' i h
variable (g g' : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
variable (hW : weightedDiagonalTwo e * (awayIntegralLevelMatrixHom p hp g⁻¹).val.val * weightedDiagonalTwo d =
  weightedDiagonalTwo e' * (awayIntegralLevelMatrixHom p hp g'⁻¹).val.val * weightedDiagonalTwo d')
local notation "F" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq (Eq.symm hj)) (ZMod (e*(3*(d*N)))))
  (awayIntegralLevelOriginalIndexResidue p hp hp5 j g⁻¹)
local notation "F2" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq (Eq.symm hj2)) (ZMod (e'*(3*(d'*N)))))
  (awayIntegralLevelOriginalIndexResidue p hp hp5 j2 g'⁻¹)

include hW in
theorem awayIntegralDoubleRaisedResidue_normalized_weighted :
    (weightedDiagonalTwo e*(F).val*weightedDiagonalTwo d).map
      (ZMod.castHom (dvd_of_eq (WeierstrassCubic.cyclicMiddleMatrix_level_eq («N» := N) h).symm)
        (ZMod (e'*(3*(d'*N))))) = weightedDiagonalTwo e'*(F2).val*weightedDiagonalTwo d' := by
  exact doubleWeighted_relation_equalModulus hj hj2 hl
    (WeierstrassCubic.cyclicMiddleMatrix_level_eq h) e d e' d' _ _
    (awayIntegralDoubleRaisedResidue_inverse_weighted p hp hp5 e d e' d' he hd he' hd'
      hue hud hue' hud' i h g g' hW)

local notation "hk" => originalThreeLevelDegreeRaise_middleIndex R d hd hud i
local notation "CN" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq (Eq.symm hk)) (ZMod (3*(d*N))))
  (awayIntegralLevelOriginalIndexResidue p hp hp5 k g⁻¹)

theorem awayIntegralDoubleRaisedResidue_normalized_reduction :
    (F).val.map (ZMod.castHom (dvd_mul_left (3*(d*N)) e) (ZMod (3*(d*N)))) = (CN).val := by
  have hkj : k ≤ j := originalThreeLevel_le_degreeRaise R e he hue k
  have hmj : 3*(d*N) ∣ (j).val.val :=
    (dvd_mul_left (3*(d*N)) e).trans (dvd_of_eq (Eq.symm hj))
  have hcompat := awayIntegralLevelOriginalIndexResidue_compatible p hp hp5 g⁻¹ hkj
  have hGL : Matrix.GeneralLinearGroup.map
      (ZMod.castHom (dvd_mul_left (3*(d*N)) e) (ZMod (3*(d*N)))) F = CN := by
    calc
      _ = Matrix.GeneralLinearGroup.map (ZMod.castHom hmj (ZMod (3*(d*N))))
          (awayIntegralLevelOriginalIndexResidue p hp hp5 j g⁻¹) :=
        generalLinearResidueMap_comp (dvd_mul_left (3*(d*N)) e) (dvd_of_eq (Eq.symm hj)) hmj _
      _ = Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq (Eq.symm hk)) (ZMod (3*(d*N))))
          (Matrix.GeneralLinearGroup.map (ZMod.castHom hkj (ZMod (k).val.val))
            (awayIntegralLevelOriginalIndexResidue p hp hp5 j g⁻¹)) :=
        (generalLinearResidueMap_comp (dvd_of_eq (Eq.symm hk)) hkj hmj _).symm
      _ = CN := congrArg (Matrix.GeneralLinearGroup.map
        (ZMod.castHom (dvd_of_eq (Eq.symm hk)) (ZMod (3*(d*N))))) hcompat
  exact congrArg Units.val hGL

end VasiuICM
#print axioms VasiuICM.originalThreeDoubleDegreeRaise_normalized
#print axioms VasiuICM.awayIntegralDoubleRaisedResidue_normalized_weighted

#print axioms VasiuICM.awayIntegralDoubleRaisedResidue_normalized_reduction
