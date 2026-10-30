import RequestProject.Vasiu.AwayIntegralDoubleWeightedNormalized
import RequestProject.Vasiu.OriginalCyclicMiddleWeightedFiniteWord
import RequestProject.Vasiu.AwayIntegralLevelOriginalStageMaps
import RequestProject.Vasiu.DoubleWeightedEqualModulusTransport
import RequestProject.Vasiu.OriginalDegreeRaisedCyclicDoubleIndex
import RequestProject.Vasiu.NativeCyclicMiddleMatrixWeightedComparison

/-! Two equal-product degree factorizations retain their actual nested
original indices. The produced residue comparison uses literal divisibility
transport, not a replacement cofinal sequence or index. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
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

local notation "hj" => originalThreeDoubleDegreeRaise_normalized p hp e d he hd hue hud i
local notation "hj2" => originalThreeDoubleDegreeRaise_normalized p hp e' d' he' hd' hue' hud' i
local notation "hk" => originalThreeLevelDegreeRaise_middleIndex R d hd hud i
local notation "hk2" => originalThreeLevelDegreeRaise_middleIndex R d' hd' hud' i
local notation "hi" => originalThreeLevel_eq_three_mul_div R i
local notation "Dj" => originalPrescribedDrinfeldAlgebra R (Subtype.val j) (Subtype.property j)
local notation "Ek" => originalPrescribedDrinfeldAlgebra R (Subtype.val k) (Subtype.property k)
local notation "Ek2" => originalPrescribedDrinfeldAlgebra R (Subtype.val k2) (Subtype.property k2)
local notation "Ti" => originalPrescribedDrinfeldAlgebra R i.val i.property
variable [NeZero e] [NeZero d] [NeZero e'] [NeZero d']
local instance raisedWordNeZeroN : NeZero N := originalThreeLevel_div_three_neZero R i
variable (g g' : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
variable (hW : weightedDiagonalTwo e * (awayIntegralLevelMatrixHom p hp g⁻¹).val.val * weightedDiagonalTwo d =
  weightedDiagonalTwo e' * (awayIntegralLevelMatrixHom p hp g'⁻¹).val.val * weightedDiagonalTwo d')
local notation "hs2" => Eq.trans hj (WeierstrassCubic.cyclicMiddleMatrix_level_eq («N» := N) h)

include hW h he' hue' in
theorem awayIntegralDoubleRaised_weighted_finiteWord_commonSource :
    (originalCyclicOutgoingMap R Dj e (d*N) he hj Ek hk ≫
      awayIntegralLevelOriginalStageMap p hp hp5 g k) ≫
      originalCyclicOutgoingMap R Ek d N hd (Eq.trans hk (Nat.mul_left_comm 3 d N)) Ti hi =
    (originalCyclicOutgoingMap R Dj e' (d'*N) he' hs2 Ek2 hk2 ≫
      awayIntegralLevelOriginalStageMap p hp hp5 g' k2) ≫
      originalCyclicOutgoingMap R Ek2 d' N hd' (Eq.trans hk2 (Nat.mul_left_comm 3 d' N)) Ti hi := by
  exact originalCyclicMiddle_weighted_finiteWord_eq R Dj e d e' d' N he hd he' hd' hj h
    Ek Ek2 hk hk2 (Subtype.property k) (Subtype.property k2)
    (awayIntegralLevelOriginalIndexResidue p hp hp5 k g⁻¹)
    (awayIntegralLevelOriginalIndexResidue p hp hp5 k2 g'⁻¹)
    _ _
    (awayIntegralDoubleRaisedResidue_normalized_reduction p hp hp5 e d he hd hue hud i g)
    (awayIntegralDoubleRaisedResidue_normalized_reduction p hp hp5 e' d' he' hd' hue' hud' i g')
    (awayIntegralDoubleRaisedResidue_normalized_weighted p hp hp5 e d e' d' he hd he' hd'
      hue hud hue' hud' i h g g' hW) hi Ti

end VasiuICM
#print axioms VasiuICM.awayIntegralDoubleRaised_weighted_finiteWord_commonSource
