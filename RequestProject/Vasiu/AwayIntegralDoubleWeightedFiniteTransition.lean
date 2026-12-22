import RequestProject.Vasiu.AwayIntegralDoubleWeightedFiniteWord
import RequestProject.Vasiu.OriginalCyclicOutgoingEqualLevelSource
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
local instance raisedTransitionNeZeroN : NeZero N := originalThreeLevel_div_three_neZero R i
variable (g g' : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
variable (hW : weightedDiagonalTwo e * (awayIntegralLevelMatrixHom p hp g⁻¹).val.val * weightedDiagonalTwo d =
  weightedDiagonalTwo e' * (awayIntegralLevelMatrixHom p hp g'⁻¹).val.val * weightedDiagonalTwo d')
local notation "hs2" => Eq.trans hj (WeierstrassCubic.cyclicMiddleMatrix_level_eq («N» := N) h)

local notation "Dj2" => originalPrescribedDrinfeldAlgebra R (Subtype.val j2) (Subtype.property j2)
local notation "hl" => originalThreeDoubleDegreeRaise_level_eq p hp e d e' d' he hd he' hd' hue hud hue' hud' i h
local notation "hle" => dvd_of_eq (Eq.symm hl)

include hW h he' hue' in
theorem awayIntegralDoubleRaised_weighted_finiteWord_transition :
    (originalCyclicOutgoingMap R Dj e (d*N) he hj Ek hk ≫
      awayIntegralLevelOriginalStageMap p hp hp5 g k) ≫
      originalCyclicOutgoingMap R Ek d N hd (Eq.trans hk (Nat.mul_left_comm 3 d N)) Ti hi =
    originalPrescribedDrinfeldTransitionMap R hle (Subtype.property j2) Dj2 Dj ≫
      ((originalCyclicOutgoingMap R Dj2 e' (d'*N) he' hj2 Ek2 hk2 ≫
        awayIntegralLevelOriginalStageMap p hp hp5 g' k2) ≫
        originalCyclicOutgoingMap R Ek2 d' N hd' (Eq.trans hk2 (Nat.mul_left_comm 3 d' N)) Ti hi) := by
  have hcommon := awayIntegralDoubleRaised_weighted_finiteWord_commonSource p hp hp5
    e d e' d' he hd he' hd' hue hud hue' hud' i h g g' hW
  have hsource := originalCyclicOutgoingMap_equalLevelSource R hle (Subtype.property j2)
    Dj2 Dj Ek2 e' (d'*N) he' hj2 hs2 hk2 (Subtype.property k2)
  rw [hsource] at hcommon
  simpa only [Category.assoc] using! hcommon

end VasiuICM
#print axioms VasiuICM.awayIntegralDoubleRaised_weighted_finiteWord_transition
