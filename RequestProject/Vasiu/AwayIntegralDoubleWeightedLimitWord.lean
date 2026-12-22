import RequestProject.Vasiu.AwayIntegralDoubleWeightedFiniteTransition
import RequestProject.Vasiu.AwayIntegralDoubleWeightedLimitProjection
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
variable (g g' : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
variable (hW : weightedDiagonalTwo e * (awayIntegralLevelMatrixHom p hp g⁻¹).val.val * weightedDiagonalTwo d =
  weightedDiagonalTwo e' * (awayIntegralLevelMatrixHom p hp g'⁻¹).val.val * weightedDiagonalTwo d')
local notation "hs2" => Eq.trans hj (WeierstrassCubic.cyclicMiddleMatrix_level_eq («N» := N) h)

local notation "Dj2" => originalPrescribedDrinfeldAlgebra R (Subtype.val j2) (Subtype.property j2)
local notation "hl" => originalThreeDoubleDegreeRaise_level_eq p hp e d e' d' he hd he' hd' hue hud hue' hud' i h
local notation "hle" => dvd_of_eq (Eq.symm hl)

include hW h in
theorem awayIntegralDoubleRaised_weighted_stageWord_transition :
    (originalCyclicRaisedStageMap R e he hue k ≫ awayIntegralLevelOriginalStageMap p hp hp5 g k) ≫
      originalCyclicRaisedStageMap R d hd hud i =
    originalPrescribedDrinfeldTransitionMap R hle (Subtype.property j2) Dj2 Dj ≫
      ((originalCyclicRaisedStageMap R e' he' hue' k2 ≫ awayIntegralLevelOriginalStageMap p hp hp5 g' k2) ≫
        originalCyclicRaisedStageMap R d' hd' hud' i) := by
  letI : NeZero e := ⟨by omega⟩
  letI : NeZero d := ⟨by omega⟩
  letI : NeZero e' := ⟨by omega⟩
  letI : NeZero d' := ⟨by omega⟩
  letI := originalThreeLevel_div_three_neZero R i
  have hf := awayIntegralDoubleRaised_weighted_finiteWord_transition p hp hp5 e d e' d'
    he hd he' hd' hue hud hue' hud' i h g g' hW
  simpa only [originalCyclicRaisedStageMap, originalThreeLevelDegreeRaise_div_three] using! hf

include hW h in
theorem awayIntegralDoubleWeighted_limitWord_eq :
    (originalCyclicOutgoingLimitMap R e he hue ≫ awayIntegralLevelOriginalLimitMap p hp hp5 g) ≫
      originalCyclicOutgoingLimitMap R d hd hud =
    (originalCyclicOutgoingLimitMap R e' he' hue' ≫ awayIntegralLevelOriginalLimitMap p hp hp5 g') ≫
      originalCyclicOutgoingLimitMap R d' hd' hud' := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit R).hom_ext
  intro idx
  change _ ≫ originalPrescribedDrinfeldLimitProjection R idx.unop =
    _ ≫ originalPrescribedDrinfeldLimitProjection R idx.unop
  rw [awayIntegralDoubleWeightedWord_projection, awayIntegralDoubleWeightedWord_projection]
  have hf := awayIntegralDoubleRaised_weighted_stageWord_transition p hp hp5 e d e' d'
    he hd he' hd' hue hud hue' hud' idx.unop h g g' hW
  simp only [Category.assoc] at hf ⊢
  rw [hf]
  rw [← Category.assoc, originalPrescribedDrinfeldLimitProjection_compat]
  exact dvd_of_eq (originalThreeDoubleDegreeRaise_level_eq p hp e d e' d' he hd he' hd'
    hue hud hue' hud' idx.unop h).symm

end VasiuICM
#print axioms VasiuICM.awayIntegralDoubleRaised_weighted_stageWord_transition
#print axioms VasiuICM.awayIntegralDoubleWeighted_limitWord_eq
