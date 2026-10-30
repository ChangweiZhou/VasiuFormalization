import RequestProject.Vasiu.MiddleCyclicCoefficientFullLiftImage
import RequestProject.Vasiu.AwayIntegralLevelOriginalResidues
import RequestProject.Vasiu.OriginalThreeDivisibleDegreeRaise

/-! The genuine full original-index GL residue supplies the required lift.
There is no extra full-lift hypothesis and no clearing of an arbitrary
nonintegral ambient matrix. Both residues use the actual inverse convention. -/
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
open DrinfeldMatrixIndex
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (e d : ℕ) (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hue : IsUnit (e : CoordinateRing ((basePrime p hp).localRing)))
variable (hud : IsUnit (d : CoordinateRing ((basePrime p hp).localRing)))

theorem awayIntegralMiddleCoefficientSpan_eq_weightedImage
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    let lower := originalThreeLevelDegreeRaise ((basePrime p hp).localRing) d hd hud i
    let upper := originalThreeLevelDegreeRaise ((basePrime p hp).localRing) e he hue lower
    let A := awayIntegralLevelOriginalIndexResidue p hp hp5 upper g⁻¹
    let C := awayIntegralLevelOriginalIndexResidue p hp hp5 lower g⁻¹
    middleCyclicCoefficientSpan e lower.val.val i.val.val (C.val 0 0).val (C.val 1 0).val =
      (pairAddHom (weightedMatrixTwo e d i.val.val A.val)).range := by
  let lower := originalThreeLevelDegreeRaise ((basePrime p hp).localRing) d hd hud i
  let upper := originalThreeLevelDegreeRaise ((basePrime p hp).localRing) e he hue lower
  let A := awayIntegralLevelOriginalIndexResidue p hp hp5 upper g⁻¹
  let C := awayIntegralLevelOriginalIndexResidue p hp hp5 lower g⁻¹
  letI : NeZero lower.val.val := ⟨by have := lower.val.two_le; omega⟩
  letI : NeZero (e*lower.val.val) := ⟨by
    have he0 : 0 < e := lt_of_lt_of_le (by decide : 0 < 2) he
    have hl : 0 < lower.val.val := lt_of_lt_of_le (by decide : 0 < 2) lower.val.two_le
    exact Nat.ne_of_gt (Nat.mul_pos he0 hl)⟩
  have hlevel : lower.val.val = i.val.val*d := by
    change d*i.val.val=i.val.val*d
    exact Nat.mul_comm _ _
  have hred : A.val.map (ZMod.castHom (dvd_mul_left lower.val.val e) (ZMod lower.val.val)) = C.val := by
    exact congrArg Units.val
      (awayIntegralLevelOriginalIndexResidue_compatible p hp hp5 g⁻¹
        (i := lower) (j := upper)
        (originalThreeLevel_le_degreeRaise ((basePrime p hp).localRing) e he hue lower))
  exact middleCyclicCoefficientSpan_eq_fullLift_range e lower.val.val i.val.val d hlevel A C.val hred

end VasiuICM
#print axioms VasiuICM.awayIntegralMiddleCoefficientSpan_eq_weightedImage
