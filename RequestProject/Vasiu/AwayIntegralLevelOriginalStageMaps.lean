import RequestProject.Vasiu.AwayIntegralLevelOriginalResidues
import RequestProject.Vasiu.OriginalPrescribedStageMatrixCompatibility
import RequestProject.Vasiu.OriginalPrescribedDrinfeldAffineLimit

/-! Every ORIGINAL represented integral element supplies actual compatible
stage maps, via its inverse matrix residues and the new marked classifier. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))

def awayIntegralLevelOriginalStageMap
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    Spec (.of (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) ⟶
      Spec (.of (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) :=
  originalStageMatrixMap ((basePrime p hp).localRing)
    (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property)
    i.property (awayIntegralLevelOriginalIndexResidue p hp hp5 i g⁻¹)

theorem awayIntegralLevelOriginalStageMap_compat
    {i j : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)} (h : i ≤ j) :
    awayIntegralLevelOriginalStageMap p hp hp5 g j ≫
      originalPrescribedDrinfeldTransitionMap ((basePrime p hp).localRing)
        (show i.val ≤ j.val from h) i.property
        (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property)
        (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) j.val j.property) =
    originalPrescribedDrinfeldTransitionMap ((basePrime p hp).localRing)
        (show i.val ≤ j.val from h) i.property
        (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property)
        (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) j.val j.property) ≫
      awayIntegralLevelOriginalStageMap p hp hp5 g i :=
  originalStageMatrixMap_transition ((basePrime p hp).localRing)
    (i := i.val) (j := j.val) h i.property
    (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property)
    (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) j.val j.property)
    (awayIntegralLevelOriginalIndexResidue p hp hp5 i g⁻¹)
    (awayIntegralLevelOriginalIndexResidue p hp hp5 j g⁻¹)
    (awayIntegralLevelOriginalIndexResidue_compatible p hp hp5 g⁻¹ h)

theorem awayIntegralLevelOriginalStageMap_ground
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    awayIntegralLevelOriginalStageMap p hp hp5 g i ≫
      (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).baseMap ≫
      Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing)
        (CoordinateRing ((basePrime p hp).localRing)))) =
    (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).baseMap ≫
      Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing)
        (CoordinateRing ((basePrime p hp).localRing)))) :=
  originalStageMatrixMap_ground ((basePrime p hp).localRing)
    (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property)
    i.property (awayIntegralLevelOriginalIndexResidue p hp hp5 i g⁻¹)

end VasiuICM
#print axioms VasiuICM.awayIntegralLevelOriginalStageMap_compat
#print axioms VasiuICM.awayIntegralLevelOriginalStageMap_ground
