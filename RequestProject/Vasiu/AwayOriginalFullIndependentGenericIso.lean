import RequestProject.Vasiu.AwayOriginalFullArithmeticGenericIso
import RequestProject.Vasiu.AwayIndependentRationalLimitReindexIso

/-! The genuine full arithmetic generic fibre identified with the independently
NUMERICALLY indexed prime-to-p rational moduli limit. All original/numerical
stage and coefficient projections are retained. No action equivariance or
separate Shimura-variety identification is asserted. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree StandardModularLevelThreeGenericScheme
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
attribute [local instance] originalLocalRatAlgebra

def awayIndependentRationalArithmeticGenericMap :
    awayIndependentRationalLimitScheme p ⟶ ICMGeometry.genericBase (basePrime p hp).localRing :=
  awayIndependentRationalLimitBase p hp hp5 ≫ fixedGenericStructureMorphism p hp

def awayOriginalFullIndependentGenericIso :
    ICMGeometry.genericFibre (awayOriginalLimitArithmeticMap p hp) ≅
      awayIndependentRationalLimitScheme p :=
  awayOriginalFullArithmeticGenericIso p hp ≪≫
    awayIndependentRationalLimitReindexIso p hp hp5

@[reassoc] theorem awayOriginalFullIndependentGenericIso_coefficient :
    (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
      awayIndependentRationalLimitBase p hp hp5 =
    (awayOriginalFullArithmeticGenericIso p hp).hom ≫
      awayRationalPrescribedLimitBase p hp := by
  rw [awayOriginalFullIndependentGenericIso,Iso.trans_hom,Category.assoc,
    awayIndependentRationalLimitReindexIso_over]

@[reassoc] theorem awayOriginalFullIndependentGenericIso_over :
    (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
      awayIndependentRationalArithmeticGenericMap p hp hp5 =
    ICMGeometry.genericFibreStruct (awayOriginalLimitArithmeticMap p hp) := by
  rw [awayIndependentRationalArithmeticGenericMap,← Category.assoc,
    awayOriginalFullIndependentGenericIso_coefficient,Category.assoc]
  exact awayOriginalFullArithmeticGenericIso_over p hp

/-- Literal coefficient-base-change square of the actual original apex. -/
@[reassoc] theorem awayOriginalFullIndependentGenericIso_originalCoefficient :
    (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
      awayIndependentRationalLimitBase p hp hp5 ≫
        Spec.map (CommRingCat.ofHom (coordMap (basePrime p hp).localRing ℚ)) =
    ICMGeometry.genericFibreProj (awayOriginalLimitArithmeticMap p hp) ≫
      originalPrescribedDrinfeldLimitBase (basePrime p hp).localRing := by
  rw [← Category.assoc,awayOriginalFullIndependentGenericIso_coefficient,
    Category.assoc,← awayOriginalRationalLimitMap_over,← Category.assoc,
    awayOriginalFullArithmeticGenericIso_projection]

@[reassoc] theorem awayOriginalFullIndependentGenericIso_numericalProjection
    (i : AwayRationalDrinfeldIndex p) :
    (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
      awayIndependentRationalLimitProjection p i =
    (awayOriginalFullArithmeticGenericIso p hp).hom ≫
      awayRationalPrescribedLimitProjection p hp (i.toOriginal hp) := by
  rw [awayOriginalFullIndependentGenericIso,Iso.trans_hom,Category.assoc,
    awayIndependentRationalLimitReindexIso_projection]

@[reassoc] theorem awayOriginalFullIndependentGenericIso_originalProjection
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing) :
    (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
      awayIndependentRationalLimitProjection p (originalIndexToAwayNumerical p hp hp5 i) =
    (awayOriginalFullArithmeticGenericIso p hp).hom ≫
      awayRationalPrescribedLimitProjection p hp i := by
  rw [awayOriginalFullIndependentGenericIso,Iso.trans_hom,Category.assoc,
    awayIndependentRationalLimitReindexIso_projection_original]

/-- Every independent numerical rational stage maps to its genuine original
integral stage, commuting with the original full generic-fibre projection. -/
@[reassoc] theorem awayOriginalFullIndependentGenericIso_numericalStage_square
    (i : AwayRationalDrinfeldIndex p) :
    (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
      awayIndependentRationalLimitProjection p i ≫
        awayOriginalRationalPrescribedStageMap p hp (i.toOriginal hp) =
    ICMGeometry.genericFibreProj (awayOriginalLimitArithmeticMap p hp) ≫
      originalPrescribedDrinfeldLimitProjection (basePrime p hp).localRing (i.toOriginal hp) := by
  rw [← Category.assoc,awayOriginalFullIndependentGenericIso_numericalProjection,
    Category.assoc]
  exact awayOriginalFullArithmeticGenericIso_stage_projection p hp (i.toOriginal hp)

@[reassoc] theorem awayOriginalFullIndependentGenericIso_originalStage_square
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing) :
    (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
      awayIndependentRationalLimitProjection p (originalIndexToAwayNumerical p hp hp5 i) ≫
        awayOriginalRationalPrescribedStageMap p hp i =
    ICMGeometry.genericFibreProj (awayOriginalLimitArithmeticMap p hp) ≫
      originalPrescribedDrinfeldLimitProjection (basePrime p hp).localRing i := by
  rw [← Category.assoc,awayOriginalFullIndependentGenericIso_originalProjection,
    Category.assoc]
  exact awayOriginalFullArithmeticGenericIso_stage_projection p hp i
end VasiuICM
#print axioms VasiuICM.awayOriginalFullIndependentGenericIso
#print axioms VasiuICM.awayOriginalFullIndependentGenericIso_over
#print axioms VasiuICM.awayOriginalFullIndependentGenericIso_originalCoefficient
#print axioms VasiuICM.awayOriginalFullIndependentGenericIso_numericalStage_square
#print axioms VasiuICM.awayOriginalFullIndependentGenericIso_originalStage_square
