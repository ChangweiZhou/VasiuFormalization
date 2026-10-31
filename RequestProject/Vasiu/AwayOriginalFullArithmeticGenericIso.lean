import RequestProject.Vasiu.OriginalGenericInclusionAgreement
import RequestProject.Vasiu.AwayOriginalRationalLimitCartesianIso
import RequestProject.Vasiu.OriginalCoefficientGenericFiberProjection

/-! Arithmetic generic fibre of the SAME original full object versus the
independently constructed rational prime-to-p prescribed moduli limit. This
is an actual cartesian square, not an assumed generic comparison. Neither
Shimura identification nor action equivariance is asserted here. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree StandardModularLevelThreeGenericScheme
variable (p : ℕ) (hp : p.Prime)
attribute [local instance] originalLocalRatAlgebra

/-- Literal structure defining the original full ground automorphism action. -/
def awayOriginalLimitArithmeticMap :
    originalPrescribedDrinfeldLimitScheme (basePrime p hp).localRing ⟶
      Spec (.of (basePrime p hp).localRing) :=
  originalPrescribedDrinfeldLimitBase (basePrime p hp).localRing ≫
    Spec.map (CommRingCat.ofHom (algebraMap (basePrime p hp).localRing
      (CoordinateRing (basePrime p hp).localRing)))

def awayRationalLimitArithmeticGenericMap :
    awayRationalPrescribedLimitScheme p hp ⟶ ICMGeometry.genericBase (basePrime p hp).localRing :=
  awayRationalPrescribedLimitBase p hp ≫ fixedGenericStructureMorphism p hp

theorem awayOriginalFullArithmeticGeneric_isPullback :
    IsPullback (awayOriginalRationalLimitMap p hp)
      (awayRationalLimitArithmeticGenericMap p hp)
      (awayOriginalLimitArithmeticMap p hp)
      (Spec.map (CommRingCat.ofHom (algebraMap (basePrime p hp).localRing
        (FractionRing (basePrime p hp).localRing)))) :=
  (awayOriginalRationalLimit_isPullback p hp).paste_vert
    (originalCoefficientGeneric_isPullback p hp)

theorem awayOriginalFullArithmeticGeneric_isPullback_icm :
    IsPullback (awayOriginalRationalLimitMap p hp)
      (awayRationalLimitArithmeticGenericMap p hp)
      (awayOriginalLimitArithmeticMap p hp)
      (ICMGeometry.genericInclusion (basePrime p hp).localRing) := by
  rw [← originalGenericInclusion_eq p hp]
  exact awayOriginalFullArithmeticGeneric_isPullback p hp

/-- The target was constructed independently as a Spec-colimit of rational
moduli rings, not defined by this generic fibre. -/
def awayOriginalFullArithmeticGenericIso :
    ICMGeometry.genericFibre (awayOriginalLimitArithmeticMap p hp) ≅
      awayRationalPrescribedLimitScheme p hp :=
  (awayOriginalFullArithmeticGeneric_isPullback_icm p hp).isoPullback.symm

@[reassoc] theorem awayOriginalFullArithmeticGenericIso_projection :
    (awayOriginalFullArithmeticGenericIso p hp).hom ≫ awayOriginalRationalLimitMap p hp =
      ICMGeometry.genericFibreProj (awayOriginalLimitArithmeticMap p hp) :=
  (awayOriginalFullArithmeticGeneric_isPullback_icm p hp).isoPullback_inv_fst

@[reassoc] theorem awayOriginalFullArithmeticGenericIso_over :
    (awayOriginalFullArithmeticGenericIso p hp).hom ≫
      awayRationalLimitArithmeticGenericMap p hp =
      ICMGeometry.genericFibreStruct (awayOriginalLimitArithmeticMap p hp) :=
  (awayOriginalFullArithmeticGeneric_isPullback_icm p hp).isoPullback_inv_snd

/-- Every ORIGINAL integral stage projection commutes with the genuine
rational-stage comparison. This is stronger than a bare carrier iso. -/
@[reassoc] theorem awayOriginalFullArithmeticGenericIso_stage_projection
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing) :
    (awayOriginalFullArithmeticGenericIso p hp).hom ≫
      awayRationalPrescribedLimitProjection p hp i ≫
        awayOriginalRationalPrescribedStageMap p hp i =
      ICMGeometry.genericFibreProj (awayOriginalLimitArithmeticMap p hp) ≫
        originalPrescribedDrinfeldLimitProjection (basePrime p hp).localRing i := by
  rw [← awayOriginalRationalLimitMap_projection,← Category.assoc,
    awayOriginalFullArithmeticGenericIso_projection]
end VasiuICM
#print axioms VasiuICM.awayOriginalFullArithmeticGeneric_isPullback
#print axioms VasiuICM.awayOriginalFullArithmeticGenericIso
#print axioms VasiuICM.awayOriginalFullArithmeticGenericIso_over
#print axioms VasiuICM.awayOriginalFullArithmeticGenericIso_stage_projection
