import RequestProject.Vasiu.UniversalPrescribedLimitFieldMarkings
import RequestProject.Vasiu.OriginalMarkedCarrierComparison
import RequestProject.Vasiu.OriginalPointedGroupObjectIso

/-! Native original marked/group comparison for the actual field family of
an over-ground limit point. Every carrier, origin and ordered marking readback
is already produced; the independent group laws are identified by rigidity. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable {K : Type} [Field K] [Algebra R K]
variable (h : Spec (CommRingCat.of K) ⟶ prescribedThreePowerLimitScheme R)
variable (hground : (h ≫ prescribedThreePowerLimitBase R) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R K)))

theorem prescribedLimitFieldCoefficient_marked :
    AbelianSchemeCore.OriginalMarkedCarrierComparison
      (prescribedLimitFieldFamily R h)
      (universalMarkedPullbackObject R (prescribedLimitPointCoefficient R h hground))
      (prescribedLimitFieldFirst R h) (prescribedLimitFieldSecond R h)
      (universalMarkedPullbackFirst R (prescribedLimitPointCoefficient R h hground))
      (universalMarkedPullbackSecond R (prescribedLimitPointCoefficient R h hground))
      (prescribedLimitFieldCoefficientIso R h hground) :=
  ⟨prescribedLimitFieldCoefficientIso_over R h hground,
   prescribedLimitFieldCoefficientIso_origin R h hground,
   prescribedLimitFieldCoefficientIso_first R h hground,
   prescribedLimitFieldCoefficientIso_second R h hground⟩

def prescribedLimitFieldCoefficientGroupIso :
    Grp.mk (prescribedLimitFieldFamily R h).toCommGroupSchemeOver.overObj ≅
      Grp.mk (universalMarkedPullbackObject R
        (prescribedLimitPointCoefficient R h hground)).toCommGroupSchemeOver.overObj := by
  letI : SmoothOfRelativeDimension 1 (prescribedLimitFieldFamily R h).hom :=
    prescribedLimitFieldFamily_relativeDimension R h
  exact (prescribedLimitFieldFamily R h).pointedGroupObjectIso
    (universalMarkedPullbackObject R (prescribedLimitPointCoefficient R h hground)).toCommGroupSchemeOver
    (prescribedLimitFieldCoefficientIso R h hground)
    (prescribedLimitFieldCoefficientIso_over R h hground)
    (prescribedLimitFieldCoefficientIso_origin R h hground)

theorem prescribedLimitFieldCoefficientGroupIso_hom :
    (prescribedLimitFieldCoefficientGroupIso R h hground).hom.hom.hom.left =
      (prescribedLimitFieldCoefficientIso R h hground).hom := by
  simp only [prescribedLimitFieldCoefficientGroupIso,AbelianSchemeCore.pointedGroupObjectIso_hom_left]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitFieldCoefficient_marked
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitFieldCoefficientGroupIso
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitFieldCoefficientGroupIso_hom
