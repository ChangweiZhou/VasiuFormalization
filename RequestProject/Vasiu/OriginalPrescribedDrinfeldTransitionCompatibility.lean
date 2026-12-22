import RequestProject.Vasiu.OriginalPrescribedDrinfeldAlgebraChoice
import RequestProject.Vasiu.ThreePowerSectionTransitionArithmetic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The ORIGINAL represented forgetting map preserves the prescribed lower-three cut.
All readbacks concern the same universal family and its original chosen packages. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable {i j : UnitDrinfeldLevel R} (hij : i ≤ j)

theorem originalDrinfeldTransition_markings :
    (universalDrinfeldTower R).transition hij ≫ (universalDrinfeldPackage R i).univ.1.1.val =
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (j.val/i.val) (universalDrinfeldPackage R j).univ.1.1).val ∧
    (universalDrinfeldTower R).transition hij ≫ (universalDrinfeldPackage R i).univ.1.2.val =
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (j.val/i.val) (universalDrinfeldPackage R j).univ.1.2).val := by
  have h := LevelModuli.map_levelHom (universalDrinfeldPackage R i)
    (universalDrinfeldPackage R j) (universalDrinfeldForget R hij)
  exact ⟨congrArg (fun x : (universalDrinfeldLevelModuliDatum R i.val).Pt
    (universalDrinfeldPackage R j).B₀ => x.1.1.val) h,
    congrArg (fun x : (universalDrinfeldLevelModuliDatum R i.val).Pt
    (universalDrinfeldPackage R j).B₀ => x.1.2.val) h⟩

variable (D : OriginalPrescribedDrinfeldAlgebra R j)

def originalPrescribedParameterMap : Spec (CommRingCat.of D.carrier) ⟶
    Spec (CommRingCat.of (universalDrinfeldPackage R i).B₀) :=
  D.cutMap ≫ (universalDrinfeldTower R).transition hij

theorem originalPrescribedParameterMap_over :
    originalPrescribedParameterMap R hij D ≫
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R)
        (universalDrinfeldPackage R i).B₀)) = D.baseMap := by
  change (D.cutMap ≫ (universalDrinfeldTower R).transition hij) ≫
    (universalDrinfeldTower R).structMor i = _
  rw [Category.assoc,LevelModuli.PrincipalLevelTower.transition_structMor]
  rfl

theorem originalPrescribedParameterMap_first :
    originalPrescribedParameterMap R hij D ≫ (universalDrinfeldPackage R i).univ.1.1.val =
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        D.baseMap (j.val/i.val) D.first).val := by
  rw [originalPrescribedParameterMap,Category.assoc,(originalDrinfeldTransition_markings R hij).1]
  rw [CommGroupSchemeOver.native_nsmul_val,CommGroupSchemeOver.native_nsmul_val]
  exact (Category.assoc _ _ _).symm

theorem originalPrescribedParameterMap_second :
    originalPrescribedParameterMap R hij D ≫ (universalDrinfeldPackage R i).univ.1.2.val =
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        D.baseMap (j.val/i.val) D.second).val := by
  rw [originalPrescribedParameterMap,Category.assoc,(originalDrinfeldTransition_markings R hij).2]
  rw [CommGroupSchemeOver.native_nsmul_val,CommGroupSchemeOver.native_nsmul_val]
  exact (Category.assoc _ _ _).symm

theorem originalPrescribedParameterMap_lower (hthree : 3 ∣ i.val) :
    (originalPrescribedParameterMap R hij D ≫
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (i.val/3) (universalDrinfeldPackage R i).univ.1.1).val =
      (originalPrescribedParameterMap R hij D ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (CoordinateRing R) (universalDrinfeldPackage R i).B₀))) ≫
        (universalIntrinsicFirst R).val) ∧
    (originalPrescribedParameterMap R hij D ≫
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (i.val/3) (universalDrinfeldPackage R i).univ.1.2).val =
      (originalPrescribedParameterMap R hij D ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (CoordinateRing R) (universalDrinfeldPackage R i).B₀))) ≫
        (universalIntrinsicSecond R).val) := by
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  letI : SmoothOfRelativeDimension 1 G.hom :=
    projectiveCurveToBase_smoothOfRelativeDimension R
  have hdiv : j.val/3 = (j.val/i.val)*(i.val/3) :=
    CommGroupSchemeOver.drinfeld_quotient_comp (by decide) hthree hij
  constructor
  · rw [G.native_nsmul_val,← Category.assoc,originalPrescribedParameterMap_first,
      ← G.native_nsmul_val D.baseMap (i.val/3)
        (G.toAnthropicRelativeGroupLaw.nsmul D.baseMap (j.val/i.val) D.first),
      G.drinfeld_nsmul_nsmul,← hdiv,D.first_lower,originalPrescribedParameterMap_over]
  · rw [G.native_nsmul_val,← Category.assoc,originalPrescribedParameterMap_second,
      ← G.native_nsmul_val D.baseMap (i.val/3)
        (G.toAnthropicRelativeGroupLaw.nsmul D.baseMap (j.val/i.val) D.second),
      G.drinfeld_nsmul_nsmul,← hdiv,D.second_lower,originalPrescribedParameterMap_over]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalDrinfeldTransition_markings
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedParameterMap_lower
