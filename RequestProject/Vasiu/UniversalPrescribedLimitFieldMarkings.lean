import RequestProject.Vasiu.UniversalPrescribedLimitCoefficientComparison

/-! The original ordered level-three marking on the actual field family,
with its genuine full-basis law and its literal universal coefficient readback. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable {K : Type} [Field K] [Algebra R K]
variable (h : Spec (CommRingCat.of K) ⟶ prescribedThreePowerLimitScheme R)
variable (hground : (h ≫ prescribedThreePowerLimitBase R) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R K)))

def prescribedLimitFieldFirst : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
    (prescribedLimitFieldFamily R h).hom :=
  (prescribedLimitAbelianScheme R).localMarkedLiftSection h (prescribedLimitFamilyFirst R 0)

def prescribedLimitFieldSecond : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
    (prescribedLimitFieldFamily R h).hom :=
  (prescribedLimitAbelianScheme R).localMarkedLiftSection h (prescribedLimitFamilySecond R 0)

theorem prescribedLimitField_isDrinfeldBasis :
    (prescribedLimitFieldFamily R h).toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _)
      (prescribedLimitFieldFirst R h) (prescribedLimitFieldSecond R h) := by
  let G := (prescribedLimitAbelianScheme R).toCommGroupSchemeOver
  let P := schemeHomOverComp h (Category.comp_id h) (prescribedLimitFamilyFirst R 0)
  let Q := schemeHomOverComp h (Category.comp_id h) (prescribedLimitFamilySecond R 0)
  have hb₀ : G.IsDrinfeldBasisOver 3 (𝟙 _) (prescribedLimitFamilyFirst R 0)
      (prescribedLimitFamilySecond R 0) := prescribedLimitFamily_isDrinfeldBasis R 0
  have hb : G.IsDrinfeldBasisOver 3 h P Q :=
    hb₀.test_natural G (𝟙 _) h h (Category.comp_id h) 3 _ _
  exact hb.actualBaseChange G h 3 P Q

theorem prescribedLimitFieldCoefficientIso_section
    (P : SchemeHomOver (𝟙 (prescribedThreePowerLimitScheme R)) (prescribedLimitAbelianScheme R).hom)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of (CoordinateRing R)))) (universalAbelianScheme R).hom)
    (hP : P.val ≫ pullback.fst (universalAbelianScheme R).hom (prescribedThreePowerLimitBase R) =
      prescribedThreePowerLimitBase R ≫ P₀.val) :
    ((prescribedLimitAbelianScheme R).localMarkedLiftSection h P).val ≫
      (prescribedLimitFieldCoefficientIso R h hground).hom =
        ((universalAbelianScheme R).localMarkedLiftSection
          (Spec.map (CommRingCat.ofHom (prescribedLimitPointCoefficient R h hground).toRingHom)) P₀).val := by
  let A := universalAbelianScheme R
  let t := prescribedThreePowerLimitBase R
  let k := Spec.map (CommRingCat.ofHom (prescribedLimitPointCoefficient R h hground).toRingHom)
  rw [AbelianSchemeCore.localMarkedLiftSection_eq_sectionBaseChangeLift,
    AbelianSchemeCore.localMarkedLiftSection_eq_sectionBaseChangeLift]
  apply pullback.hom_ext
  · rw [Category.assoc]
    change sectionBaseChangeLift (pullback.snd A.hom t) P.val P.property h ≫
      (iteratedPullbackComparison A.hom t h k (prescribedLimitPointCoefficient_spec R h hground).symm).hom ≫
        pullback.fst A.hom k = sectionBaseChangeLift A.hom P₀.val P₀.property k ≫ pullback.fst A.hom k
    rw [iteratedPullbackComparison_hom_fst,← Category.assoc,sectionBaseChangeLift_fst,
      Category.assoc,hP,sectionBaseChangeLift_fst,← Category.assoc]
    exact congrArg (fun f => f ≫ P₀.val) (prescribedLimitPointCoefficient_spec R h hground).symm
  · rw [Category.assoc]
    change sectionBaseChangeLift (pullback.snd A.hom t) P.val P.property h ≫
      (iteratedPullbackComparison A.hom t h k (prescribedLimitPointCoefficient_spec R h hground).symm).hom ≫
        pullback.snd A.hom k = sectionBaseChangeLift A.hom P₀.val P₀.property k ≫ pullback.snd A.hom k
    rw [iteratedPullbackComparison_hom_snd,sectionBaseChangeLift_snd,sectionBaseChangeLift_snd]

theorem prescribedLimitFieldCoefficientIso_first :
    (prescribedLimitFieldFirst R h).val ≫ (prescribedLimitFieldCoefficientIso R h hground).hom =
      (universalMarkedPullbackFirst R (prescribedLimitPointCoefficient R h hground)).val := by
  apply prescribedLimitFieldCoefficientIso_section R h hground
    (prescribedLimitFamilyFirst R 0) (universalIntrinsicFirst R)
  rw [prescribedLimitFamilyFirst_project]
  simpa only [pow_zero,RelativeGroupLaw.nsmul_one_apply] using! prescribedLimitFirst_lower R 0

theorem prescribedLimitFieldCoefficientIso_second :
    (prescribedLimitFieldSecond R h).val ≫ (prescribedLimitFieldCoefficientIso R h hground).hom =
      (universalMarkedPullbackSecond R (prescribedLimitPointCoefficient R h hground)).val := by
  apply prescribedLimitFieldCoefficientIso_section R h hground
    (prescribedLimitFamilySecond R 0) (universalIntrinsicSecond R)
  rw [prescribedLimitFamilySecond_project]
  simpa only [pow_zero,RelativeGroupLaw.nsmul_one_apply] using! prescribedLimitSecond_lower R 0

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitField_isDrinfeldBasis
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitFieldCoefficientIso_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitFieldCoefficientIso_second
