import RequestProject.Vasiu.AwayOriginalFullPrincipalThreeGenericIso
import RequestProject.Vasiu.AwayOriginalFullIndependentGenericIso
import RequestProject.Vasiu.OriginalGenericInclusionAgreement

/-! Exact principal-three finite projection of the SAME original full model.
The rational projection is its independently specified coefficient map, not a
map defined by conjugating the integral projection. No EP or analytic Hecke
identification is asserted. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree StandardModularLevelThreeGenericScheme
open FiniteLevel
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
attribute [local instance] originalLocalRatAlgebra
local instance originalPrincipalThreeGenericProjectionTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology


/-- Only the proved equality of the ACTUAL fraction inclusion is used to
align the existing finite generic comparison with ICM generic fibres. -/
def awayOriginalFullPrincipalThreeICMGenericIso :
    ICMGeometry.genericFibre (awayOriginalFullCompactOpenQuotient p hp hp5 (awayOriginalPrincipalCompactLevel p hp (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)).val).structMor ≅
      StandardModularFineLevelThreeScheme.scheme.left :=
  pullback.congrHom rfl (originalGenericInclusion_eq p hp).symm ≪≫
    awayOriginalFullPrincipalThreeGenericIso p hp hp5

@[reassoc] theorem awayOriginalFullPrincipalThreeICMGenericIso_over :
    (awayOriginalFullPrincipalThreeICMGenericIso p hp hp5).hom ≫
      fixedGenericStructureMorphism p hp = ICMGeometry.genericFibreStruct (awayOriginalFullCompactOpenQuotient p hp hp5 (awayOriginalPrincipalCompactLevel p hp (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)).val).structMor := by
  rw [awayOriginalFullPrincipalThreeICMGenericIso, Iso.trans_hom, Category.assoc,
    awayOriginalFullPrincipalThreeGenericIso_over]
  change (pullback.congrHom rfl (originalGenericInclusion_eq p hp).symm).hom ≫
    pullback.snd (awayOriginalFullCompactOpenQuotient p hp hp5 (awayOriginalPrincipalCompactLevel p hp (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)).val).structMor
      (Spec.map (CommRingCat.ofHom (algebraMap (basePrime p hp).localRing
        (FractionRing (basePrime p hp).localRing)))) = _
  simp only [pullback.congrHom_hom, pullback.map, pullback.lift_snd, Category.comp_id]
  rfl

@[reassoc] theorem awayOriginalFullPrincipalThreeICMGenericIso_coefficient :
    (awayOriginalFullPrincipalThreeICMGenericIso p hp hp5).hom ≫
      Spec.map (CommRingCat.ofHom (coordMap (basePrime p hp).localRing ℚ)) =
    ICMGeometry.genericFibreProj (awayOriginalFullCompactOpenQuotient p hp hp5 (awayOriginalPrincipalCompactLevel p hp (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)).val).structMor ≫
      (awayOriginalFullPrincipalThreeCoefficientIso p hp hp5).hom := by
  have h := awayOriginalFullPrincipalThreeGenericIso_coefficient p hp hp5
  rw [originalCoefficientGenericFiberIso_inv_fst] at h
  rw [awayOriginalFullPrincipalThreeICMGenericIso, Iso.trans_hom, Category.assoc, h]
  rw [← Category.assoc]
  congr 1
  change (pullback.congrHom rfl (originalGenericInclusion_eq p hp).symm).hom ≫
    pullback.fst (awayOriginalFullCompactOpenQuotient p hp hp5 (awayOriginalPrincipalCompactLevel p hp (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)).val).structMor
      (Spec.map (CommRingCat.ofHom (algebraMap (basePrime p hp).localRing
        (FractionRing (basePrime p hp).localRing)))) = _
  simp only [pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]
  rfl

/-- The original full generic isomorphism and the original principal-three
finite generic isomorphism commute with the actual quotient projection and
the independently defined rational coefficient projection. -/
@[reassoc] theorem awayOriginalFullPrincipalThree_genericProjection_compat :
    (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
      awayIndependentRationalLimitBase p hp hp5 =
    ICMGeometry.genericFibreMap (awayOriginalFullCompactOpenQuotient p hp hp5 (awayOriginalPrincipalCompactLevel p hp (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)).val).proj (awayOriginalFullCompactOpenQuotient p hp hp5 (awayOriginalPrincipalCompactLevel p hp (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)).val).proj_structMor ≫
      (awayOriginalFullPrincipalThreeICMGenericIso p hp hp5).hom := by
  apply (originalCoefficientGeneric_isPullback p hp).hom_ext
  · simp only [Category.assoc, awayOriginalFullPrincipalThreeICMGenericIso_coefficient,
      ICMGeometry.genericFibreMap_proj_assoc,
      awayOriginalFullPrincipalThreeCoefficientIso_projection]
    exact awayOriginalFullIndependentGenericIso_originalCoefficient p hp hp5
  · simp only [Category.assoc, awayOriginalFullPrincipalThreeICMGenericIso_over,
      ICMGeometry.genericFibreMap_struct]
    exact awayOriginalFullIndependentGenericIso_over p hp hp5

end VasiuICM
#print axioms VasiuICM.awayOriginalFullPrincipalThreeICMGenericIso
#print axioms VasiuICM.awayOriginalFullPrincipalThreeICMGenericIso_over
#print axioms VasiuICM.awayOriginalFullPrincipalThreeICMGenericIso_coefficient
#print axioms VasiuICM.awayOriginalFullPrincipalThree_genericProjection_compat
