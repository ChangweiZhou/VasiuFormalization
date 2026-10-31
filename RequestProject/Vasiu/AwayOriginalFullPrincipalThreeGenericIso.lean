import RequestProject.Vasiu.AwayOriginalFullCompactOpenQuotient
import RequestProject.Vasiu.AwayOriginalPrincipalSelectedQuotientIso
import RequestProject.Vasiu.OriginalPrescribedLevelThreeBaseIso
import RequestProject.Vasiu.OriginalCoefficientGenericFiberIso

/-! Concrete adapter to the independently fixed rational principal-three
scheme. No full generic tower or generic action identification is asserted. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

/-- Base change of an explicitly over-base isomorphism, with no chosen
identification of either fibre. -/
def schemeIsoBaseChange {X Y S T : Scheme} (e : X ≅ Y)
    (f : X ⟶ S) (g : Y ⟶ S) (t : T ⟶ S) (he : e.hom ≫ g = f) :
    pullback f t ≅ pullback g t where
  hom := pullback.lift (pullback.fst f t ≫ e.hom) (pullback.snd f t)
    (by rw [Category.assoc, he, pullback.condition])
  inv := pullback.lift (pullback.fst g t ≫ e.inv) (pullback.snd g t)
    (by rw [← he, Category.assoc, Iso.inv_hom_id_assoc, pullback.condition])
  hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc]
  inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc]

@[reassoc (attr := simp)] theorem schemeIsoBaseChange_hom_fst
    {X Y S T : Scheme} (e : X ≅ Y) (f : X ⟶ S) (g : Y ⟶ S)
    (t : T ⟶ S) (he : e.hom ≫ g = f) :
    (schemeIsoBaseChange e f g t he).hom ≫ pullback.fst g t =
      pullback.fst f t ≫ e.hom := by simp [schemeIsoBaseChange]

@[reassoc (attr := simp)] theorem schemeIsoBaseChange_hom_snd
    {X Y S T : Scheme} (e : X ≅ Y) (f : X ⟶ S) (g : Y ⟶ S)
    (t : T ⟶ S) (he : e.hom ≫ g = f) :
    (schemeIsoBaseChange e f g t he).hom ≫ pullback.snd g t =
      pullback.snd f t := by simp [schemeIsoBaseChange]

open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree StandardModularLevelThreeGenericScheme
open FiniteLevel
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
/-- New all-compact-open quotient -> old selected K3 quotient -> original
prescribed stage three -> original coefficient scheme. -/
def awayOriginalFullPrincipalThreeCoefficientIso :
    ((awayOriginalFullCompactOpenQuotient p hp hp5 (awayOriginalPrincipalCompactLevel p hp (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing))).val)).Q ≅ Spec (.of (CoordinateRing ((basePrime p hp).localRing))) :=
  FiniteLevelQuotient.comparisonIso (awayOriginalFullCompactOpenQuotient p hp hp5 (awayOriginalPrincipalCompactLevel p hp (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing))).val) (awayOriginalFullActionBelowThreeQuotient p hp hp5 (awayOriginalPrincipalCompactLevel p hp (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing))).val (awayOriginalPrincipalCompactLevel p hp (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing))).property) ≪≫
    awayOriginalPrincipalSelectedQuotientIso p hp (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)) hp5 ≪≫
    originalPrescribedLevelThreeBaseIso ((basePrime p hp).localRing) (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).property)

@[reassoc] theorem awayOriginalFullPrincipalThreeCoefficientIso_projection :
    ((awayOriginalFullCompactOpenQuotient p hp hp5 (awayOriginalPrincipalCompactLevel p hp (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing))).val)).proj ≫ (awayOriginalFullPrincipalThreeCoefficientIso p hp hp5).hom =
      originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing) := by
  unfold awayOriginalFullPrincipalThreeCoefficientIso
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
    FiniteLevelQuotient.comparisonIso_hom, FiniteLevelQuotient.proj_comparison]
  change awayBelowThreeLevelProjection p hp hp5 (awayOriginalPrincipalCompactLevel p hp (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing))) ≫
    (awayOriginalPrincipalSelectedQuotientIso p hp (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)) hp5).hom ≫ ((originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).property)).baseMap = _
  rw [← Category.assoc, awayOriginalPrincipalSelectedQuotientIso_projection]
  rfl

 theorem awayOriginalFullPrincipalThreeCoefficientIso_over :
    (awayOriginalFullPrincipalThreeCoefficientIso p hp hp5).hom ≫ (Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing) (CoordinateRing ((basePrime p hp).localRing))))) =
      ((awayOriginalFullCompactOpenQuotient p hp hp5 (awayOriginalPrincipalCompactLevel p hp (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing))).val)).structMor := by
  apply ((awayOriginalFullCompactOpenQuotient p hp hp5 (awayOriginalPrincipalCompactLevel p hp (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing))).val)).isQuotient.hom_ext
  rw [← Category.assoc, awayOriginalFullPrincipalThreeCoefficientIso_projection,
    FiniteLevelQuotient.proj_structMor]

/-- Actual new full-system K3 generic fibre, with the independently fixed
rational principal-three scheme as target. -/
def awayOriginalFullPrincipalThreeGenericIso :
    pullback ((awayOriginalFullCompactOpenQuotient p hp hp5 (awayOriginalPrincipalCompactLevel p hp (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing))).val)).structMor (Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing) (FractionRing ((basePrime p hp).localRing))))) ≅ StandardModularFineLevelThreeScheme.scheme.left :=
  schemeIsoBaseChange (awayOriginalFullPrincipalThreeCoefficientIso p hp hp5)
    ((awayOriginalFullCompactOpenQuotient p hp hp5 (awayOriginalPrincipalCompactLevel p hp (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing))).val)).structMor (Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing) (CoordinateRing ((basePrime p hp).localRing))))) (Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing) (FractionRing ((basePrime p hp).localRing))))) (awayOriginalFullPrincipalThreeCoefficientIso_over p hp hp5) ≪≫
      originalCoefficientGenericFiberIso p hp

@[reassoc] theorem awayOriginalFullPrincipalThreeGenericIso_over :
    (awayOriginalFullPrincipalThreeGenericIso p hp hp5).hom ≫
      fixedGenericStructureMorphism p hp = pullback.snd ((awayOriginalFullCompactOpenQuotient p hp hp5 (awayOriginalPrincipalCompactLevel p hp (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing))).val)).structMor (Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing) (FractionRing ((basePrime p hp).localRing))))) := by
  rw [awayOriginalFullPrincipalThreeGenericIso, Iso.trans_hom, Category.assoc,
    originalCoefficientGenericFiberIso_hom_over, schemeIsoBaseChange_hom_snd]

/-- The rational comparison remembers the actual coefficient projection:
undoing just the rational coefficient comparison gives the base-changed
original coefficient map, not an arbitrary automorphism of the rational model. -/
@[reassoc] theorem awayOriginalFullPrincipalThreeGenericIso_coefficient :
    (awayOriginalFullPrincipalThreeGenericIso p hp hp5).hom ≫
      (originalCoefficientGenericFiberIso p hp).inv ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing) (CoordinateRing ((basePrime p hp).localRing))))) (Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing) (FractionRing ((basePrime p hp).localRing))))) =
      pullback.fst ((awayOriginalFullCompactOpenQuotient p hp hp5 (awayOriginalPrincipalCompactLevel p hp (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing))).val)).structMor (Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing) (FractionRing ((basePrime p hp).localRing))))) ≫
        (awayOriginalFullPrincipalThreeCoefficientIso p hp hp5).hom := by
  simp [awayOriginalFullPrincipalThreeGenericIso, Category.assoc]

end VasiuICM

#print axioms VasiuICM.awayOriginalFullPrincipalThreeCoefficientIso
#print axioms VasiuICM.awayOriginalFullPrincipalThreeCoefficientIso_projection
#print axioms VasiuICM.awayOriginalFullPrincipalThreeCoefficientIso_over
#print axioms VasiuICM.awayOriginalFullPrincipalThreeGenericIso
#print axioms VasiuICM.awayOriginalFullPrincipalThreeGenericIso_over
#print axioms VasiuICM.awayOriginalFullPrincipalThreeGenericIso_coefficient
