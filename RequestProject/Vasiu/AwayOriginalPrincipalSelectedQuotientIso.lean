import RequestProject.Vasiu.AwayBelowThreeCompactOpenTransitions
import RequestProject.Vasiu.AwayPrincipalLevelOriginalLimitQuotientDescent

/-! A principal compact-open selected quotient is canonically the ORIGINAL
arithmetic stage D_i. Both projections are actual quotients of the SAME
limit by K(i); no supplied model identification or pointwise shortcut. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime)
local instance originalPrincipalSelectedTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
variable (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))

def awayOriginalPrincipalCompactLevel : AwayBelowThreeCompactOpenLevel p hp :=
  ⟨{ toSubgroup := generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val
     isCompact' := (generalLinearTwoAwayFromPPrincipalLevel_isCompactOpen p hp
       i.val.val (by have := i.val.two_le; omega)).1
     isOpen' := (generalLinearTwoAwayFromPPrincipalLevel_isCompactOpen p hp
       i.val.val (by have := i.val.two_le; omega)).2 },
    generalLinearTwoAwayFromPPrincipalLevel_antitone p hp i.property⟩

variable (hp5 : 5 ≤ p)

def awayOriginalPrincipalSelectedToStage :
    awayBelowThreeLevelScheme p hp hp5 (awayOriginalPrincipalCompactLevel p hp i) ⟶
      Spec (CommRingCat.of
        (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) :=
  Classical.choose (awayCompactOpenOriginalLimit_quotient_descent p hp hp5
    (awayOriginalPrincipalCompactLevel p hp i).val
    (awayOriginalPrincipalCompactLevel p hp i).property
    (originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i)
    (awayPrincipalLevelOriginalLimitAction_projection p hp hp5 i))

@[reassoc] theorem awayOriginalPrincipalSelectedToStage_projection :
    awayBelowThreeLevelProjection p hp hp5 (awayOriginalPrincipalCompactLevel p hp i) ≫
      awayOriginalPrincipalSelectedToStage p hp i hp5 =
        originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i :=
  (Classical.choose_spec (awayCompactOpenOriginalLimit_quotient_descent p hp hp5
    (awayOriginalPrincipalCompactLevel p hp i).val
    (awayOriginalPrincipalCompactLevel p hp i).property
    (originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i)
    (awayPrincipalLevelOriginalLimitAction_projection p hp hp5 i))).1

def awayOriginalStageToPrincipalSelected :
    Spec (CommRingCat.of
      (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) ⟶
        awayBelowThreeLevelScheme p hp hp5 (awayOriginalPrincipalCompactLevel p hp i) :=
  Classical.choose (awayPrincipalLevelOriginalLimit_quotient_descent p hp hp5 i
    (awayBelowThreeLevelProjection p hp hp5 (awayOriginalPrincipalCompactLevel p hp i))
    (awayCompactOpenOriginalLimitQuotientMap_invariant p hp hp5
      (awayOriginalPrincipalCompactLevel p hp i).val
      (awayOriginalPrincipalCompactLevel p hp i).property))

@[reassoc] theorem awayOriginalStageToPrincipalSelected_projection :
    originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i ≫
      awayOriginalStageToPrincipalSelected p hp i hp5 =
        awayBelowThreeLevelProjection p hp hp5 (awayOriginalPrincipalCompactLevel p hp i) :=
  (Classical.choose_spec (awayPrincipalLevelOriginalLimit_quotient_descent p hp hp5 i
    (awayBelowThreeLevelProjection p hp hp5 (awayOriginalPrincipalCompactLevel p hp i))
    (awayCompactOpenOriginalLimitQuotientMap_invariant p hp hp5
      (awayOriginalPrincipalCompactLevel p hp i).val
      (awayOriginalPrincipalCompactLevel p hp i).property))).1

def awayOriginalPrincipalSelectedQuotientIso :
    awayBelowThreeLevelScheme p hp hp5 (awayOriginalPrincipalCompactLevel p hp i) ≅
      Spec (CommRingCat.of
        (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) where
  hom := awayOriginalPrincipalSelectedToStage p hp i hp5
  inv := awayOriginalStageToPrincipalSelected p hp i hp5
  hom_inv_id := by
    apply awayBelowThreeLevelProjection_hom_ext p hp hp5 (awayOriginalPrincipalCompactLevel p hp i)
    rw [← Category.assoc,awayOriginalPrincipalSelectedToStage_projection,
      awayOriginalStageToPrincipalSelected_projection,Category.comp_id]
  inv_hom_id := by
    apply (awayPrincipalLevelOriginalLimit_quotient_descent p hp hp5 i
      (originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i)
      (awayPrincipalLevelOriginalLimitAction_projection p hp hp5 i)).unique
    · rw [← Category.assoc,awayOriginalStageToPrincipalSelected_projection,
        awayOriginalPrincipalSelectedToStage_projection]
    · exact Category.comp_id _

@[reassoc] theorem awayOriginalPrincipalSelectedQuotientIso_projection :
    awayBelowThreeLevelProjection p hp hp5 (awayOriginalPrincipalCompactLevel p hp i) ≫
      (awayOriginalPrincipalSelectedQuotientIso p hp i hp5).hom =
        originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i :=
  awayOriginalPrincipalSelectedToStage_projection p hp i hp5

end VasiuICM
#print axioms VasiuICM.awayOriginalPrincipalSelectedQuotientIso
#print axioms VasiuICM.awayOriginalPrincipalSelectedQuotientIso_projection
