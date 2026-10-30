import RequestProject.Vasiu.AwayOriginalPrincipalSelectedQuotientIso

/-! The actual principal-level family is cofinal in the restricted compact-open
index, and its quotient comparison respects the ORIGINAL stage transitions. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

theorem awayOriginalPrincipalCompactLevel_mono
    {i j : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)} (h : i ≤ j) :
    awayOriginalPrincipalCompactLevel p hp i ≤ awayOriginalPrincipalCompactLevel p hp j :=
  generalLinearTwoAwayFromPPrincipalLevel_antitone p hp h

theorem awayOriginalPrincipalCompactLevel_cofinal (U : AwayBelowThreeCompactOpenLevel p hp) :
    U ≤ awayOriginalPrincipalCompactLevel p hp
      (awayCompactOpenOriginalQuotientIndex p hp hp5 U.val) :=
  awayCompactOpenOriginalQuotientIndex_le p hp hp5 U.val

@[reassoc] theorem awayOriginalPrincipalSelectedQuotientIso_transition
    {i j : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)} (h : i ≤ j) :
    awayBelowThreeLevelTransition p hp hp5 (awayOriginalPrincipalCompactLevel_mono p hp h) ≫
      (awayOriginalPrincipalSelectedQuotientIso p hp i hp5).hom =
        (awayOriginalPrincipalSelectedQuotientIso p hp j hp5).hom ≫
          originalPrescribedDrinfeldTransitionMap ((basePrime p hp).localRing)
            (show i.val ≤ j.val from h) i.property
            (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property)
            (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) j.val j.property) := by
  apply awayBelowThreeLevelProjection_hom_ext p hp hp5 (awayOriginalPrincipalCompactLevel p hp j)
  rw [← Category.assoc,awayBelowThreeLevelTransition_projection,
    awayOriginalPrincipalSelectedQuotientIso_projection,← Category.assoc,
    awayOriginalPrincipalSelectedQuotientIso_projection,
    originalPrescribedDrinfeldLimitProjection_compat]
  exact h

end VasiuICM
#print axioms VasiuICM.awayOriginalPrincipalCompactLevel_cofinal
#print axioms VasiuICM.awayOriginalPrincipalSelectedQuotientIso_transition
