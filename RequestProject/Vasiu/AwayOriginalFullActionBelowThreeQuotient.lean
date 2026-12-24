import RequestProject.Vasiu.AwayOriginalRepresentedLimitAction
import RequestProject.Vasiu.AwayIntegralLevelOriginalPrincipalThreeLimit
import RequestProject.Vasiu.AwayCompactOpenOriginalQuotientArithmeticSmooth
import RequestProject.Conditional.FiniteLevelIntegralModels

/-! The existing genuine compact-open quotients below K(3)
are quotients for the new full represented algebraic action on the SAME original
limit. No quotients outside K(3), full continuity, or generic-source identification
are asserted. The old coordinate-base action is compared only on scheme maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

 theorem awayOriginalRepresentedLimitAction_principalThree_hom
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    (awayOriginalRepresentedLimitAction p hp hp5 g.val).asIso.hom.left =
      (awayPrincipalThreeOriginalLimitAction p hp hp5 g).asIso.hom.left := by
  calc
    _ = awayIntegralLevelOriginalLimitMap p hp hp5
        (awayPrincipalThreeToIntegralLevel p hp g) :=
      awayOriginalRepresentedLimitAction_integral_hom p hp hp5
        (awayPrincipalThreeToIntegralLevel p hp g)
    _ = _ := awayIntegralLevelOriginalLimitMap_principalThree p hp hp5 g

local instance fullActionBelowThreeTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
variable (U : FiniteLevel.CompactOpenSubgroup
  (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
  (hU : U.toSubgroup ≤ generalLinearTwoAwayFromPPrincipalLevel p hp 3)

 theorem awayOriginalFullActionBelowThree_isQuotient :
    FiniteLevel.IsFiniteLevelQuotient (awayOriginalRepresentedLimitAction p hp hp5)
      U.toSubgroup (awayCompactOpenOriginalLimitQuotientMap p hp hp5 U hU) where
  invariant := by
    intro g hg
    change (awayOriginalRepresentedLimitAction p hp hp5 g).asIso.hom.left ≫ _ = _
    rw [awayOriginalRepresentedLimitAction_principalThree_hom p hp hp5
      (⟨g, hU hg⟩ : generalLinearTwoAwayFromPPrincipalLevel p hp 3)]
    exact awayCompactOpenOriginalLimitQuotientMap_invariant p hp hp5 U hU ⟨g, hg⟩
  universal := by
    intro Z f hf
    apply awayCompactOpenOriginalLimit_quotient_descent p hp hp5 U hU f
    intro u
    have h := hf u.val u.property
    change (awayOriginalRepresentedLimitAction p hp hp5 u.val).asIso.hom.left ≫ f = f at h
    exact (congrArg (fun k => k ≫ f)
      (awayOriginalRepresentedLimitAction_principalThree_hom p hp hp5
        (Subgroup.inclusion hU u))).symm.trans h

 def awayOriginalFullActionBelowThreeQuotient :
    FiniteLevel.FiniteLevelQuotient (awayOriginalRepresentedLimitAction p hp hp5)
      U.toSubgroup where
  Q := awayCompactOpenOriginalQuotientScheme p hp hp5 U hU
  proj := awayCompactOpenOriginalLimitQuotientMap p hp hp5 U hU
  isQuotient := awayOriginalFullActionBelowThree_isQuotient p hp hp5 U hU

@[simp] theorem awayOriginalFullActionBelowThreeQuotient_projection :
    (awayOriginalFullActionBelowThreeQuotient p hp hp5 U hU).proj =
      awayCompactOpenOriginalLimitQuotientMap p hp hp5 U hU := rfl

 theorem awayOriginalFullActionBelowThreeQuotient_structMor :
    (awayOriginalFullActionBelowThreeQuotient p hp hp5 U hU).structMor =
      awayCompactOpenOriginalQuotientStructureMorphism p hp hp5 U hU := by
  apply (awayOriginalFullActionBelowThree_isQuotient p hp hp5 U hU).hom_ext
  exact (awayOriginalFullActionBelowThreeQuotient p hp hp5 U hU).proj_structMor.trans
    (awayCompactOpenOriginalLimitQuotientMap_structureMorphism p hp hp5 U hU).symm

end VasiuICM
#print axioms VasiuICM.awayOriginalRepresentedLimitAction_principalThree_hom
#print axioms VasiuICM.awayOriginalFullActionBelowThree_isQuotient
#print axioms VasiuICM.awayOriginalFullActionBelowThreeQuotient_structMor
