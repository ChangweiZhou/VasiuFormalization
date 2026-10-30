import RequestProject.Vasiu.AwayPrincipalThreeSubgroupQuotientDescent

/-! Canonical choice independence for the actual below-K3 quotient. Both
cofinal levels receive the SAME original limit and actual U-action. The
isomorphism follows from produced all-target descent, not a supplied quotient
or a finite-stage point-bijection premise. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
  (U : Subgroup (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
  (hU : U ≤ generalLinearTwoAwayFromPPrincipalLevel p hp 3)
  (i j : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
  (hKi : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val ≤ U)

def awaySubgroupOriginalQuotientComparison :
    awaySubgroupOriginalQuotientScheme p hp hp5 U hU i ⟶
      awaySubgroupOriginalQuotientScheme p hp hp5 U hU j :=
  Classical.choose (awaySubgroupOriginalLimit_quotient_descent p hp hp5 U hU i hKi
    (awaySubgroupOriginalLimitQuotientMap p hp hp5 U hU j)
    (awaySubgroupOriginalLimitQuotientMap_invariant p hp hp5 U hU j))

@[reassoc] theorem awaySubgroupOriginalQuotientComparison_readback :
    awaySubgroupOriginalLimitQuotientMap p hp hp5 U hU i ≫
      awaySubgroupOriginalQuotientComparison p hp hp5 U hU i j hKi =
        awaySubgroupOriginalLimitQuotientMap p hp hp5 U hU j :=
  (Classical.choose_spec (awaySubgroupOriginalLimit_quotient_descent p hp hp5 U hU i hKi
    (awaySubgroupOriginalLimitQuotientMap p hp hp5 U hU j)
    (awaySubgroupOriginalLimitQuotientMap_invariant p hp hp5 U hU j))).1

variable (hKj : generalLinearTwoAwayFromPPrincipalLevel p hp j.val.val ≤ U)

def awaySubgroupOriginalQuotientChoiceIso :
    awaySubgroupOriginalQuotientScheme p hp hp5 U hU i ≅
      awaySubgroupOriginalQuotientScheme p hp hp5 U hU j where
  hom := awaySubgroupOriginalQuotientComparison p hp hp5 U hU i j hKi
  inv := awaySubgroupOriginalQuotientComparison p hp hp5 U hU j i hKj
  hom_inv_id := by
    apply (awaySubgroupOriginalLimit_quotient_descent p hp hp5 U hU i hKi
      (awaySubgroupOriginalLimitQuotientMap p hp hp5 U hU i)
      (awaySubgroupOriginalLimitQuotientMap_invariant p hp hp5 U hU i)).unique
    · rw [← Category.assoc, awaySubgroupOriginalQuotientComparison_readback,
        awaySubgroupOriginalQuotientComparison_readback]
    · exact Category.comp_id _
  inv_hom_id := by
    apply (awaySubgroupOriginalLimit_quotient_descent p hp hp5 U hU j hKj
      (awaySubgroupOriginalLimitQuotientMap p hp hp5 U hU j)
      (awaySubgroupOriginalLimitQuotientMap_invariant p hp hp5 U hU j)).unique
    · rw [← Category.assoc, awaySubgroupOriginalQuotientComparison_readback,
        awaySubgroupOriginalQuotientComparison_readback]
    · exact Category.comp_id _

@[reassoc] theorem awaySubgroupOriginalQuotientChoiceIso_readback :
    awaySubgroupOriginalLimitQuotientMap p hp hp5 U hU i ≫
      (awaySubgroupOriginalQuotientChoiceIso p hp hp5 U hU i j hKi hKj).hom =
        awaySubgroupOriginalLimitQuotientMap p hp hp5 U hU j :=
  awaySubgroupOriginalQuotientComparison_readback p hp hp5 U hU i j hKi

end VasiuICM
#print axioms VasiuICM.awaySubgroupOriginalQuotientChoiceIso
#print axioms VasiuICM.awaySubgroupOriginalQuotientChoiceIso_readback
