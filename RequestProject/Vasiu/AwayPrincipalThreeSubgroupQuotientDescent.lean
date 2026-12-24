import RequestProject.Vasiu.AwayPrincipalThreeSubgroupDescentStages

/-! Actual transitive descent: the original limit modulo U≤K3 is the literal
finite invariant quotient at any original level K(i)≤U. The K(i) quotient is
proved by the imported producer, never supplied as a hypothesis. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
  (U : Subgroup (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
  (hU : U ≤ generalLinearTwoAwayFromPPrincipalLevel p hp 3)
  (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))

theorem awaySubgroupOriginalLimit_quotient_descent
    (hKi : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val ≤ U)
    {Z : Scheme} (f : originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) ⟶ Z)
    (hf : ∀ u : U,
      (awayPrincipalThreeOriginalLimitAction p hp hp5 (Subgroup.inclusion hU u)).asIso.hom.left ≫ f = f) :
    ∃! k : awaySubgroupOriginalQuotientScheme p hp hp5 U hU i ⟶ Z,
      awaySubgroupOriginalLimitQuotientMap p hp hp5 U hU i ≫ k = f := by
  obtain ⟨g,hg,hguniq⟩ := awayPrincipalLevelOriginalLimit_quotient_descent p hp hp5 i f
    (awaySubgroupOriginal_restrict_invariance p hp hp5 U hU i hKi f hf)
  obtain ⟨k,hk,hkuniq⟩ := awaySubgroupOriginal_stage_quotient_descent p hp hp5 U hU i g
    (awaySubgroupOriginal_stage_invariance p hp hp5 U hU i f hf g hg)
  refine ⟨k,?_,?_⟩
  · change (originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i ≫
      awaySubgroupOriginalStageQuotientMap p hp hp5 U hU i) ≫ k = f
    rw [Category.assoc,hk,hg]
  · intro k' hk'
    apply hkuniq k'
    apply hguniq (awaySubgroupOriginalStageQuotientMap p hp hp5 U hU i ≫ k')
    simpa only [awaySubgroupOriginalLimitQuotientMap,Category.assoc] using! hk'

end VasiuICM
#print axioms VasiuICM.awaySubgroupOriginalLimit_quotient_descent
