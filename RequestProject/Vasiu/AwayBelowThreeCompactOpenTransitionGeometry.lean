import RequestProject.Vasiu.AwayBelowThreeCompactOpenTransitions

/-! Finite étale surjectivity of the produced below-K(3) transitions.
Finite-type smoothness belongs to the finite quotients, not the limit. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

theorem awayBelowThreeLevelTransition_finiteEtale_surjective
    {U V : AwayBelowThreeCompactOpenLevel p hp} (h : U ≤ V) :
    IsFinite (awayBelowThreeLevelTransition p hp hp5 h) ∧
      Etale (awayBelowThreeLevelTransition p hp hp5 h) ∧
      Surjective (awayBelowThreeLevelTransition p hp hp5 h) := by
  let t := awayBelowThreeLevelTransition p hp hp5 h
  let bU := awayCompactOpenOriginalQuotientBase p hp hp5 U.val U.property
  let bV := awayCompactOpenOriginalQuotientBase p hp hp5 V.val V.property
  have hU := awayCompactOpenOriginalQuotientBase_finiteEtale_surjective p hp hp5 U.val U.property
  have hV := awayCompactOpenOriginalQuotientBase_finiteEtale_surjective p hp hp5 V.val V.property
  letI : IsFinite bU := hU.1
  letI : Etale bU := hU.2.1
  letI : IsFinite (t ≫ bU) := by
    change IsFinite (awayBelowThreeLevelTransition p hp hp5 h ≫
      awayCompactOpenOriginalQuotientBase p hp hp5 U.val U.property)
    rw [awayBelowThreeLevelTransition_base]
    exact hV.1
  letI : Etale (t ≫ bU) := by
    change Etale (awayBelowThreeLevelTransition p hp hp5 h ≫
      awayCompactOpenOriginalQuotientBase p hp hp5 U.val U.property)
    rw [awayBelowThreeLevelTransition_base]
    exact hV.2.1
  refine ⟨IsFinite.of_comp t bU,Etale.of_comp t bU,?_⟩
  let πV := awayBelowThreeLevelProjection p hp hp5 V
  letI : Surjective (πV ≫ t) := by
    change Surjective (awayBelowThreeLevelProjection p hp hp5 V ≫
      awayBelowThreeLevelTransition p hp hp5 h)
    rw [awayBelowThreeLevelTransition_projection]
    exact awayBelowThreeLevelProjection_surjective p hp hp5 U
  exact Surjective.of_comp πV t

theorem awayBelowThreeLevel_smooth_finiteType
    (U : AwayBelowThreeCompactOpenLevel p hp) :
    Smooth (awayCompactOpenOriginalQuotientStructureMorphism p hp hp5 U.val U.property) ∧
      LocallyOfFiniteType (awayCompactOpenOriginalQuotientStructureMorphism p hp hp5 U.val U.property) ∧
      QuasiCompact (awayCompactOpenOriginalQuotientStructureMorphism p hp hp5 U.val U.property) := by
  letI : Smooth (awayCompactOpenOriginalQuotientStructureMorphism p hp hp5 U.val U.property) :=
    awayCompactOpenOriginalQuotientStructureMorphism_smooth p hp hp5 U.val U.property
  exact ⟨inferInstance,inferInstance,inferInstance⟩

end VasiuICM
#print axioms VasiuICM.awayBelowThreeLevelTransition_finiteEtale_surjective
#print axioms VasiuICM.awayBelowThreeLevel_smooth_finiteType
