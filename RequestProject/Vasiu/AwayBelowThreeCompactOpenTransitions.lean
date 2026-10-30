import RequestProject.Vasiu.AwayBelowThreeCompactOpenLevel

/-! Produced transitions between the actual below-K(3) quotients, with
literal projection and arithmetic-base readbacks. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable {U V W : AwayBelowThreeCompactOpenLevel p hp}

def awayBelowThreeLevelTransition (h : U ≤ V) :
    awayBelowThreeLevelScheme p hp hp5 V ⟶ awayBelowThreeLevelScheme p hp hp5 U :=
  Classical.choose (awayCompactOpenOriginalLimit_quotient_descent p hp hp5 V.val V.property
    (awayBelowThreeLevelProjection p hp hp5 U) (by
      intro v
      exact awayCompactOpenOriginalLimitQuotientMap_invariant p hp hp5 U.val U.property
        ⟨v.val,h v.property⟩))

@[reassoc] theorem awayBelowThreeLevelTransition_projection (h : U ≤ V) :
    awayBelowThreeLevelProjection p hp hp5 V ≫ awayBelowThreeLevelTransition p hp hp5 h =
      awayBelowThreeLevelProjection p hp hp5 U :=
  (Classical.choose_spec (awayCompactOpenOriginalLimit_quotient_descent p hp hp5 V.val V.property
    (awayBelowThreeLevelProjection p hp hp5 U) (by
      intro v
      exact awayCompactOpenOriginalLimitQuotientMap_invariant p hp hp5 U.val U.property
        ⟨v.val,h v.property⟩))).1

@[reassoc] theorem awayBelowThreeLevelTransition_base (h : U ≤ V) :
    awayBelowThreeLevelTransition p hp hp5 h ≫
      awayCompactOpenOriginalQuotientBase p hp hp5 U.val U.property =
        awayCompactOpenOriginalQuotientBase p hp hp5 V.val V.property := by
  apply awayBelowThreeLevelProjection_hom_ext p hp hp5 V
  rw [← Category.assoc,awayBelowThreeLevelTransition_projection]
  exact (awayCompactOpenOriginalLimitQuotientMap_base p hp hp5 U.val U.property).trans
    (awayCompactOpenOriginalLimitQuotientMap_base p hp hp5 V.val V.property).symm

@[reassoc] theorem awayBelowThreeLevelTransition_structureMorphism (h : U ≤ V) :
    awayBelowThreeLevelTransition p hp hp5 h ≫
      awayCompactOpenOriginalQuotientStructureMorphism p hp hp5 U.val U.property =
        awayCompactOpenOriginalQuotientStructureMorphism p hp hp5 V.val V.property := by
  unfold awayCompactOpenOriginalQuotientStructureMorphism
  rw [← Category.assoc,awayBelowThreeLevelTransition_base]

theorem awayBelowThreeLevelTransition_refl (U : AwayBelowThreeCompactOpenLevel p hp) :
    awayBelowThreeLevelTransition p hp hp5 (le_refl U) = 𝟙 _ := by
  apply awayBelowThreeLevelProjection_hom_ext p hp hp5 U
  rw [awayBelowThreeLevelTransition_projection,Category.comp_id]

@[reassoc] theorem awayBelowThreeLevelTransition_comp (h : U ≤ V) (h' : V ≤ W) :
    awayBelowThreeLevelTransition p hp hp5 h' ≫ awayBelowThreeLevelTransition p hp hp5 h =
      awayBelowThreeLevelTransition p hp hp5 (h.trans h') := by
  apply awayBelowThreeLevelProjection_hom_ext p hp hp5 W
  rw [← Category.assoc,awayBelowThreeLevelTransition_projection,
    awayBelowThreeLevelTransition_projection,awayBelowThreeLevelTransition_projection]

end VasiuICM
#print axioms VasiuICM.awayBelowThreeLevelTransition
#print axioms VasiuICM.awayBelowThreeLevelTransition_base
#print axioms VasiuICM.awayBelowThreeLevelTransition_structureMorphism
#print axioms VasiuICM.awayBelowThreeLevelTransition_refl
#print axioms VasiuICM.awayBelowThreeLevelTransition_comp
