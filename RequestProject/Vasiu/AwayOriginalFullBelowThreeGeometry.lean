import RequestProject.Vasiu.AwayOriginalFullLevelLimitReceiver
import RequestProject.Vasiu.AwayBelowThreeCompactOpenTransitionGeometry

/-! Canonical transport to any genuine full quotient system. Only levels
contained in K(3) occur. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve FiniteLevel
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance fullBelowGeometryTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
variable (D : FiniteLevelSystem (awayOriginalRepresentedLimitAction p hp hp5))

@[reassoc] theorem awayFullLevelBelowComparison_structure
    (U : AwayBelowThreeCompactOpenLevel p hp) :
    (awayFullLevelBelowComparison p hp hp5 D U).hom ≫
      awayCompactOpenOriginalQuotientStructureMorphism p hp hp5 U.val U.property =
        (D U.val).structMor := by
  rw [← awayOriginalFullActionBelowThreeQuotient_structMor]
  exact FiniteLevelQuotient.structMor_of_comparison (D U.val)
    (awayOriginalFullActionBelowThreeQuotient p hp hp5 U.val U.property)
    (awayFullLevelBelowComparison p hp hp5 D U)
    (awayFullLevelBelowComparison_projection p hp hp5 D U)

theorem awayFullLevelBelow_smooth_finiteType
    (U : AwayBelowThreeCompactOpenLevel p hp) :
    Smooth (D U.val).structMor ∧
      LocallyOfFiniteType (D U.val).structMor ∧
      QuasiCompact (D U.val).structMor := by
  have h := awayBelowThreeLevel_smooth_finiteType p hp hp5 U
  letI := h.1
  letI := h.2.1
  letI := h.2.2
  rw [← awayFullLevelBelowComparison_structure p hp hp5 D U]
  exact ⟨inferInstance,inferInstance,inferInstance⟩

theorem awayFullLevelBelow_transition_eq
    {U V : AwayBelowThreeCompactOpenLevel p hp} (h : U ≤ V) :
    D.transition h =
      (awayFullLevelBelowComparison p hp hp5 D V).hom ≫
        awayBelowThreeLevelTransition p hp hp5 h ≫
          (awayFullLevelBelowComparison p hp hp5 D U).inv := by
  apply (cancel_mono (awayFullLevelBelowComparison p hp hp5 D U).hom).mp
  rw [awayFullLevelBelowComparison_transition]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem awayFullLevelBelow_transition_finiteEtale_surjective
    {U V : AwayBelowThreeCompactOpenLevel p hp} (h : U ≤ V) :
    IsFinite (D.transition h) ∧ Etale (D.transition h) ∧
      Surjective (D.transition h) := by
  have hgeo := awayBelowThreeLevelTransition_finiteEtale_surjective p hp hp5 h
  letI := hgeo.1
  letI := hgeo.2.1
  letI := hgeo.2.2
  rw [awayFullLevelBelow_transition_eq p hp hp5 D h]
  exact ⟨inferInstance,inferInstance,inferInstance⟩

/-- The base is supplied only as an actual compact-open object equal to K(3),
not as a geometric hypothesis. Instantiate with the existing principal level. -/
theorem awayFullLevel_isSmoothTower
    (K : CompactOpenSubgroup
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
    (hK : K.toSubgroup = generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    IsSmoothLevelTower D K where
  smooth := by
    intro U hU
    exact (awayFullLevelBelow_smooth_finiteType p hp hp5 D
      ⟨U, hU.trans (le_of_eq hK)⟩).1
  locallyOfFiniteType := by
    intro U hU
    exact (awayFullLevelBelow_smooth_finiteType p hp hp5 D
      ⟨U, hU.trans (le_of_eq hK)⟩).2.1
  quasiCompact := by
    intro U hU
    exact (awayFullLevelBelow_smooth_finiteType p hp hp5 D
      ⟨U, hU.trans (le_of_eq hK)⟩).2.2
  etale := by
    intro U V h hV
    exact (awayFullLevelBelow_transition_finiteEtale_surjective p hp hp5 D
      (U := ⟨V,hV.trans (le_of_eq hK)⟩)
      (V := ⟨U,h.trans (hV.trans (le_of_eq hK))⟩) h).2.1
  finite := by
    intro U V h hV
    exact (awayFullLevelBelow_transition_finiteEtale_surjective p hp hp5 D
      (U := ⟨V,hV.trans (le_of_eq hK)⟩)
      (V := ⟨U,h.trans (hV.trans (le_of_eq hK))⟩) h).1
  surjective := by
    intro U V h hV
    exact (awayFullLevelBelow_transition_finiteEtale_surjective p hp hp5 D
      (U := ⟨V,hV.trans (le_of_eq hK)⟩)
      (V := ⟨U,h.trans (hV.trans (le_of_eq hK))⟩) h).2.2
end VasiuICM
#print axioms VasiuICM.awayFullLevelBelow_smooth_finiteType
#print axioms VasiuICM.awayFullLevelBelow_transition_finiteEtale_surjective
#print axioms VasiuICM.awayFullLevel_isSmoothTower
