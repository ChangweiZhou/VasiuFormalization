import RequestProject.Vasiu.AwayBelowThreeFiniteEtaleTower
import RequestProject.Vasiu.OriginalPrescribedDrinfeldLimitFlatSurjective
import RequestProject.Conditional.FiniteTransitionProEtaleCover
import RequestProject.Conditional.AffineTowerLimitFaithfullyFlat

/-! SAME original apex and maps, now over the coefficient base. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

def awayBelowThreeOverLimitCone :
    Cone (awayBelowThreeFiniteEtaleTower p hp hp5).overDiagram where
  pt := Over.mk (originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing))
  π :=
    { app := fun U => Over.homMk (awayBelowThreeLevelProjection p hp hp5 U.unop)
        (awayCompactOpenOriginalLimitQuotientMap_base p hp hp5 U.unop.val U.unop.property)
      naturality := by
        intro U V f
        apply Over.OverMorphism.ext
        change (𝟙 _) ≫ awayBelowThreeLevelProjection p hp hp5 V.unop =
          awayBelowThreeLevelProjection p hp hp5 U.unop ≫
            awayBelowThreeLevelTransition p hp hp5 (leOfHom f.unop)
        rw [Category.id_comp]
        exact (awayBelowThreeLevelTransition_projection p hp hp5 (leOfHom f.unop)).symm }

def awayBelowThreeOverLimitCone_isLimit :
    IsLimit (awayBelowThreeOverLimitCone p hp hp5) := by
  apply isLimitOfReflects
    (Over.forget (Spec (.of (CoordinateRing ((basePrime p hp).localRing)))))
  let e := awayBelowThreeFiniteEtaleTowerDiagramIso p hp hp5
  let c := (Cones.postcompose e.inv).obj (awayBelowThreeOriginalLimitCone p hp hp5)
  have hc : IsLimit c :=
    (IsLimit.postcomposeInvEquiv e (awayBelowThreeOriginalLimitCone p hp hp5)).symm
      (awayBelowThreeOriginalLimitCone_isLimit p hp hp5)
  apply hc.ofIsoLimit
  refine Cones.ext (Iso.refl _) ?_
  intro U
  change awayBelowThreeLevelProjection p hp hp5 U.unop ≫ 𝟙 _ =
    (𝟙 _) ≫ awayBelowThreeLevelProjection p hp hp5 U.unop
  simp only [Category.comp_id,Category.id_comp]

def awayBelowThreeOriginalProEtaleRealization :
    ProEtale.ProEtaleRealization (awayBelowThreeFiniteEtaleTower p hp hp5) where
  cone := awayBelowThreeOverLimitCone p hp hp5
  isLimit := awayBelowThreeOverLimitCone_isLimit p hp hp5
  cover_surjective := originalPrescribedDrinfeldLimitBase_surjective _
  cover_flat := originalPrescribedDrinfeldLimitBase_flat _

@[simp] theorem awayBelowThreeOriginalProEtaleRealization_projection
    (U : AwayBelowThreeCompactOpenLevel p hp) :
    (awayBelowThreeOriginalProEtaleRealization p hp hp5).proj U =
      awayBelowThreeLevelProjection p hp hp5 U := rfl

def awayBelowThreeFiniteTransitionPresentation :
    ProEtale.FiniteTransitionProEtaleCoverData
      (originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing)) where
  tower := awayBelowThreeFiniteEtaleTower p hp hp5
  realization := awayBelowThreeOriginalProEtaleRealization p hp hp5
  iso := Iso.refl _
  iso_hom_structureMorphism := Category.id_comp _
  transition_finite := awayBelowThreeFiniteEtaleTower_transition_finite p hp hp5

theorem awayBelowThreeLevelProjection_flat_surjective
    (U : AwayBelowThreeCompactOpenLevel p hp) :
    Flat (awayBelowThreeLevelProjection p hp hp5 U) ∧
      Surjective (awayBelowThreeLevelProjection p hp hp5 U) :=
  (awayBelowThreeFiniteEtaleTower p hp hp5).flat_and_surjective_π
    ((awayBelowThreeFiniteEtaleTower p hp hp5).isLimitForgetMapCone
      (awayBelowThreeOverLimitCone_isLimit p hp hp5)) U

/-- Actual per-compact-level projection, not the coefficient-base projection. -/
def awayBelowThreeLevelProjection_finiteTransitionPresentation
    (U : AwayBelowThreeCompactOpenLevel p hp) :
    ProEtale.FiniteTransitionProEtaleCoverData
      (awayBelowThreeLevelProjection p hp hp5 U) := by
  have h := (awayBelowThreeFiniteTransitionPresentation p hp hp5).above U
    (awayBelowThreeLevelProjection_flat_surjective p hp hp5 U).2
    (awayBelowThreeLevelProjection_flat_surjective p hp hp5 U).1
  simpa only [Iso.refl_hom,Category.id_comp] using! h
end VasiuICM
#print axioms VasiuICM.awayBelowThreeLevelProjection_flat_surjective
#print axioms VasiuICM.awayBelowThreeLevelProjection_finiteTransitionPresentation
