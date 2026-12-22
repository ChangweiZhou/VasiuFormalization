import RequestProject.Vasiu.OriginalPrescribedCoefficientTransitionNaturality
import RequestProject.Vasiu.AwayRationalPrescribedIndexComparison

/-! Actual coordinate-ring comparison on the unchanged original index and its
independent numerical prime-to-p reindexing. No colimit base-change assertion. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularLevelThreeGenericScheme
variable (p : ℕ) (hp : p.Prime)
local instance awayRationalDiagramMapLocalAlgebra : Algebra (basePrime p hp).localRing ℚ := (localRingToRat p hp).toAlgebra

/-- The natural transformation consists of the actual produced stage maps. -/
def awayOriginalRationalPrescribedDiagramMap :
    originalPrescribedDrinfeldRingDiagram (basePrime p hp).localRing ⟶
      awayRationalPrescribedRingDiagram p hp where
  app i := Spec.preimage (awayOriginalRationalPrescribedStageMap p hp i)
  naturality {i j} h := by
    apply Spec.map_injective
    simp only [Spec.map_comp, Spec.map_preimage]
    change awayOriginalRationalPrescribedStageMap p hp j ≫
        Spec.map (CommRingCat.ofHom (originalPrescribedDrinfeldTransition
          (basePrime p hp).localRing (show i.val ≤ j.val from leOfHom h) i.property
          (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property)
          (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing j.val j.property)).toRingHom) =
      Spec.map (CommRingCat.ofHom (originalPrescribedDrinfeldTransition ℚ
          (show (originalIndexToRational (basePrime p hp).localRing i).val ≤
            (originalIndexToRational (basePrime p hp).localRing j).val from leOfHom h)
          (originalIndexToRational (basePrime p hp).localRing i).property
          (originalPrescribedDrinfeldAlgebra ℚ
            (originalIndexToRational (basePrime p hp).localRing i).val
            (originalIndexToRational (basePrime p hp).localRing i).property)
          (originalPrescribedDrinfeldAlgebra ℚ
            (originalIndexToRational (basePrime p hp).localRing j).val
            (originalIndexToRational (basePrime p hp).localRing j).property)).toRingHom) ≫
        awayOriginalRationalPrescribedStageMap p hp i
    rw [originalPrescribedDrinfeldTransition_spec, originalPrescribedDrinfeldTransition_spec]
    exact originalPrescribedCoefficientStageMap_transition (basePrime p hp).localRing ℚ
      (show i.val ≤ j.val from leOfHom h)
      (show (originalIndexToRational (basePrime p hp).localRing i).val ≤
        (originalIndexToRational (basePrime p hp).localRing j).val from leOfHom h)
      i.property (originalIndexToRational (basePrime p hp).localRing i).property
      (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property)
      (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing j.val j.property)
      (originalPrescribedDrinfeldAlgebra ℚ
        (originalIndexToRational (basePrime p hp).localRing i).val
        (originalIndexToRational (basePrime p hp).localRing i).property)
      (originalPrescribedDrinfeldAlgebra ℚ
        (originalIndexToRational (basePrime p hp).localRing j).val
        (originalIndexToRational (basePrime p hp).localRing j).property) rfl rfl

@[simp] theorem awayOriginalRationalPrescribedDiagramMap_spec
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing) :
    Spec.map ((awayOriginalRationalPrescribedDiagramMap p hp).app i) =
      awayOriginalRationalPrescribedStageMap p hp i := Spec.map_preimage _

/-- Reindex the same genuine map by independently specified numerical levels. -/
def awayIndependentRationalDiagramMap (hp5 : 5 ≤ p) :
    awayOriginalNumericalIndexFunctor p hp hp5 ⋙
      originalPrescribedDrinfeldRingDiagram (basePrime p hp).localRing ⟶
    awayIndependentRationalRingDiagram p := by
  simpa only [awayRationalDiagram_reindex] using!
    Functor.whiskerLeft (awayOriginalNumericalIndexFunctor p hp hp5)
      (awayOriginalRationalPrescribedDiagramMap p hp)
end VasiuICM
#print axioms VasiuICM.awayOriginalRationalPrescribedDiagramMap
#print axioms VasiuICM.awayOriginalRationalPrescribedDiagramMap_spec
#print axioms VasiuICM.awayIndependentRationalDiagramMap
