import RequestProject.Vasiu.AwayRationalPrescribedDrinfeldDiagram
import RequestProject.Vasiu.OriginalPrescribedDrinfeldOverLimit

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime)

def awayRationalPrescribedSchemeDiagram :
    (ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)ᵒᵖ ⥤ Scheme :=
  (awayRationalPrescribedRingDiagram p hp).op ⋙ Scheme.Spec

def awayRationalPrescribedLimitCone : Cone (awayRationalPrescribedSchemeDiagram p hp) :=
  Scheme.Spec.mapCone (colimit.cocone (awayRationalPrescribedRingDiagram p hp)).op

def awayRationalPrescribedLimitCone_isLimit : IsLimit (awayRationalPrescribedLimitCone p hp) :=
  isLimitOfPreserves Scheme.Spec (colimit.isColimit (awayRationalPrescribedRingDiagram p hp)).op

def awayRationalPrescribedLimitProjection (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing) :
    awayRationalPrescribedLimitScheme p hp ⟶ Spec (.of (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing i).val (originalIndexToRational (basePrime p hp).localRing i).property).carrier) :=
  Spec.map (colimit.ι (awayRationalPrescribedRingDiagram p hp) i)

 theorem awayRationalPrescribedLimitProjection_compat
    {i j : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing} (h : i ≤ j) :
    awayRationalPrescribedLimitProjection p hp j ≫
      originalPrescribedDrinfeldTransitionMap ℚ
        (show (originalIndexToRational (basePrime p hp).localRing i).val ≤ (originalIndexToRational (basePrime p hp).localRing j).val from h) (originalIndexToRational (basePrime p hp).localRing i).property (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing i).val (originalIndexToRational (basePrime p hp).localRing i).property) (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing j).val (originalIndexToRational (basePrime p hp).localRing j).property) =
      awayRationalPrescribedLimitProjection p hp i := by
  have hh := (awayRationalPrescribedLimitCone p hp).w (homOfLE h).op
  change awayRationalPrescribedLimitProjection p hp j ≫
    Spec.map (CommRingCat.ofHom (originalPrescribedDrinfeldTransition ℚ
      (show (originalIndexToRational (basePrime p hp).localRing i).val ≤ (originalIndexToRational (basePrime p hp).localRing j).val from h)
      (originalIndexToRational (basePrime p hp).localRing i).property
      (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing i).val (originalIndexToRational (basePrime p hp).localRing i).property)
      (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing j).val (originalIndexToRational (basePrime p hp).localRing j).property)).toRingHom) =
    awayRationalPrescribedLimitProjection p hp i at hh
  rwa [originalPrescribedDrinfeldTransition_spec] at hh

def awayRationalPrescribedLimitBase :
    awayRationalPrescribedLimitScheme p hp ⟶ Spec (.of (CoordinateRing ℚ)) :=
  awayRationalPrescribedLimitProjection p hp (originalUnitDrinfeldLevelThree (basePrime p hp).localRing) ≫ (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)).val (originalIndexToRational (basePrime p hp).localRing (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)).property).baseMap

 theorem awayRationalPrescribedLimitProjection_over (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing) :
    awayRationalPrescribedLimitProjection p hp i ≫ (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing i).val (originalIndexToRational (basePrime p hp).localRing i).property).baseMap =
      awayRationalPrescribedLimitBase p hp := by
  have hi : (originalUnitDrinfeldLevelThree (basePrime p hp).localRing) ≤ i := i.property
  rw [← originalPrescribedDrinfeldTransitionMap_over ℚ
    (show (originalIndexToRational (basePrime p hp).localRing (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)).val ≤ (originalIndexToRational (basePrime p hp).localRing i).val from hi) (originalIndexToRational (basePrime p hp).localRing (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)).property (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)).val (originalIndexToRational (basePrime p hp).localRing (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)).property) (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing i).val (originalIndexToRational (basePrime p hp).localRing i).property),
    ← Category.assoc, awayRationalPrescribedLimitProjection_compat p hp hi]
  rfl

def awayRationalPrescribedCoefficientTransformation :
    awayRationalPrescribedSchemeDiagram p hp ⟶
      (Functor.const (ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)ᵒᵖ).obj
        (Spec (.of (CoordinateRing ℚ))) where
  app i := (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing i.unop).val (originalIndexToRational (basePrime p hp).localRing i.unop).property).baseMap
  naturality {i j} f := by
    change Spec.map (CommRingCat.ofHom (originalPrescribedDrinfeldTransition ℚ
      (show (originalIndexToRational (basePrime p hp).localRing j.unop).val ≤ (originalIndexToRational (basePrime p hp).localRing i.unop).val from leOfHom f.unop)
      (originalIndexToRational (basePrime p hp).localRing j.unop).property (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing j.unop).val (originalIndexToRational (basePrime p hp).localRing j.unop).property) (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing i.unop).val (originalIndexToRational (basePrime p hp).localRing i.unop).property)).toRingHom) ≫ _ = _ ≫ 𝟙 _
    rw [originalPrescribedDrinfeldTransition_spec, originalPrescribedDrinfeldTransitionMap_over, Category.comp_id]

def awayRationalPrescribedOverDiagram :
    (ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)ᵒᵖ ⥤ Over (Spec (.of (CoordinateRing ℚ))) :=
  Over.lift (awayRationalPrescribedSchemeDiagram p hp)
    (awayRationalPrescribedCoefficientTransformation p hp)

def awayRationalPrescribedOverLimitCone : Cone (awayRationalPrescribedOverDiagram p hp) :=
  Over.liftCone (awayRationalPrescribedSchemeDiagram p hp)
    (awayRationalPrescribedCoefficientTransformation p hp)
    (awayRationalPrescribedLimitCone p hp) (awayRationalPrescribedLimitBase p hp)
    (fun i => awayRationalPrescribedLimitProjection_over p hp i.unop)

def awayRationalPrescribedOverLimitCone_isLimit : IsLimit (awayRationalPrescribedOverLimitCone p hp) :=
  Over.isLimitLiftCone (awayRationalPrescribedSchemeDiagram p hp)
    (awayRationalPrescribedCoefficientTransformation p hp)
    (awayRationalPrescribedLimitCone p hp) (awayRationalPrescribedLimitBase p hp)
    (fun i => awayRationalPrescribedLimitProjection_over p hp i.unop)
    (awayRationalPrescribedLimitCone_isLimit p hp)

@[simp] theorem awayRationalPrescribedOverLimitCone_projection
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing) :
    ((awayRationalPrescribedOverLimitCone p hp).π.app (op i)).left =
      awayRationalPrescribedLimitProjection p hp i := rfl
end VasiuICM
#print axioms VasiuICM.awayRationalPrescribedOverLimitCone_isLimit
#print axioms VasiuICM.awayRationalPrescribedLimitProjection_over
