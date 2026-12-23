import RequestProject.Vasiu.AwayOriginalRationalPrescribedDiagramMap
import RequestProject.Vasiu.AwayRationalPrescribedOverLimit
import RequestProject.Vasiu.OriginalPrescribedCoefficientCartesianIso
import Mathlib.CategoryTheory.Comma.Over.Pullback

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree StandardModularLevelThreeGenericScheme
variable (p : ℕ) (hp : p.Prime)
attribute [local instance] originalLocalRatAlgebra

/-- Scheme-oriented readback of the checked coordinate-ring natural transformation. -/
theorem awayOriginalRationalStageMap_scheme_naturality
    {i j : (ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)ᵒᵖ} (f : i ⟶ j) :
    (awayRationalPrescribedSchemeDiagram p hp).map f ≫
      awayOriginalRationalPrescribedStageMap p hp j.unop =
    awayOriginalRationalPrescribedStageMap p hp i.unop ≫
      (originalPrescribedDrinfeldDiagram (basePrime p hp).localRing).map f := by
  have h := congrArg Spec.map ((awayOriginalRationalPrescribedDiagramMap p hp).naturality f.unop)
  simpa only [Spec.map_comp, awayOriginalRationalPrescribedDiagramMap_spec,
    awayRationalPrescribedSchemeDiagram, originalPrescribedDrinfeldDiagram,
    Functor.comp_map, Functor.op_map] using! h.symm

/-- Every component is the produced original/rational cartesian iso, over the
same rational coefficient scheme. Naturality is the actual transition theorem. -/
def awayOriginalRationalStageOverNatIso :
    awayRationalPrescribedOverDiagram p hp ≅
      originalPrescribedDrinfeldOverDiagram (basePrime p hp).localRing ⋙
        Over.pullback (Spec.map (CommRingCat.ofHom (coordMap (basePrime p hp).localRing ℚ))) :=
  NatIso.ofComponents
    (fun i => Over.isoMk (awayOriginalRationalPrescribedCartesianIso p hp i.unop)
      (originalPrescribedCoefficientCartesianIso_snd (basePrime p hp).localRing ℚ
        (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.unop.val i.unop.property)
        (originalPrescribedDrinfeldAlgebra ℚ
          (originalIndexToRational (basePrime p hp).localRing i.unop).val
          (originalIndexToRational (basePrime p hp).localRing i.unop).property) rfl))
    (by
      intro i j f
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · simp only [Functor.comp_map, Over.pullback_map_left, Over.comp_left, awayRationalPrescribedOverDiagram,
          originalPrescribedDrinfeldOverDiagram, Over.lift, Over.mk_hom, Over.homMk_left,
          originalPrescribedDrinfeldCoefficientTransformation,
          Over.isoMk_hom_left, Category.assoc, pullback.lift_fst,
          awayOriginalRationalPrescribedCartesianIso, originalPrescribedCoefficientCartesianIso_fst, originalPrescribedCoefficientCartesianIso_fst_assoc]
        exact awayOriginalRationalStageMap_scheme_naturality p hp f
      · simp only [Functor.comp_map, Over.pullback_map_left, Over.comp_left, awayRationalPrescribedOverDiagram,
          originalPrescribedDrinfeldOverDiagram, Over.lift, Over.mk_hom, Over.homMk_left,
          originalPrescribedDrinfeldCoefficientTransformation,
          Over.isoMk_hom_left, Category.assoc, pullback.lift_snd,
          awayOriginalRationalPrescribedCartesianIso, originalPrescribedCoefficientCartesianIso_snd]
        exact Over.w ((awayRationalPrescribedOverDiagram p hp).map f))

@[simp] theorem awayOriginalRationalStageOverNatIso_hom_left
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing) :
    ((awayOriginalRationalStageOverNatIso p hp).hom.app (op i)).left =
      (awayOriginalRationalPrescribedCartesianIso p hp i).hom := rfl
end VasiuICM
#print axioms VasiuICM.awayOriginalRationalStageOverNatIso
#print axioms VasiuICM.awayOriginalRationalStageOverNatIso_hom_left
