import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodIdentityRefinementData
import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodFunctorComponentCompatibility

/-! Isolated component and endpoint conversions for identity refinement. -/

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g)

variable (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g)

theorem evaluatedTranslationSourceRefinementIso_eq_composite :
    LG.evaluatedTranslationSourceRefinementIso (C := C) a =
      (Scheme.Modules.pullback (LG.identityEvaluation (B := C))).mapIso
        (((Scheme.Modules.pullbackComp
          (translationRefinement (g := g) (B := B) (C := C))
          (LG.translatedProjection a)).app g.kaehler) ≪≫
          ((Scheme.Modules.pullbackCongr
            (LG.translationRefinement_translatedProjection (C := C) a)).app g.kaehler)).symm ≪≫
        (LG.identityEvaluationRefinementIso (B := B) (C := C)).app
          ((Scheme.Modules.pullback (LG.translatedProjection a)).obj g.kaehler) := rfl

theorem evaluatedTranslationTargetRefinementIso_eq_composite :
    LG.evaluatedTranslationTargetRefinementIso (B := B) (C := C) =
      (Scheme.Modules.pullback (LG.identityEvaluation (B := C))).mapIso
        (((Scheme.Modules.pullbackComp
          (translationRefinement (g := g) (B := B) (C := C))
          (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))).app
            g.kaehler) ≪≫
          ((Scheme.Modules.pullbackCongr
            (translationRefinement_fst (g := g) (B := B) (C := C))).app g.kaehler)).symm ≪≫
        (LG.identityEvaluationRefinementIso (B := B) (C := C)).app
          ((Scheme.Modules.pullback
            (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))).obj
              g.kaehler) := rfl

/-- Component notation is converted before evaluation transport is applied. -/
theorem translation_refinement_compatibility_app
    (f : (Scheme.Modules.pullback (LG.translatedProjection a)).obj g.kaehler ⟶
      (Scheme.Modules.pullback
        (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))).obj g.kaehler)
    (f' : (Scheme.Modules.pullback
        (LG.translatedProjection (refinedTranslationPoint (C := C) a))).obj g.kaehler ⟶
      (Scheme.Modules.pullback
        (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R C))))).obj g.kaehler)
    (hf : (Scheme.Modules.pullbackComp
        (translationRefinement (g := g) (B := B) (C := C))
        (LG.translatedProjection a)).hom.app g.kaehler ≫
      (Scheme.Modules.pullbackCongr
        (LG.translationRefinement_translatedProjection (C := C) a)).hom.app g.kaehler ≫ f' =
      (Scheme.Modules.pullback
        (translationRefinement (g := g) (B := B) (C := C))).map f ≫
      (Scheme.Modules.pullbackComp
        (translationRefinement (g := g) (B := B) (C := C))
        (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))).hom.app g.kaehler ≫
      (Scheme.Modules.pullbackCongr
        (translationRefinement_fst (g := g) (B := B) (C := C))).hom.app g.kaehler) :
    ((Scheme.Modules.pullbackComp
        (translationRefinement (g := g) (B := B) (C := C))
        (LG.translatedProjection a)).app g.kaehler).hom ≫
      ((Scheme.Modules.pullbackCongr
        (LG.translationRefinement_translatedProjection (C := C) a)).app g.kaehler).hom ≫ f' =
      (Scheme.Modules.pullback
        (translationRefinement (g := g) (B := B) (C := C))).map f ≫
      ((Scheme.Modules.pullbackComp
        (translationRefinement (g := g) (B := B) (C := C))
        (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))).app g.kaehler).hom ≫
      ((Scheme.Modules.pullbackCongr
        (translationRefinement_fst (g := g) (B := B) (C := C))).app g.kaehler).hom := by
  exact VasiuICM.CategoricalRefinement.iso_app_compatibility
    (Scheme.Modules.pullbackComp
      (translationRefinement (g := g) (B := B) (C := C))
      (LG.translatedProjection a))
    (Scheme.Modules.pullbackCongr
      (LG.translationRefinement_translatedProjection (C := C) a))
    (Scheme.Modules.pullbackComp
      (translationRefinement (g := g) (B := B) (C := C))
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B)))))
    (Scheme.Modules.pullbackCongr
      (translationRefinement_fst (g := g) (B := B) (C := C)))
    g.kaehler
    ((Scheme.Modules.pullback
      (translationRefinement (g := g) (B := B) (C := C))).map f)
    f' hf

end GoodReductionJacobian.RelativeGroupLaw

#print axioms GoodReductionJacobian.RelativeGroupLaw.evaluatedTranslationSourceRefinementIso_eq_composite
#print axioms GoodReductionJacobian.RelativeGroupLaw.evaluatedTranslationTargetRefinementIso_eq_composite
#print axioms GoodReductionJacobian.RelativeGroupLaw.translation_refinement_compatibility_app
