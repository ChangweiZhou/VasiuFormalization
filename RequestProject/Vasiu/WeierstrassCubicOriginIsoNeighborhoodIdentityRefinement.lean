import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodIdentityRefinementConversions
import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodFunctorTransportEndpoints

/-! # Evaluation of translation refinement at the actual identity

The square relating the two identity evaluations is proved from the original
group section. Pulling back the accepted translation comparison through this
square supplies compatible comparisons before endpoint normalization.
-/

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

/-- Concrete pullback transport with the differential arrows kept abstract. -/
theorem evaluated_translation_refinement_of_compatible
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
    (Scheme.Modules.pullback (LG.identityEvaluation (B := C))).map
        f' ≫
      (LG.evaluatedTranslationTargetRefinementIso (B := B) (C := C)).hom =
    (LG.evaluatedTranslationSourceRefinementIso (C := C) a).hom ≫
      (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap B C)))).map
          ((Scheme.Modules.pullback (LG.identityEvaluation (B := B))).map
            f) := by
  have h := VasiuICM.CategoricalRefinement.evaluated_transport_composite_iso_endpoints
    (Scheme.Modules.pullback
      (translationRefinement (g := g) (B := B) (C := C)))
    (Scheme.Modules.pullback (LG.identityEvaluation (B := C)))
    (Scheme.Modules.pullback (LG.identityEvaluation (B := B)))
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap B C))))
    (LG.identityEvaluationRefinementIso (B := B) (C := C))
    ((Scheme.Modules.pullbackComp
      (translationRefinement (g := g) (B := B) (C := C))
      (LG.translatedProjection a)).app g.kaehler)
    ((Scheme.Modules.pullbackCongr
      (LG.translationRefinement_translatedProjection (C := C) a)).app g.kaehler)
    ((Scheme.Modules.pullbackComp
      (translationRefinement (g := g) (B := B) (C := C))
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))).app g.kaehler)
    ((Scheme.Modules.pullbackCongr
      (translationRefinement_fst (g := g) (B := B) (C := C))).app g.kaehler)
    (LG.evaluatedTranslationSourceRefinementIso (C := C) a)
    (LG.evaluatedTranslationTargetRefinementIso (B := B) (C := C))
    (LG.evaluatedTranslationSourceRefinementIso_eq_composite (C := C) a)
    (LG.evaluatedTranslationTargetRefinementIso_eq_composite (B := B) (C := C))
    f f' (LG.translation_refinement_compatibility_app (C := C) a f f' hf)
  exact h

/-- The original translation comparison remains compatible after evaluation
at the original identity. All refinement isomorphisms are constructed above. -/
theorem evaluated_translationDifferentialIso_refinement
    [SmoothOfRelativeDimension 1 g] :
    (Scheme.Modules.pullback (LG.identityEvaluation (B := C))).map
        (LG.translationDifferentialIso (refinedTranslationPoint (C := C) a)).hom ≫
      (LG.evaluatedTranslationTargetRefinementIso (B := B) (C := C)).hom =
    (LG.evaluatedTranslationSourceRefinementIso (C := C) a).hom ≫
      (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap B C)))).map
          ((Scheme.Modules.pullback (LG.identityEvaluation (B := B))).map
            (LG.translationDifferentialIso a).hom) :=
  LG.evaluated_translation_refinement_of_compatible a
    (LG.translationDifferentialIso a).hom
    (LG.translationDifferentialIso (refinedTranslationPoint (C := C) a)).hom
    (LG.translationDifferentialIso_refinement (C := C) a)

end GoodReductionJacobian.RelativeGroupLaw

#print axioms GoodReductionJacobian.RelativeGroupLaw.evaluated_translationDifferentialIso_refinement
