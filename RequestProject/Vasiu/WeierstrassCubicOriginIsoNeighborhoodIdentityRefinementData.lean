import RequestProject.Reuse.AnthropicIdentityDifferentialComparison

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

theorem identityEvaluation_refinement :
    LG.identityEvaluation (B := C) ≫
        translationRefinement (g := g) (B := B) (C := C) =
      Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫
        LG.identityEvaluation (B := B) := by
  apply pullback.hom_ext
  · rw [Category.assoc, translationRefinement_fst,
      Category.assoc, identityEvaluation_fst, identityEvaluation_fst,
      one_eq_base_comp_identitySection, one_eq_base_comp_identitySection,
      ← Category.assoc, AnthropicKaehlerComparison.specMap_algebraMap_comp]
  · rw [Category.assoc, translationRefinement_snd,
      ← Category.assoc, identityEvaluation_snd, Category.id_comp,
      Category.assoc, identityEvaluation_snd, Category.comp_id]

/-- The canonical pullback comparison of the actual identity square. -/
def identityEvaluationRefinementIso :
    Scheme.Modules.pullback
        (translationRefinement (g := g) (B := B) (C := C)) ⋙
        Scheme.Modules.pullback (LG.identityEvaluation (B := C)) ≅
      Scheme.Modules.pullback (LG.identityEvaluation (B := B)) ⋙
        Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap B C))) :=
  Scheme.Modules.pullbackComp _ _ ≪≫
    Scheme.Modules.pullbackCongr (LG.identityEvaluation_refinement (B := B) (C := C)) ≪≫
    (Scheme.Modules.pullbackComp _ _).symm

variable (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g)

/-- Refinement of the source of the untranslated comparison. -/
def translationSourceRefinementIso :
    (Scheme.Modules.pullback
      (translationRefinement (g := g) (B := B) (C := C))).obj
        ((Scheme.Modules.pullback (LG.translatedProjection a)).obj g.kaehler) ≅
      (Scheme.Modules.pullback
        (LG.translatedProjection (refinedTranslationPoint (C := C) a))).obj g.kaehler :=
  (Scheme.Modules.pullbackComp _ _).app g.kaehler ≪≫
    (Scheme.Modules.pullbackCongr
      (LG.translationRefinement_translatedProjection (C := C) a)).app g.kaehler

/-- Refinement of the target of the untranslated comparison. -/
def translationTargetRefinementIso (_LG : RelativeGroupLaw R g) :
    (Scheme.Modules.pullback
      (translationRefinement (g := g) (B := B) (C := C))).obj
        ((Scheme.Modules.pullback
          (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))).obj
            g.kaehler) ≅
      (Scheme.Modules.pullback
        (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R C))))).obj
          g.kaehler :=
  (Scheme.Modules.pullbackComp _ _).app g.kaehler ≪≫
    (Scheme.Modules.pullbackCongr
      (translationRefinement_fst (g := g) (B := B) (C := C))).app g.kaehler

/-- The evaluated source is transported through the genuine identity square. -/
def evaluatedTranslationSourceRefinementIso :
    (Scheme.Modules.pullback (LG.identityEvaluation (B := C))).obj
      ((Scheme.Modules.pullback
        (LG.translatedProjection (refinedTranslationPoint (C := C) a))).obj
          g.kaehler) ≅
    (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap B C)))).obj
        ((Scheme.Modules.pullback (LG.identityEvaluation (B := B))).obj
          ((Scheme.Modules.pullback (LG.translatedProjection a)).obj g.kaehler)) :=
  (Scheme.Modules.pullback (LG.identityEvaluation (B := C))).mapIso
      (LG.translationSourceRefinementIso (C := C) a).symm ≪≫
    (LG.identityEvaluationRefinementIso (B := B) (C := C)).app _

/-- The evaluated target is transported through the same identity square. -/
def evaluatedTranslationTargetRefinementIso :
    (Scheme.Modules.pullback (LG.identityEvaluation (B := C))).obj
      ((Scheme.Modules.pullback
        (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R C))))).obj
          g.kaehler) ≅
    (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap B C)))).obj
        ((Scheme.Modules.pullback (LG.identityEvaluation (B := B))).obj
          ((Scheme.Modules.pullback
            (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))).obj
              g.kaehler)) :=
  (Scheme.Modules.pullback (LG.identityEvaluation (B := C))).mapIso
      (LG.translationTargetRefinementIso (B := B) (C := C)).symm ≪≫
    (LG.identityEvaluationRefinementIso (B := B) (C := C)).app _

end GoodReductionJacobian.RelativeGroupLaw

#print axioms GoodReductionJacobian.RelativeGroupLaw.identityEvaluation_refinement
