import RequestProject.Vasiu.GroupIdentityDifferentialEndpointData

/-! Explicit presentation conversions for the identity-evaluated refinement isomorphisms. -/

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace VasiuICM.ModulePullbackCoherence

universe u₁ u₂ v₁ v₂

/-- Evaluate a natural-isomorphism composite while its factors are abstract. -/
theorem natIso_threefold_app
    {D : Type u₁} [Category.{v₁} D]
    {E : Type u₂} [Category.{v₂} E]
    {A B C D' : D ⥤ E}
    (P : A ≅ B) (Q : B ≅ C) (S : D' ≅ C) (M : D) :
    (P ≪≫ Q ≪≫ S.symm).app M = P.app M ≪≫ Q.app M ≪≫ (S.app M).symm := by
  apply Iso.ext
  simp only [Iso.app_hom, Iso.trans_hom, NatTrans.comp_app,
    Iso.symm_hom, Iso.app_inv]

end VasiuICM.ModulePullbackCoherence

namespace GoodReductionJacobian.RelativeGroupLaw
open Scheme.Modules VasiuICM.ModulePullbackCoherence

variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g)

theorem identityEvaluationRefinementIso_presentation
    (M : (CategoryTheory.Limits.pullback g
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))).Modules) :
    (LG.identityEvaluationRefinementIso (B := B) (C := C)).app M =
      square (LG.identityEvaluation (B := C))
        (translationRefinement (g := g) (B := B) (C := C))
        (Spec.map (CommRingCat.ofHom (algebraMap B C)))
        (LG.identityEvaluation (B := B))
        (LG.identityEvaluation_refinement (B := B) (C := C)) M := by
  exact natIso_threefold_app
    (pullbackComp (LG.identityEvaluation (B := C))
      (translationRefinement (g := g) (B := B) (C := C)))
    (pullbackCongr (LG.identityEvaluation_refinement (B := B) (C := C)))
    (pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap B C)))
      (LG.identityEvaluation (B := B))) M

theorem translationSourceRefinementIso_presentation
    (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g) :
    LG.translationSourceRefinementIso (C := C) a =
      endpoint (translationRefinement (g := g) (B := B) (C := C))
        (LG.translatedProjection a)
        (LG.translatedProjection (refinedTranslationPoint (C := C) a))
        (LG.translationRefinement_translatedProjection (C := C) a) g.kaehler := by
  apply Iso.ext
  rfl

theorem translationTargetRefinementIso_presentation :
    LG.translationTargetRefinementIso (B := B) (C := C) =
      endpoint (translationRefinement (g := g) (B := B) (C := C))
        (CategoryTheory.Limits.pullback.fst g
          (Spec.map (CommRingCat.ofHom (algebraMap R B))))
        (CategoryTheory.Limits.pullback.fst g
          (Spec.map (CommRingCat.ofHom (algebraMap R C))))
        (translationRefinement_fst (g := g) (B := B) (C := C)) g.kaehler := by
  apply Iso.ext
  rfl

theorem identitySourceTransport_presentation
    (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g) :
    LG.evaluatedTranslationSourceRefinementIso (C := C) a =
      ((pullback (LG.identityEvaluation (B := C))).mapIso
        (endpoint (translationRefinement (g := g) (B := B) (C := C))
          (LG.translatedProjection a)
          (LG.translatedProjection (refinedTranslationPoint (C := C) a))
          (LG.translationRefinement_translatedProjection (C := C) a) g.kaehler)).symm ≪≫
      square (LG.identityEvaluation (B := C))
        (translationRefinement (g := g) (B := B) (C := C))
        (Spec.map (CommRingCat.ofHom (algebraMap B C)))
        (LG.identityEvaluation (B := B))
        (LG.identityEvaluation_refinement (B := B) (C := C))
        ((pullback (LG.translatedProjection a)).obj g.kaehler) := by
  unfold evaluatedTranslationSourceRefinementIso
  rw [LG.translationSourceRefinementIso_presentation (C := C) a,
    Functor.mapIso_symm,
    LG.identityEvaluationRefinementIso_presentation (B := B) (C := C)]

theorem identityTargetTransport_presentation :
    LG.evaluatedTranslationTargetRefinementIso (B := B) (C := C) =
      ((pullback (LG.identityEvaluation (B := C))).mapIso
        (endpoint (translationRefinement (g := g) (B := B) (C := C))
          (CategoryTheory.Limits.pullback.fst g
            (Spec.map (CommRingCat.ofHom (algebraMap R B))))
          (CategoryTheory.Limits.pullback.fst g
            (Spec.map (CommRingCat.ofHom (algebraMap R C))))
          (translationRefinement_fst (g := g) (B := B) (C := C)) g.kaehler)).symm ≪≫
      square (LG.identityEvaluation (B := C))
        (translationRefinement (g := g) (B := B) (C := C))
        (Spec.map (CommRingCat.ofHom (algebraMap B C)))
        (LG.identityEvaluation (B := B))
        (LG.identityEvaluation_refinement (B := B) (C := C))
        ((pullback (CategoryTheory.Limits.pullback.fst g
          (Spec.map (CommRingCat.ofHom (algebraMap R B))))).obj g.kaehler) := by
  unfold evaluatedTranslationTargetRefinementIso
  rw [LG.translationTargetRefinementIso_presentation (B := B) (C := C),
    Functor.mapIso_symm,
    LG.identityEvaluationRefinementIso_presentation (B := B) (C := C)]


end GoodReductionJacobian.RelativeGroupLaw

#print axioms GoodReductionJacobian.RelativeGroupLaw.identitySourceTransport_presentation

#print axioms GoodReductionJacobian.RelativeGroupLaw.identityTargetTransport_presentation
