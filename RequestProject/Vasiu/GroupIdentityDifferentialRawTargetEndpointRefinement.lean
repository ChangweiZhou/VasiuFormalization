import RequestProject.Vasiu.GroupIdentityDifferentialEndpointPresentations

/-! Refinement of the target endpoint before identity-fibre normalization. -/

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw
open Scheme.Modules VasiuICM.ModulePullbackCoherence

variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g)

theorem identityRawTargetEndpointIso_refinement :
    LG.evaluatedTranslationTargetRefinementIso (B := B) (C := C) ≪≫
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap B C)))).mapIso
        (LG.identityRawTargetEndpointIso (B := B)) ≪≫
      endpoint (Spec.map (CommRingCat.ofHom (algebraMap B C)))
        (Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ LG.identitySection)
        (Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ LG.identitySection)
        (by rw [← Category.assoc, AnthropicKaehlerComparison.specMap_algebraMap_comp])
        g.kaehler =
    LG.identityRawTargetEndpointIso (B := C) := by
  exact square_endpoint_transport_presented
    (LG.identityEvaluation (B := C))
    (translationRefinement (g := g) (B := B) (C := C))
    (Spec.map (CommRingCat.ofHom (algebraMap B C)))
    (LG.identityEvaluation (B := B))
    (CategoryTheory.Limits.pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (CategoryTheory.Limits.pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R C))))
    (Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ LG.identitySection)
    (Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ LG.identitySection)
    (LG.identityEvaluation_refinement (B := B) (C := C))
    (translationRefinement_fst (g := g) (B := B) (C := C))
    (LG.identityEvaluation_fst_eq (B := B))
    (LG.identityEvaluation_fst_eq (B := C))
    (by rw [← Category.assoc, AnthropicKaehlerComparison.specMap_algebraMap_comp])
    g.kaehler
    (LG.evaluatedTranslationTargetRefinementIso (B := B) (C := C))
    (LG.identityRawTargetEndpointIso (B := B))
    (endpoint (Spec.map (CommRingCat.ofHom (algebraMap B C)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ LG.identitySection)
      (Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ LG.identitySection)
      (by rw [← Category.assoc, AnthropicKaehlerComparison.specMap_algebraMap_comp]) g.kaehler)
    (LG.identityRawTargetEndpointIso (B := C))
    (LG.identityTargetTransport_presentation (B := B) (C := C)) rfl rfl rfl


end GoodReductionJacobian.RelativeGroupLaw

#print axioms GoodReductionJacobian.RelativeGroupLaw.identityRawTargetEndpointIso_refinement
