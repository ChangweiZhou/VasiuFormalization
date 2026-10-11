import RequestProject.Vasiu.GroupIdentityDifferentialEndpointPresentations

/-! Refinement of the source endpoint at the actual identity. -/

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

theorem identitySourceEndpointIso_refinement
    (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g) :
    LG.evaluatedTranslationSourceRefinementIso (C := C) a ≪≫
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap B C)))).mapIso
        (LG.identitySourceEndpointIso a) ≪≫
      (pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap B C)))
        a.1).app g.kaehler =
    LG.identitySourceEndpointIso (refinedTranslationPoint (C := C) a) := by
  exact square_endpoint_transport_presented
    (LG.identityEvaluation (B := C))
    (translationRefinement (g := g) (B := B) (C := C))
    (Spec.map (CommRingCat.ofHom (algebraMap B C)))
    (LG.identityEvaluation (B := B))
    (LG.translatedProjection a)
    (LG.translatedProjection (refinedTranslationPoint (C := C) a))
    a.1 (refinedTranslationPoint (C := C) a).1
    (LG.identityEvaluation_refinement (B := B) (C := C))
    (LG.translationRefinement_translatedProjection (C := C) a)
    (LG.identityEvaluation_translatedProjection a)
    (LG.identityEvaluation_translatedProjection (refinedTranslationPoint (C := C) a))
    rfl g.kaehler
    (LG.evaluatedTranslationSourceRefinementIso (C := C) a)
    (LG.identitySourceEndpointIso a)
    ((pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap B C))) a.1).app g.kaehler)
    (LG.identitySourceEndpointIso (refinedTranslationPoint (C := C) a))
    (LG.identitySourceTransport_presentation (C := C) a) rfl
    (endpoint_comp (Spec.map (CommRingCat.ofHom (algebraMap B C))) a.1 g.kaehler).symm
    rfl


end GoodReductionJacobian.RelativeGroupLaw

#print axioms GoodReductionJacobian.RelativeGroupLaw.identitySourceEndpointIso_refinement
