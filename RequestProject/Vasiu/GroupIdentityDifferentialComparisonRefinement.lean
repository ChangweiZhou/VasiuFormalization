import RequestProject.Vasiu.GroupIdentityDifferentialNormalForm
import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodIdentityRefinement
import RequestProject.Vasiu.GroupDifferentialNormalizedDiagram

/-! Refinement of the actual identity differential comparison. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw
open Scheme.Modules VasiuICM.ModulePullbackCoherence

variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g) [SmoothOfRelativeDimension 1 g]

theorem identityDifferentialComparisonIso_refinement
    (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g) :
    (pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap B C))) a.1).hom.app
        g.kaehler ≫
      (LG.identityDifferentialComparisonIso (refinedTranslationPoint (C := C) a)).hom =
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap B C)))).map
        (LG.identityDifferentialComparisonIso a).hom ≫
      (endpoint (Spec.map (CommRingCat.ofHom (algebraMap B C)))
        (Spec.map (CommRingCat.ofHom (algebraMap R B)))
        (Spec.map (CommRingCat.ofHom (algebraMap R C)))
        AnthropicKaehlerComparison.specMap_algebraMap_comp LG.identityDifferentials).hom := by
  have hs := congrArg Iso.hom (LG.identitySourceEndpointIso_refinement (C := C) a)
  have ht := congrArg Iso.hom
    (LG.identityTargetEndpointIso_refinement (B := B) (C := C))
  simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom] at hs ht
  have hn := VasiuICM.normalized_hom_commutes
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap B C))))
    ((pullback (LG.identityEvaluation (B := B))).map (LG.translationDifferentialIso a).hom)
    ((pullback (LG.identityEvaluation (B := C))).map
      (LG.translationDifferentialIso (refinedTranslationPoint (C := C) a)).hom)
    (LG.evaluatedTranslationSourceRefinementIso (C := C) a)
    (LG.evaluatedTranslationTargetRefinementIso (B := B) (C := C))
    (LG.identitySourceEndpointIso a) (LG.identityTargetEndpointIso (B := B))
    (LG.identitySourceEndpointIso (refinedTranslationPoint (C := C) a))
    (LG.identityTargetEndpointIso (B := C))
    ((pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap B C))) a.1).app g.kaehler)
    (endpoint (Spec.map (CommRingCat.ofHom (algebraMap B C)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (Spec.map (CommRingCat.ofHom (algebraMap R C)))
      AnthropicKaehlerComparison.specMap_algebraMap_comp LG.identityDifferentials)
    (LG.evaluated_translationDifferentialIso_refinement (C := C) a) hs ht
  simpa only [identityDifferentialComparisonIso_normalForm, Iso.app_hom,
    Category.assoc] using hn


end GoodReductionJacobian.RelativeGroupLaw

#print axioms GoodReductionJacobian.RelativeGroupLaw.identityDifferentialComparisonIso_refinement
