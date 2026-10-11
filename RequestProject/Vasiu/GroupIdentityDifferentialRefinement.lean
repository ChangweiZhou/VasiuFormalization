import RequestProject.Vasiu.GroupIdentityDifferentialComparisonRefinement
import RequestProject.Vasiu.GroupIdentityDifferentialPullbackPresentation

/-! Refinement of the comparison between pullbacks of two fixed module sheaves. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw
open Scheme.Modules VasiuICM.ModulePullbackCoherence

variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g) [SmoothOfRelativeDimension 1 g]

theorem identityPullbackComparisonIso_refinement
    (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g) :
    (pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap B C))) a.1).hom.app
        g.kaehler ≫
      (LG.identityPullbackComparisonIso (refinedTranslationPoint (C := C) a)).hom =
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap B C)))).map
        (LG.identityPullbackComparisonIso a).hom ≫
      (pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap B C))) a.1).hom.app
        ((pullback g).obj LG.identityDifferentials) := by
  exact VasiuICM.CategoricalRefinement.postcompose_compatible_presented
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap B C))))
    (LG.identityDifferentialComparisonIso a).hom
    (LG.identityDifferentialComparisonIso (refinedTranslationPoint (C := C) a)).hom
    (endpoint a.1 g (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      a.2 LG.identityDifferentials).inv
    (endpoint (refinedTranslationPoint (C := C) a).1 g
      (Spec.map (CommRingCat.ofHom (algebraMap R C)))
      (refinedTranslationPoint (C := C) a).2 LG.identityDifferentials).inv
    (LG.identityPullbackComparisonIso a).hom
    (LG.identityPullbackComparisonIso (refinedTranslationPoint (C := C) a)).hom
    ((pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap B C))) a.1).hom.app
      g.kaehler)
    (endpoint (Spec.map (CommRingCat.ofHom (algebraMap B C)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (Spec.map (CommRingCat.ofHom (algebraMap R C)))
      AnthropicKaehlerComparison.specMap_algebraMap_comp LG.identityDifferentials).hom
    ((pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap B C))) a.1).hom.app
      ((pullback g).obj LG.identityDifferentials))
    (LG.identityDifferentialComparisonIso_refinement (C := C) a)
    (LG.identityPullbackTarget_refinement_hom (C := C) a)
    (LG.identityPullbackComparisonIso_hom_presented a)
    (LG.identityPullbackComparisonIso_hom_presented (refinedTranslationPoint (C := C) a))


end GoodReductionJacobian.RelativeGroupLaw

#print axioms GoodReductionJacobian.RelativeGroupLaw.identityPullbackComparisonIso_refinement
