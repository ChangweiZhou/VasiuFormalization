import RequestProject.Vasiu.GroupDifferentialPostcomposition
import RequestProject.Vasiu.GroupIdentityDifferentialPullbackTargetRefinement
import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodIdentityAffineCharts

/-! Explicit hom presentations for the fixed-carrier target correction. -/

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw
open Scheme.Modules VasiuICM.ModulePullbackCoherence

variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g) [SmoothOfRelativeDimension 1 g]

theorem identityPullbackComparisonIso_hom_presented
    (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g) :
    (LG.identityPullbackComparisonIso a).hom =
      (LG.identityDifferentialComparisonIso a).hom ≫
        (endpoint a.1 g (Spec.map (CommRingCat.ofHom (algebraMap R B)))
          a.2 LG.identityDifferentials).inv := by
  exact VasiuICM.CategoricalRefinement.postcompose_symm_components_hom
    (pullbackComp a.1 g) (pullbackCongr a.2) LG.identityDifferentials
    (LG.identityDifferentialComparisonIso a)

theorem identityPullbackTarget_refinement_hom
    (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g) :
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap B C)))).map
        (endpoint a.1 g (Spec.map (CommRingCat.ofHom (algebraMap R B)))
          a.2 LG.identityDifferentials).inv ≫
      (pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap B C))) a.1).hom.app
        ((pullback g).obj LG.identityDifferentials) =
    (endpoint (Spec.map (CommRingCat.ofHom (algebraMap B C)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (Spec.map (CommRingCat.ofHom (algebraMap R C)))
      AnthropicKaehlerComparison.specMap_algebraMap_comp LG.identityDifferentials).hom ≫
      (endpoint (refinedTranslationPoint (C := C) a).1 g
        (Spec.map (CommRingCat.ofHom (algebraMap R C)))
        (refinedTranslationPoint (C := C) a).2 LG.identityDifferentials).inv := by
  simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom] using!
    congrArg Iso.hom (LG.identityPullbackTarget_refinement (C := C) a)

end GoodReductionJacobian.RelativeGroupLaw

#print axioms GoodReductionJacobian.RelativeGroupLaw.identityPullbackComparisonIso_hom_presented
#print axioms GoodReductionJacobian.RelativeGroupLaw.identityPullbackTarget_refinement_hom
