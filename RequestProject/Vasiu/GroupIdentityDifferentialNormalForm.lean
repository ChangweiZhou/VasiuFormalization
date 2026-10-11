import RequestProject.Vasiu.GroupIdentityDifferentialEndpointRefinement

/-! Endpoint normal form of the constructed identity differential comparison. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw
open Scheme.Modules VasiuICM.ModulePullbackCoherence

variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g) [SmoothOfRelativeDimension 1 g]

theorem identityDifferentialComparisonIso_normalForm
    (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g) :
    (LG.identityDifferentialComparisonIso a).hom =
      (LG.identitySourceEndpointIso a).inv ≫
        (pullback (LG.identityEvaluation (B := B))).map
          (LG.translationDifferentialIso a).hom ≫
        (LG.identityTargetEndpointIso (B := B)).hom := by
  rw [LG.identityDifferentialComparisonIso_hom a]
  simp only [identitySourceEndpointIso,
    identityTargetEndpointIso, identityRawTargetEndpointIso, endpoint,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    CategoryTheory.Functor.mapIso_hom, Category.assoc]


end GoodReductionJacobian.RelativeGroupLaw

#print axioms GoodReductionJacobian.RelativeGroupLaw.identityDifferentialComparisonIso_normalForm
