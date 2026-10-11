import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodIdentityRefinementData
import RequestProject.Vasiu.GroupDifferentialPullbackEndpointPresentation

/-! Canonical endpoint objects for the actual identity-evaluated translation comparison. -/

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

def identitySourceEndpointIso
    (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g) :
    (pullback (LG.identityEvaluation (B := B))).obj
      ((pullback (LG.translatedProjection a)).obj g.kaehler) ≅
    (pullback a.1).obj g.kaehler :=
  endpoint _ _ _ (LG.identityEvaluation_translatedProjection a) g.kaehler

def identityRawTargetEndpointIso :
    (pullback (LG.identityEvaluation (B := B))).obj
      ((pullback (CategoryTheory.Limits.pullback.fst g
        (Spec.map (CommRingCat.ofHom (algebraMap R B))))).obj g.kaehler) ≅
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫
      LG.identitySection)).obj g.kaehler :=
  endpoint _ _ _ (LG.identityEvaluation_fst_eq (B := B)) g.kaehler

def identityTargetEndpointIso :
    (pullback (LG.identityEvaluation (B := B))).obj
      ((pullback (CategoryTheory.Limits.pullback.fst g
        (Spec.map (CommRingCat.ofHom (algebraMap R B))))).obj g.kaehler) ≅
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap R B)))).obj
      LG.identityDifferentials :=
  LG.identityRawTargetEndpointIso (B := B) ≪≫
    ((pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      LG.identitySection).app g.kaehler).symm


end GoodReductionJacobian.RelativeGroupLaw

#print axioms GoodReductionJacobian.RelativeGroupLaw.identitySourceEndpointIso

#print axioms GoodReductionJacobian.RelativeGroupLaw.identityRawTargetEndpointIso

#print axioms GoodReductionJacobian.RelativeGroupLaw.identityTargetEndpointIso
