import RequestProject.Crystalline.AbelianSchemeBaseChange
import RequestProject.Vasiu.StandardModularUniversalDrinfeldGenericInertia

/-! # The original generic group with its proved abelian geometry

The generic group used by the torsion-fixation theorem is the very same
pullback carrying smoothness, properness and geometric connectedness.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory Limits StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] (K : Type) [Field K] [Algebra (CoordinateRing R) K]

def universalDrinfeldGenericAbelianScheme : AbelianSchemeCore (Spec (CommRingCat.of K)) :=
  (universalAbelianScheme R).baseChange
    (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)))

@[simp] theorem universalDrinfeldGenericAbelianScheme_group :
    (universalDrinfeldGenericAbelianScheme R K).toCommGroupSchemeOver =
      universalDrinfeldGenericGroup R K := rfl

instance universalDrinfeldGenericGroup_smooth :
    Smooth (universalDrinfeldGenericGroup R K).hom :=
  (universalDrinfeldGenericAbelianScheme R K).smooth_hom

instance universalDrinfeldGenericGroup_proper :
    IsProper (universalDrinfeldGenericGroup R K).hom :=
  (universalDrinfeldGenericAbelianScheme R K).isProper_hom

theorem universalDrinfeldGenericGroup_geometricallyConnected :
    HasGeometricallyConnectedFibres (universalDrinfeldGenericGroup R K).hom :=
  (universalDrinfeldGenericAbelianScheme R K).connected_fibres

/-- The genuine generic abelian-scheme bundle in the donor NOS vocabulary. -/
theorem universalDrinfeldGenericGroup_abelianPropertyBundle :
    GoodReductionJacobian.AbelianSchemePropertyBundle K
      (universalDrinfeldGenericGroup R K).hom where
  smooth := inferInstance
  proper := inferInstance
  connectedFibres := by
    intro s
    haveI : ConnectedSpace ((universalDrinfeldGenericGroup R K).carrier : Type) :=
      WeierstrassCubic.structureMorphism_geometricallyConnected (universalCurve R)
        (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)))
        (pullback.fst _ _) (pullback.snd _ _) (IsPullback.of_hasPullback _ _)
    have hs : ({s} : Set (Spec (CommRingCat.of K))) = Set.univ :=
      Set.eq_univ_of_forall (fun x => Subsingleton.elim x s)
    rw [hs, Set.preimage_univ]
    exact isConnected_univ
  hasGroupLaw := ⟨(universalDrinfeldGenericGroup R K).toAnthropicRelativeGroupLaw⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
