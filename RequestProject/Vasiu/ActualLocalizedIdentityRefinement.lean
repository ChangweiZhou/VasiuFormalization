import RequestProject.Vasiu.ActualLocalizedLaterFullScalars
import Mathlib.RingTheory.Localization.Basic

/-! Canonical identity-index normalization for an actual localized stage.
The full localization is unchanged, and its maps commute exactly. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (s : actualStageRing R i) (m : Under i)

abbrev actualLocalizedIdentityIndex : Under m.right := { left := m.left, right := m.right, hom := 𝟙 m.right }

/-- The apparent second localization only changes the written generator by map_id. -/
theorem actualLocalizedIdentity_away :
    IsLocalization.Away (actualLocalizedRebasedElement R i s m)
      (actualLocalizedLaterRing R i s m (actualLocalizedIdentityIndex R i m)) := by
  change IsLocalization.Away (actualLocalizedRebasedElement R i s m)
    (Localization.Away
      (((originalPrescribedDrinfeldRingDiagram R).map (𝟙 m.right))
        (actualLocalizedRebasedElement R i s m)))
  rw [CategoryTheory.Functor.map_id]
  change IsLocalization.Away (actualLocalizedRebasedElement R i s m)
    (Localization.Away (actualLocalizedRebasedElement R i s m))
  infer_instance

def actualLocalizedIdentityEquiv :
    actualLocalizedStageRing R i s m ≃ₐ[actualStageRing R m.right]
      actualLocalizedLaterRing R i s m (actualLocalizedIdentityIndex R i m) := by
  letI := actualLocalizedIdentity_away R i s m
  exact IsLocalization.algEquiv (Submonoid.powers (actualLocalizedRebasedElement R i s m)) _ _

@[simp] theorem actualLocalizedIdentityEquiv_numerator (x : actualStageRing R m.right) :
    actualLocalizedIdentityEquiv R i s m
      (algebraMap _ (actualLocalizedStageRing R i s m) x) =
    algebraMap _ (actualLocalizedLaterRing R i s m (actualLocalizedIdentityIndex R i m)) x :=
  (actualLocalizedIdentityEquiv R i s m).commutes x

/-- Exact compatibility with the SAME old full localized ring. -/
theorem actualLocalizedIdentityEquiv_full :
    (actualLocalizedLaterToFull R i s m (actualLocalizedIdentityIndex R i m)).comp
      (actualLocalizedIdentityEquiv R i s m).toRingHom = actualLocalizedStageToFull R i s m := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (actualLocalizedRebasedElement R i s m))
  apply RingHom.ext
  intro x
  change actualLocalizedLaterToFull R i s m (actualLocalizedIdentityIndex R i m)
    (actualLocalizedIdentityEquiv R i s m
      (algebraMap (actualStageRing R m.right) (actualLocalizedStageRing R i s m) x)) =
      actualLocalizedStageToFull R i s m
        (algebraMap (actualStageRing R m.right) (actualLocalizedStageRing R i s m) x)
  rw [actualLocalizedIdentityEquiv_numerator, actualLocalizedLaterToFull_numerator,
    actualLocalizedStageToFull_numerator]

def actualLocalizedIdentitySpecIso :
    Spec (.of (actualLocalizedLaterRing R i s m (actualLocalizedIdentityIndex R i m))) ≅
      Spec (.of (actualLocalizedStageRing R i s m)) :=
  Scheme.Spec.mapIso (actualLocalizedIdentityEquiv R i s m).toRingEquiv.toCommRingCatIso.op

theorem actualLocalizedIdentitySpecIso_full :
    Spec.map (CommRingCat.ofHom
      (actualLocalizedLaterToFull R i s m (actualLocalizedIdentityIndex R i m))) ≫
      (actualLocalizedIdentitySpecIso R i s m).hom =
    Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i s m)) := by
  have h := congrArg (fun f : actualLocalizedStageRing R i s m →+* actualLocalizedFullRing R i s =>
    Spec.map (CommRingCat.ofHom f)) (actualLocalizedIdentityEquiv_full R i s m)
  change Spec.map (CommRingCat.ofHom (actualLocalizedIdentityEquiv R i s m).toRingHom ≫
    CommRingCat.ofHom (actualLocalizedLaterToFull R i s m (actualLocalizedIdentityIndex R i m))) = _ at h
  rw [Spec.map_comp] at h
  exact h

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedIdentityEquiv_full
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedIdentitySpecIso_full
