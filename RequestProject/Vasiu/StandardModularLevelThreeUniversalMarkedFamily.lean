import RequestProject.Vasiu.StandardModularUniversalCoordinateMarking
import RequestProject.Vasiu.StandardModularLevelThreeMarkedRigidity

/-! # The actual original family represents marked global equations

Every genuine globally presented marked equation is the pullback of the
original universal marked equation by a unique algebra map, followed by a
unique admissible coordinate change. The universal object used here is the
actual original B,C family, with its prescribed ordered points.
-/

noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

def universalMarkedPresentation : MarkedPresentation (CoordinateRing R) where
  curve := universalCurve R
  unit_condition := universalCurve_three_mul_delta_isUnit R
  marking := universalCoordinateMarking R
  isLevel := universalCoordinateMarking_isLevel R

@[simp] theorem universalMarkedPresentation_classifier :
    markedPresentationClassifyingEquiv R (markedPresentationClass (universalMarkedPresentation R)) =
      AlgHom.id R (CoordinateRing R) :=
  universalCoordinateMarking_classifyingMap R

variable {T : Type} [CommRing T] [Algebra R T]

/-- The original universal marked family, pulled back by an actual algebra map. -/
def originalMarkedPullback (f : CoordinateRing R →ₐ[R] T) : MarkedPresentation T :=
  (universalMarkedPresentation R).map f.toRingHom

@[simp] theorem originalMarkedPullback_classifier (f : CoordinateRing R →ₐ[R] T) :
    markedPresentationClassifyingEquiv R (markedPresentationClass (originalMarkedPullback R f)) = f := by
  have h := markedPresentationClassifyingEquiv_map R f
    (markedPresentationClass (universalMarkedPresentation R))
  simpa only [presentationClassMap_mk, universalMarkedPresentation_classifier,
    AlgHom.comp_id] using! h

/-- The inverse representing map is the class of the actual original family. -/
theorem markedPresentationEquiv_eq_originalPullback (f : CoordinateRing R →ₐ[R] T) :
    markedPresentationEquiv R f = markedPresentationClass (originalMarkedPullback R f) := by
  apply (markedPresentationClassifyingEquiv R).injective
  simpa only [markedPresentationEquiv, Equiv.apply_symm_apply,
    originalMarkedPullback_classifier]

/-- Pullback by the computed classifier is genuinely equivalent to the input. -/
theorem originalMarkedPullback_equivalent (P : MarkedPresentation T) :
    MarkedPresentation.IsEquivalent
      (originalMarkedPullback R
        (markedPresentationClassifyingEquiv R (markedPresentationClass P))) P := by
  apply Quotient.exact (s := markedPresentationSetoid T)
  change markedPresentationClass (originalMarkedPullback R
    (markedPresentationClassifyingEquiv R (markedPresentationClass P))) = markedPresentationClass P
  rw [← markedPresentationEquiv_eq_originalPullback]
  exact (markedPresentationClassifyingEquiv R).symm_apply_apply _

/-- Actual universal property for global coordinate-marked Weierstrass equations:
both the classifying algebra map and the full marked coordinate change are unique. -/
theorem existsUnique_originalMarkedPullback (P : MarkedPresentation T) :
    ∃! f : CoordinateRing R →ₐ[R] T,
      ∃! C : WeierstrassCurve.VariableChange T,
        (originalMarkedPullback R f).variableChange C = P := by
  refine ⟨markedPresentationClassifyingEquiv R (markedPresentationClass P),
    MarkedPresentation.existsUnique_variableChange (originalMarkedPullback_equivalent R P), ?_⟩
  intro f hf
  obtain ⟨C, hC, _⟩ := hf
  have he := (MarkedPresentation.isEquivalent_iff_exists_variableChange _ _).mpr ⟨C, hC⟩
  have hq : markedPresentationClass (originalMarkedPullback R f) = markedPresentationClass P :=
    Quotient.sound he
  have h := congrArg (markedPresentationClassifyingEquiv R) hq
  simpa only [originalMarkedPullback_classifier] using! h

end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.existsUnique_originalMarkedPullback
