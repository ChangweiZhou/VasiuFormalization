import RequestProject.Vasiu.StandardModularLevelThreeMarkedPresentationQuotient
import RequestProject.Vasiu.StandardModularLevelThreeClassifyingMapBaseChange

/-! # Naturality of the actual marked-presentation quotient

Coefficient-ring maps transport genuine marked presentations and descend to
their admissible-change classes.  The quotient classifier and its inverse
commute with base change, proving representation as a functor on algebras.
-/

noncomputable section
universe u

namespace VasiuICM.StandardModularIntegralLevelThree

open VasiuFLT.ModularCurve StandardModularLevelThreeNormalInverse

variable {T U V : Type u} [CommRing T] [CommRing U] [CommRing V]

namespace MarkedPresentation

/-- Apply a ring map to the equation and each of the four marked coordinates. -/
def map (P : MarkedPresentation T) (f : T →+* U) : MarkedPresentation U where
  curve := P.curve.map f
  unit_condition := isUnit_three_mul_discriminant_map P.curve P.unit_condition f
  marking := P.marking.map f
  isLevel := P.isLevel.map f

@[simp] theorem map_id (P : MarkedPresentation T) : P.map (RingHom.id T) = P := by
  apply ext <;> rfl

theorem map_comp (P : MarkedPresentation T) (f : T →+* U) (g : U →+* V) :
    (P.map f).map g = P.map (g.comp f) := by
  apply ext <;> rfl

@[simp] theorem parameters_map (P : MarkedPresentation T) (f : T →+* U) :
    (P.map f).parameters = P.parameters.map f :=
  classifyingParameters_map P.curve P.unit_condition P.marking P.isLevel f

theorem isEquivalent_map {P Q : MarkedPresentation T}
    (h : IsEquivalent P Q) (f : T →+* U) : IsEquivalent (P.map f) (Q.map f) := by
  rw [isEquivalent_iff_parameters_eq, parameters_map, parameters_map,
    parameters_eq_of_isEquivalent h]

end MarkedPresentation

/-- The actual induced map on presentation classes. -/
def presentationClassMap (f : T →+* U) : MarkedPresentationClass T → MarkedPresentationClass U :=
  Quotient.map (fun P => P.map f) (fun _ _ h => MarkedPresentation.isEquivalent_map h f)

@[simp] theorem presentationClassMap_mk (f : T →+* U) (P : MarkedPresentation T) :
    presentationClassMap f (markedPresentationClass P) = markedPresentationClass (P.map f) := rfl

@[simp] theorem presentationClassMap_id (q : MarkedPresentationClass T) :
    presentationClassMap (RingHom.id T) q = q := by
  refine Quotient.inductionOn q ?_
  intro P
  change markedPresentationClass (P.map (RingHom.id T)) = markedPresentationClass P
  rw [MarkedPresentation.map_id]

theorem presentationClassMap_comp (f : T →+* U) (g : U →+* V)
    (q : MarkedPresentationClass T) :
    presentationClassMap g (presentationClassMap f q) = presentationClassMap (g.comp f) q := by
  refine Quotient.inductionOn q ?_
  intro P
  change markedPresentationClass ((P.map f).map g) = markedPresentationClass (P.map (g.comp f))
  rw [MarkedPresentation.map_comp]

theorem presentationClassParameters_map (f : T →+* U) (q : MarkedPresentationClass T) :
    presentationClassParameters (presentationClassMap f q) = (presentationClassParameters q).map f := by
  refine Quotient.inductionOn q ?_
  intro P
  exact MarkedPresentation.parameters_map P f

variable (R : Type) [CommRing R] [Algebra R T] [Algebra R U]

/-- The original-ring classifying equivalence is natural in every algebra map. -/
theorem markedPresentationClassifyingEquiv_map (f : T →ₐ[R] U) (q : MarkedPresentationClass T) :
    markedPresentationClassifyingEquiv R (presentationClassMap f.toRingHom q) =
      f.comp (markedPresentationClassifyingEquiv R q) := by
  change normalParameterEval R (presentationClassParameters (presentationClassMap f.toRingHom q)) =
    f.comp (normalParameterEval R (presentationClassParameters q))
  rw [presentationClassParameters_map, normalParameterEval_map]

/-- The representing equivalence in the algebra-valued-points direction is also
natural, with no separately assumed naturality certificate. -/
theorem markedPresentationEquiv_comp (f : T →ₐ[R] U) (g : CoordinateRing R →ₐ[R] T) :
    markedPresentationEquiv R (f.comp g) =
      presentationClassMap f.toRingHom (markedPresentationEquiv R g) := by
  apply (markedPresentationClassifyingEquiv R).injective
  have h := markedPresentationClassifyingEquiv_map R f (markedPresentationEquiv R g)
  simpa only [markedPresentationEquiv, Equiv.apply_symm_apply] using! h.symm

end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.markedPresentationClassifyingEquiv_map
#print axioms VasiuICM.StandardModularIntegralLevelThree.markedPresentationEquiv_comp
