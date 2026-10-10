import RequestProject.Vasiu.StandardModularLevelThreeMarkedPresentationData

/-! # Actual presentation classes represented by the original coordinate ring

We quotient genuine globally presented marked equations by admissible changes
of variables transporting the equation and all four marking coordinates.  The
proved unique normal form constructs the quotient equivalence with the reduced
parameters.  Composing with the already constructed original-ring equivalence
gives the actual algebraic representation of these presentation classes.

This statement concerns globally presented coordinate-marked equations.  It
does not assert descent for arbitrary elliptic schemes or an intrinsic
Drinfeld/Shimura identification.
-/

noncomputable section

namespace VasiuICM.StandardModularLevelThreeNormalInverse.Parameters

open VasiuFLT.ModularCurve StandardModularIntegralLevelThree

variable {T : Type*} [CommRing T]

@[simp] theorem parameters_presentation (p : Parameters T) :
    p.presentation.parameters = p := by
  have hC := normalizingChange_eq_one p.curve p.curve_three_mul_discriminant_isUnit
    p.marking p.marking_isLevelPStructure p.marking_isNormalForm
  apply Parameters.ext
  · change (normalizingChange p.curve p.curve_three_mul_discriminant_isUnit
      p.marking p.marking_isLevelPStructure • p.curve).a₁ = p.a
    rw [hC, one_smul]
    rfl
  · change (normalizingChange p.curve p.curve_three_mul_discriminant_isUnit
      p.marking p.marking_isLevelPStructure • p.curve).a₃ = p.b
    rw [hC, one_smul]
    rfl
  · change (p.marking.variableChange (normalizingChange p.curve
      p.curve_three_mul_discriminant_isUnit p.marking p.marking_isLevelPStructure)).xQ = p.d
    rw [hC, LevelPData.variableChange_one]
    rfl

end VasiuICM.StandardModularLevelThreeNormalInverse.Parameters

namespace VasiuICM.StandardModularIntegralLevelThree

open VasiuFLT.ModularCurve StandardModularLevelThreeNormalInverse

variable {T : Type*} [CommRing T]

namespace MarkedPresentation

/-- Equality of presentations after an admissible change of variables, including
both coordinates of both ordered marked points. -/
def IsEquivalent (P Q : MarkedPresentation T) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange T,
    C • P.curve = Q.curve ∧ P.marking.variableChange C = Q.marking

theorem isEquivalent_iff_exists_variableChange (P Q : MarkedPresentation T) :
    IsEquivalent P Q ↔ ∃ C, P.variableChange C = Q := by
  constructor
  · rintro ⟨C, hW, hD⟩
    exact ⟨C, ext hW hD⟩
  · rintro ⟨C, h⟩
    exact ⟨C, congrArg MarkedPresentation.curve h,
      congrArg MarkedPresentation.marking h⟩

theorem isEquivalent_refl (P : MarkedPresentation T) : IsEquivalent P P :=
  (isEquivalent_iff_exists_variableChange P P).mpr ⟨1, variableChange_one P⟩

theorem isEquivalent_symm {P Q : MarkedPresentation T}
    (h : IsEquivalent P Q) : IsEquivalent Q P := by
  rcases (isEquivalent_iff_exists_variableChange P Q).mp h with ⟨C, rfl⟩
  apply (isEquivalent_iff_exists_variableChange _ _).mpr
  refine ⟨C⁻¹, ?_⟩
  rw [variableChange_variableChange, inv_mul_cancel, variableChange_one]

theorem isEquivalent_trans {P Q S : MarkedPresentation T}
    (hPQ : IsEquivalent P Q) (hQS : IsEquivalent Q S) : IsEquivalent P S := by
  rcases (isEquivalent_iff_exists_variableChange P Q).mp hPQ with ⟨C, rfl⟩
  rcases (isEquivalent_iff_exists_variableChange _ _).mp hQS with ⟨C', rfl⟩
  exact (isEquivalent_iff_exists_variableChange _ _).mpr
    ⟨C' * C, (variableChange_variableChange P C C').symm⟩

theorem parameters_eq_of_isEquivalent {P Q : MarkedPresentation T}
    (h : IsEquivalent P Q) : P.parameters = Q.parameters := by
  rcases (isEquivalent_iff_exists_variableChange P Q).mp h with ⟨C, rfl⟩
  exact (parameters_variableChange P C).symm

/-- The unique normalizer transports the entire marked presentation to the
representative constructed from its extracted parameters. -/
theorem variableChange_normalizer (P : MarkedPresentation T) :
    P.variableChange (VasiuFLT.ModularCurve.normalizingChange
      P.curve P.unit_condition P.marking P.isLevel) =
      P.parameters.presentation := by
  apply ext
  · exact (classifyingParameters_curve P.curve P.unit_condition P.marking P.isLevel).symm
  · change normalizedData P.curve P.unit_condition P.marking P.isLevel = P.parameters.marking
    obtain ⟨h2, h4, h6, hx, hy, hq⟩ := (isNormalForm_three _ _).mp
      (normalized_isNormalForm P.curve P.unit_condition P.marking P.isLevel)
    apply LevelPData.ext
    · exact hx
    · exact hy
    · rfl
    · exact hq.symm

theorem isEquivalent_normalRepresentative (P : MarkedPresentation T) :
    IsEquivalent P P.parameters.presentation :=
  (isEquivalent_iff_exists_variableChange _ _).mpr
    ⟨VasiuFLT.ModularCurve.normalizingChange P.curve P.unit_condition P.marking P.isLevel,
      variableChange_normalizer P⟩

/-- The extracted parameters are a complete invariant of genuine presentation
equivalence, not merely an invariant under some specified changes. -/
theorem isEquivalent_iff_parameters_eq (P Q : MarkedPresentation T) :
    IsEquivalent P Q ↔ P.parameters = Q.parameters := by
  constructor
  · exact parameters_eq_of_isEquivalent
  · intro h
    apply isEquivalent_trans (isEquivalent_normalRepresentative P)
    rw [h]
    exact isEquivalent_symm (isEquivalent_normalRepresentative Q)

end MarkedPresentation

/-- The proved admissible-change equivalence relation. -/
def markedPresentationSetoid (T : Type*) [CommRing T] : Setoid (MarkedPresentation T) where
  r := MarkedPresentation.IsEquivalent
  iseqv := ⟨MarkedPresentation.isEquivalent_refl,
    MarkedPresentation.isEquivalent_symm, MarkedPresentation.isEquivalent_trans⟩

/-- Actual isomorphism classes of globally presented coordinate-marked equations. -/
def MarkedPresentationClass (T : Type*) [CommRing T] :=
  Quotient (markedPresentationSetoid T)

/-- The class of an actual marked presentation. -/
def markedPresentationClass (P : MarkedPresentation T) : MarkedPresentationClass T :=
  Quotient.mk _ P

/-- Descend the actual normalizing construction to the admissible-change quotient. -/
def presentationClassParameters : MarkedPresentationClass T → Parameters T :=
  Quotient.lift MarkedPresentation.parameters
    (fun _ _ h => MarkedPresentation.parameters_eq_of_isEquivalent h)

@[simp] theorem presentationClassParameters_mk (P : MarkedPresentation T) :
    presentationClassParameters (markedPresentationClass P) = P.parameters := rfl

/-- The quotient is actually equivalent to reduced parameters, with its inverse
given by the explicit normalized marked equation. -/
def markedPresentationParameterEquiv : MarkedPresentationClass T ≃ Parameters T where
  toFun := presentationClassParameters
  invFun := fun p => markedPresentationClass p.presentation
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro P
    change markedPresentationClass P.parameters.presentation = markedPresentationClass P
    exact Quotient.sound
      (MarkedPresentation.isEquivalent_symm (MarkedPresentation.isEquivalent_normalRepresentative P))
  right_inv := Parameters.parameters_presentation

@[simp] theorem markedPresentationParameterEquiv_mk (P : MarkedPresentation T) :
    markedPresentationParameterEquiv (markedPresentationClass P) = P.parameters := rfl

variable (R : Type) [CommRing R] [Algebra R T]

/-- The actual original coordinate algebra classifies the proved presentation
quotient, with no caller-supplied quotient comparison. -/
def markedPresentationClassifyingEquiv :
    MarkedPresentationClass T ≃ (CoordinateRing R →ₐ[R] T) :=
  markedPresentationParameterEquiv.trans (normalParameterEquiv R).symm

@[simp] theorem markedPresentationClassifyingEquiv_mk (P : MarkedPresentation T) :
    markedPresentationClassifyingEquiv R (markedPresentationClass P) =
      markedClassifyingMap R P.curve P.unit_condition P.marking P.isLevel := rfl

/-- Representation written in the usual algebra-valued-points direction. -/
def markedPresentationEquiv :
    (CoordinateRing R →ₐ[R] T) ≃ MarkedPresentationClass T :=
  (markedPresentationClassifyingEquiv R).symm

end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation.isEquivalent_iff_parameters_eq
#print axioms VasiuICM.StandardModularIntegralLevelThree.markedPresentationParameterEquiv
#print axioms VasiuICM.StandardModularIntegralLevelThree.markedPresentationClassifyingEquiv
#print axioms VasiuICM.StandardModularIntegralLevelThree.markedPresentationEquiv
