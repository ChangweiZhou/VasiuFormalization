import RequestProject.Vasiu.StandardModularLevelThreeClassifiedCompatibleTransitions
import RequestProject.Vasiu.StandardModularDistinguishedCompatibleTransitionGeometry

/-! # Geometry of the actual classified compatible transitions

The proved comparison square transports morphism properties through its two
finite-level isomorphisms. The intervening transition is the actual base
change of the original transition. Thus the published finite etale surjective
geometry applies to the constructed input transitions without a new geometric
or comparison hypothesis.
-/

set_option autoImplicit false
noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree

open AlgebraicGeometry CategoryTheory Limits WeierstrassCubic

variable (R : Type) [CommRing R]
variable {T : Type} [CommRing T] [Algebra R T]
variable (M : MarkedPresentation T)

/-- The existing comparison square transports every property respecting isomorphisms. -/
theorem classifiedInputCompatibleTransition_property_iff
    (property : MorphismProperty Scheme) [property.RespectsIso]
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    (hfirst : b.1.1.1 = M.firstSection) (hsecond : b.1.2.1 = M.secondSection)
    {i j : StandardModularDistinguishedCompatible.Level R} (hij : i ≤ j) :
    property (classifiedInputCompatibleTransition R M b hij) ↔
      property (classifiedOriginalPullbackTransition R M hij) := by
  calc
    property (classifiedInputCompatibleTransition R M b hij) ↔
        property (classifiedInputCompatibleTransition R M b hij ≫
          (classifiedInputCompatibleFibreIso R M b hfirst hsecond i).hom) :=
      (property.cancel_right_of_respectsIso _ _).symm
    _ ↔ property ((classifiedInputCompatibleFibreIso R M b hfirst hsecond j).hom ≫
        classifiedOriginalPullbackTransition R M hij) := by
      rw [classifiedInputCompatibleFibreIso_transition R M b hfirst hsecond hij]
    _ ↔ property (classifiedOriginalPullbackTransition R M hij) :=
      property.cancel_left_of_respectsIso _ _

/-- The transition between the classified pullbacks is an actual base change. -/
theorem classifiedOriginalPullbackTransition_isPullback
    {i j : StandardModularDistinguishedCompatible.Level R} (hij : i ≤ j) :
    IsPullback
      (pullback.fst (StandardModularDistinguishedCompatible.struct R j)
        (Spec.map (CommRingCat.ofHom (originalMarkedClassifier R M).toRingHom)))
      (classifiedOriginalPullbackTransition R M hij)
      (StandardModularDistinguishedCompatible.transition R hij)
      (pullback.fst (StandardModularDistinguishedCompatible.struct R i)
        (Spec.map (CommRingCat.ofHom (originalMarkedClassifier R M).toRingHom))) := by
  have hbase := IsPullback.of_hasPullback
    (StandardModularDistinguishedCompatible.struct R i)
    (Spec.map (CommRingCat.ofHom (originalMarkedClassifier R M).toRingHom))
  refine IsPullback.of_bot ?_ (by rw [classifiedOriginalPullbackTransition_first]) hbase
  rw [classifiedOriginalPullbackTransition_over,
    StandardModularDistinguishedCompatible.transition_over]
  exact IsPullback.of_hasPullback
    (StandardModularDistinguishedCompatible.struct R j)
    (Spec.map (CommRingCat.ofHom (originalMarkedClassifier R M).toRingHom))

private theorem classifiedTransition_property_of_original
    (property : MorphismProperty Scheme) [property.RespectsIso]
    [property.IsStableUnderBaseChange]
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    (hfirst : b.1.1.1 = M.firstSection) (hsecond : b.1.2.1 = M.secondSection)
    {i j : StandardModularDistinguishedCompatible.Level R} (hij : i ≤ j)
    (hproperty : property (StandardModularDistinguishedCompatible.transition R hij)) :
    property (classifiedInputCompatibleTransition R M b hij) :=
  (classifiedInputCompatibleTransition_property_iff R M property b hfirst hsecond hij).mpr
    (MorphismProperty.of_isPullback (P := property)
      (classifiedOriginalPullbackTransition_isPullback R M hij) hproperty)

/-- Finiteness is inherited from the original actual transition. -/
theorem classifiedInputCompatibleTransition_finite
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    (hfirst : b.1.1.1 = M.firstSection) (hsecond : b.1.2.1 = M.secondSection)
    {i j : StandardModularDistinguishedCompatible.Level R} (hij : i ≤ j) :
    IsFinite (classifiedInputCompatibleTransition R M b hij) :=
  classifiedTransition_property_of_original R M (@IsFinite) b hfirst hsecond hij
    (StandardModularDistinguishedCompatible.transition_finite R hij)

/-- Etaleness is inherited from the original actual transition. -/
theorem classifiedInputCompatibleTransition_etale
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    (hfirst : b.1.1.1 = M.firstSection) (hsecond : b.1.2.1 = M.secondSection)
    {i j : StandardModularDistinguishedCompatible.Level R} (hij : i ≤ j) :
    Etale (classifiedInputCompatibleTransition R M b hij) :=
  classifiedTransition_property_of_original R M (@Etale) b hfirst hsecond hij
    (StandardModularDistinguishedCompatible.transition_etale R hij)

/-- Surjectivity is inherited from the original actual transition. -/
theorem classifiedInputCompatibleTransition_surjective
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    (hfirst : b.1.1.1 = M.firstSection) (hsecond : b.1.2.1 = M.secondSection)
    {i j : StandardModularDistinguishedCompatible.Level R} (hij : i ≤ j) :
    Surjective (classifiedInputCompatibleTransition R M b hij) :=
  classifiedTransition_property_of_original R M (@Surjective) b hfirst hsecond hij
    (StandardModularDistinguishedCompatible.transition_surjective R hij)

/-- The literal constructed transitions are finite etale surjective. -/
theorem classifiedInputCompatibleTransition_finite_etale_surjective
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    (hfirst : b.1.1.1 = M.firstSection) (hsecond : b.1.2.1 = M.secondSection)
    {i j : StandardModularDistinguishedCompatible.Level R} (hij : i ≤ j) :
    IsFinite (classifiedInputCompatibleTransition R M b hij) ∧
      Etale (classifiedInputCompatibleTransition R M b hij) ∧
      Surjective (classifiedInputCompatibleTransition R M b hij) :=
  ⟨classifiedInputCompatibleTransition_finite R M b hfirst hsecond hij,
    classifiedInputCompatibleTransition_etale R M b hfirst hsecond hij,
    classifiedInputCompatibleTransition_surjective R M b hfirst hsecond hij⟩

end VasiuICM.StandardModularIntegralLevelThree
