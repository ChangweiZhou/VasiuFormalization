import RequestProject.Vasiu.StandardModularDistinguishedCompatibleTower
import RequestProject.Vasiu.StandardModularUniversalDrinfeldTransitionSurjective

/-! # The actual compatible transition is a finite etale surjective pullback

The upper square is cartesian by cancellation against the original level-three
fibre square. Its geometry therefore comes from the existing unrestricted
level-forgetting morphism, with the same prescribed original marking.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits

namespace VasiuICM.StandardModularDistinguishedCompatible
open StandardModularUniversalProjectiveCurve

variable (R : Type) [CommRing R]

/-- The actual compatible transition is the base change of the original transition. -/
theorem transition_isPullback {i j : Level R} (hij : i ≤ j) :
    IsPullback (upper R j) (transition R hij)
      ((universalDrinfeldTower R).transition (show i.1 ≤ j.1 from hij)) (upper R i) := by
  have hbase : IsPullback (upper R i) (struct R i)
      (forgetToThree R i) (markingSection R) :=
    IsPullback.of_hasPullback (forgetToThree R i) (markingSection R)
  refine IsPullback.of_bot ?_ (by rw [transition_upper]) hbase
  have hc : (universalDrinfeldTower R).transition (show i.1 ≤ j.1 from hij) ≫
      forgetToThree R i = forgetToThree R j := by
    rw [forgetToThree_eq_transition, forgetToThree_eq_transition]
    exact (universalDrinfeldTower R).transition_comp
      (show (baseLevel R).1 ≤ i.1 from i.2) (show i.1 ≤ j.1 from hij)
  rw [transition_over, hc]
  exact IsPullback.of_hasPullback (forgetToThree R j) (markingSection R)

instance transition_finite {i j : Level R} (hij : i ≤ j) : IsFinite (transition R hij) :=
  MorphismProperty.of_isPullback (P := @IsFinite) (transition_isPullback R hij)
    (universalDrinfeldTower_transition_finite R hij)

instance transition_etale {i j : Level R} (hij : i ≤ j) : Etale (transition R hij) :=
  MorphismProperty.of_isPullback (P := @Etale) (transition_isPullback R hij)
    (universalDrinfeldTower_transition_etale R hij)

instance transition_surjective {i j : Level R} (hij : i ≤ j) : Surjective (transition R hij) :=
  MorphismProperty.of_isPullback (P := @Surjective) (transition_isPullback R hij)
    (universalDrinfeldTower_transition_surjective_inst R hij)

/-- Every actual compatible transition is finite etale surjective. -/
theorem transition_finite_etale_surjective {i j : Level R} (hij : i ≤ j) :
    IsFinite (transition R hij) ∧ Etale (transition R hij) ∧ Surjective (transition R hij) :=
  ⟨transition_finite R hij, transition_etale R hij, transition_surjective R hij⟩

end VasiuICM.StandardModularDistinguishedCompatible

#check VasiuICM.StandardModularDistinguishedCompatible.transition_isPullback
#check VasiuICM.StandardModularDistinguishedCompatible.transition_finite_etale_surjective
