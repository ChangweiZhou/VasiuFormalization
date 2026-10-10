import RequestProject.Vasiu.StandardModularDistinguishedCompatibleLevel
import RequestProject.Vasiu.StandardModularDistinguishedCompatibleAux
import RequestProject.Vasiu.StandardModularUniversalDrinfeldTransitionSurjective

/-! # Finite etale surjective fibres with the prescribed original marking

The published geometric basis-lifting theorem supplies actual lifts of the
original level-three marking. The constructed fibre is therefore finite etale
surjective over the original coefficient base. No global upper basis is chosen.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits

namespace VasiuICM.StandardModularDistinguishedCompatible
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

variable (R : Type) [CommRing R]

instance struct_etale (i : Level R) : Etale (struct R i) := by
  change Etale (pullback.snd (forgetToThree R i) (markingSection R))
  apply Aux.etalePullbackSnd
  rw [forgetToThree_eq_transition]
  exact universalDrinfeldTower_transition_etale R i.2

instance struct_surjective (i : Level R) : Surjective (struct R i) := by
  change Surjective (pullback.snd (forgetToThree R i) (markingSection R))
  apply Aux.surjectivePullbackSnd
  rw [forgetToThree_eq_transition]
  exact universalDrinfeldTower_transition_surjective_inst R i.2

/-- Finite etale surjectivity belongs to the literal prescribed-marking fibre. -/
theorem struct_finite_etale_surjective (i : Level R) :
    IsFinite (struct R i) ∧ Etale (struct R i) ∧ Surjective (struct R i) :=
  ⟨struct_finite R i, struct_etale R i, struct_surjective R i⟩

end VasiuICM.StandardModularDistinguishedCompatible

#check VasiuICM.StandardModularDistinguishedCompatible.struct_finite_etale_surjective
