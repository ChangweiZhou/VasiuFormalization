import RequestProject.Conditional.MixedRangeSl2WeightRecovery

/-!
# Exact boundary for mixed-range represented character actions

The rank-one signatures and supplied labelled decomposition determine explicit
integral candidate submodules, but do not by themselves determine a represented
torus action.  This boundary therefore records the actual action of each torus
on the common generic basis.  Character equality is derived only from an
explicit equality of those actual generic actions.
-/

namespace VasiuICM

universe uR uK uM uT

variable {R : Type uR} [CommRing R] [Nontrivial R] [IsLocalRing R]
variable {K : Type uK} [Field K] [Algebra R K]
variable {M : Type uM} [AddCommGroup M] [Module R M]

namespace MixedRangeSl2WeightRecoveryData

/-- **Actual character-action boundary for corrected AE.3.**  This data is
indexed by an actual represented torus.  Its Lie operators and generic scalar
actions depend on that torus.  `genericBasis_action` says that the actual full
character attached to a basis vector is precisely the scalar by which that
torus acts there; it does not identify actions belonging to different tori. -/
structure ActualCharacterActionBoundary
    (D : MixedRangeSl2WeightRecoveryData p s R K M)
    (RepresentedTorus : Type uT) where
  torusLieOperator : RepresentedTorus → D.Root → Module.End R M
  actualGenericAction : RepresentedTorus → D.basisIndex → K
  actualCharacter : RepresentedTorus → D.Character → K
  candidate_is_character_submodule :
    RepresentedTorus → D.Character → Prop
  genericBasis_action : ∀ T b,
    actualGenericAction T b = actualCharacter T (D.basisCharacter b)

/-- **Mixed-range equality of actual action characters from equality on the
actual common generic basis.**  The comparison hypothesis is load-bearing: a
basis vector carrying `χ` is selected, and its two actual scalar action
equations are combined with the supplied cross-torus action equality. -/
theorem mixedRange_actionCharacter_eq_of_actual_generic_action_eq
    (D : MixedRangeSl2WeightRecoveryData p s R K M)
    {RepresentedTorus : Type uT}
    (I : ActualCharacterActionBoundary D RepresentedTorus)
    (T₁ T₂ : RepresentedTorus)
    (hActual : ∀ b, I.actualGenericAction T₁ b =
      I.actualGenericAction T₂ b)
    (χ : D.Character) :
    I.actualCharacter T₁ χ = I.actualCharacter T₂ χ := by
  obtain ⟨b, hb⟩ := D.character_occurs χ
  calc
    I.actualCharacter T₁ χ = I.actualGenericAction T₁ b := by
      rw [I.genericBasis_action T₁ b, hb]
    _ = I.actualGenericAction T₂ b := hActual b
    _ = I.actualCharacter T₂ χ := by
      rw [I.genericBasis_action T₂ b, hb]

end MixedRangeSl2WeightRecoveryData
end VasiuICM

#print axioms VasiuICM.MixedRangeSl2WeightRecoveryData.mixedRange_actionCharacter_eq_of_actual_generic_action_eq
