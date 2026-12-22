import RequestProject.Conditional.EndLieTraceKillingData
import RequestProject.Conditional.MixedTensorLieStabilizer

/-!
# Forward invariance of the three admissible degree-four tensors

This file packages exactly the forward invariance claim of §3.2 and
Proposition `prop:lie-recovery` of `Vasiu_integral_models_streamlined.tex`.
It does not assert reverse stabilizer inclusion or reductivity.  In particular,
`π₀`, `B`, and `B*` may have a larger ambient infinitesimal stabilizer,
including centralizer directions; forward invariance is the source claim
needed for admissibility, not exact generic-locus recovery.
-/

open VasiuICM

-- Mathlib v4.31: the commutator Lie ring on an associative ring is no longer a global instance.
attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uM

noncomputable section

variable (k : Type uK) (M : Type uM) [CommRing k] [AddCommGroup M] [Module k M]
  [Module.Free k M] [Module.Finite k M]

/-- **Standard ambient Lie representation in §3.2.**  The ambient
endomorphism Lie algebra acts on `M` by the identity representation. -/
noncomputable def standardAmbientLieRepresentation :
    AmbientLieRepresentation k (Module.End k M) M where
  action := LieHom.id

/-- **Membership form of forward target invariance in §3.2.**  Every member of
the actual target Lie algebra fixes the three actual degree-four tensors. -/
theorem mem_derivedOperatorFamily_stabilizer_of_mem_targetLie
    (D : EndLieTraceKillingData k M) (X : D.g) :
    (X : Module.End k M) ∈
      (DerivedOperatorMixedTensors.family D.toOperatorData).infinitesimalStabilizerLie
        (standardAmbientLieRepresentation k M) := by
  rw [MixedTensorFamily.mem_infinitesimalStabilizerLie_iff]
  have h : ∀ i : Fin 3,
    (AmbientLieRepresentation.toAmbientLinearRepresentation k (Module.End k M) M
      (standardAmbientLieRepresentation k M)).tensorVariation
      ((DerivedOperatorMixedTensors.family D.toOperatorData).tensor i) X =
    (standardAmbientLinearRepresentation k M).tensorVariation
      ((DerivedOperatorMixedTensors.family D.toOperatorData).tensor i) X := by
    intro i
    rfl
  simp_rw [h, AmbientLinearRepresentation.tensorVariation_apply]
  have eq1 : (∀ i, (standardAmbientLinearRepresentation k M).mixedTensorAction
      ((DerivedOperatorMixedTensors.family D.toOperatorData).contravariantDegree i)
      ((DerivedOperatorMixedTensors.family D.toOperatorData).covariantDegree i) X
      ((DerivedOperatorMixedTensors.family D.toOperatorData).tensor i) = 0) ↔
    (∀ i, (standardAmbientLinearRepresentation k M).tensorVariation
      ((DerivedOperatorMixedTensors.family D.toOperatorData).tensor i) X = 0) := by
    constructor <;> intro h <;> simp_all [ AmbientLinearRepresentation.tensorVariation_apply ]
  rw [eq1, ← MixedTensorFamily.mem_infinitesimalStabilizer_iff]
  rw [mem_derivedOperatorFamily_stabilizer_iff]
  exact ⟨D.projectorOperatorAction_eq_zero X, D.killingOperatorAction_eq_zero X, D.inverseKillingOperatorAction_eq_zero X⟩

/-- **Underlying common-kernel statement of forward target invariance in
§3.2.** -/
theorem targetLie_le_derivedOperatorFamily_stabilizer
    (D : EndLieTraceKillingData k M) :
    D.g.toSubmodule ≤
      (DerivedOperatorMixedTensors.family D.toOperatorData).infinitesimalStabilizer
        (standardAmbientLinearRepresentation k M) := by
  intro X hX
  have hLie := mem_derivedOperatorFamily_stabilizer_of_mem_targetLie
    (k := k) (M := M) D ⟨X, hX⟩
  exact hLie

/-- **Actual target-Lie invariance of the three degree-four tensors in §3.2.**
This is forward inclusion only; no reverse stabilizer or reductivity conclusion
is made. -/
theorem targetLie_le_derivedOperatorFamily_stabilizerLie
    (D : EndLieTraceKillingData k M) :
    D.g ≤
      (DerivedOperatorMixedTensors.family D.toOperatorData).infinitesimalStabilizerLie
        (standardAmbientLieRepresentation k M) := by
  rw [LieSubalgebra.le_def]
  intro X hX
  exact mem_derivedOperatorFamily_stabilizer_of_mem_targetLie (k := k) (M := M) D ⟨X, hX⟩

/-- **Preferred minimal-core form of the forward degree-four tensor statement
in §3.2 and Proposition `prop:lie-recovery`.**  Given the caller-supplied
`EndLieTraceKillingData` perfect trace/Killing package, the target Lie algebra
fixes the actual projector, Killing, and inverse-Killing degree-four tensors.
This is only a forward inclusion; it does not assert a reverse stabilizer,
reductivity, admissibility, or schematic-closure equality. -/
theorem targetLie_le_degreeFourTensorStabilizer_of_perfectForms
    (D : EndLieTraceKillingData k M) :
    D.g ≤
      (DerivedOperatorMixedTensors.family D.toOperatorData).infinitesimalStabilizerLie
        (standardAmbientLieRepresentation k M) :=
  targetLie_le_derivedOperatorFamily_stabilizerLie k M D

end
