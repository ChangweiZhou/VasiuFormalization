import RequestProject.Verified.MixedTensorInfinitesimalAction
import RequestProject.Verified.DerivedToricTensorDegrees
import RequestProject.Verified.RawTensorActionFamilyCore

/-!
# Raw actions from actual finite mixed-tensor families

This connects the mixed tensors supplied in Sections 3.1--3.3 of
`Vasiu_integral_models_streamlined.tex` to the indexed raw-action formulation
of Lemma `lem:tangent`.  No arbitrary equation map is accepted.
-/

universe uK uH uM uI
namespace VasiuICM

variable {k : Type uK} {H : Type uH} {M : Type uM} {ι : Type uI}
variable [CommRing k] [AddCommGroup H] [Module k H]
variable [AddCommGroup M] [Module k M] [Fintype ι]

namespace MixedTensorFamily

attribute [local instance] RawTensorActionFamilyData.targetAddCommGroup
attribute [local instance] RawTensorActionFamilyData.targetModule

/-- **Actual indexed raw action — Lemma `lem:tangent`.**  Every equation is the
variation of the corresponding supplied tensor under the supplied ambient
representation; no arbitrary raw map is a parameter. -/
noncomputable def toRawTensorActionFamilyData (T : MixedTensorFamily k M ι)
    (A : AmbientLinearRepresentation k H M) :
    RawTensorActionFamilyData (k := k) (H := H) ι where
  EquationTarget i := MixedTensorComponent k M
    (T.contravariantDegree i) (T.covariantDegree i)
  targetAddCommGroup _ := inferInstance
  targetModule _ := inferInstance
  rawAction i := A.tensorVariation (T.tensor i)

/-- Each raw map constructed for Lemma `lem:tangent` is exactly the actual
variation of its indexed supplied mixed tensor. -/
@[simp] theorem toRawTensorActionFamilyData_rawAction
    (T : MixedTensorFamily k M ι) (A : AmbientLinearRepresentation k H M)
    (i : ι) :
    (T.toRawTensorActionFamilyData A).rawAction i =
      A.tensorVariation (T.tensor i) := by
  rfl

/-- The simultaneous equation used in Lemma `lem:tangent` evaluates to the
actual indexed mixed-tensor variation. -/
@[simp] theorem toRawTensorActionFamilyData_simultaneous_apply
    (T : MixedTensorFamily k M ι) (A : AmbientLinearRepresentation k H M)
    (X : H) (i : ι) :
    (T.toRawTensorActionFamilyData A).simultaneousRawAction X i =
      A.tensorVariation (T.tensor i) X := by
  rfl

/-- **Infinitesimal stabilizer of the supplied family — §3 and Lemma
`lem:tangent`.**  It is derived as the kernel of all actual variations. -/
noncomputable def infinitesimalStabilizer (T : MixedTensorFamily k M ι)
    (A : AmbientLinearRepresentation k H M) : Submodule k H :=
  (T.toRawTensorActionFamilyData A).tensorLie

/-- **Common-kernel characterization — Lemma `lem:tangent`.**  Membership in
the infinitesimal stabilizer is equivalent to annihilating every supplied
mixed tensor under the actual ambient action.  This is proved, not stored. -/
theorem mem_infinitesimalStabilizer_iff
    (T : MixedTensorFamily k M ι) (A : AmbientLinearRepresentation k H M)
    (X : H) :
    X ∈ T.infinitesimalStabilizer A ↔
      ∀ i, A.tensorVariation (T.tensor i) X = 0 := by
  rw [infinitesimalStabilizer, RawTensorActionFamilyData.tensorLie,
    LinearMap.mem_ker]
  constructor
  · intro h i
    have hi := congrFun h i
    simpa using! hi
  · intro h
    funext i
    exact h i

/-- The three supplied projector/Killing tensors of §3.2 produce actual raw
action data through their mixed-tensor variations. -/
noncomputable def derivedTensorFamilyRawAction
    (A : AmbientLinearRepresentation k H M)
    (projector killing inverseKilling : MixedTensorComponent k M 2 2) :=
  (derivedTensorFamily projector killing inverseKilling).toRawTensorActionFamilyData A

/-- The supplied toric projector family of §3.3 produces actual raw action
data through its mixed-tensor variations. -/
noncomputable def toricTensorFamilyRawAction {κ : Type*} [Fintype κ]
    (A : AmbientLinearRepresentation k H M)
    (idempotents : κ → MixedTensorComponent k M 1 1) :=
  (toricTensorFamily idempotents).toRawTensorActionFamilyData A

/-- The union of the supplied derived and toric families in §3.3 produces the
actual raw action family used by Lemma `lem:tangent`.  This makes no claim that
its kernel is a particular reductive Lie algebra. -/
noncomputable def derivedSumToricRawAction {κ : Type*} [Fintype κ]
    (A : AmbientLinearRepresentation k H M)
    (projector killing inverseKilling : MixedTensorComponent k M 2 2)
    (idempotents : κ → MixedTensorComponent k M 1 1) :=
  ((derivedTensorFamily projector killing inverseKilling).sum
    (toricTensorFamily idempotents)).toRawTensorActionFamilyData A

/-- The actual raw action for every member of the combined §3.2--§3.3 family
is its individual variation under the supplied ambient representation. -/
@[simp] theorem derived_sum_toric_rawAction_member {κ : Type*} [Fintype κ]
    (A : AmbientLinearRepresentation k H M)
    (projector killing inverseKilling : MixedTensorComponent k M 2 2)
    (idempotents : κ → MixedTensorComponent k M 1 1)
    (i : Fin 3 ⊕ κ) :
    (derivedSumToricRawAction A projector killing inverseKilling idempotents).rawAction i =
      A.tensorVariation
        (((derivedTensorFamily projector killing inverseKilling).sum
          (toricTensorFamily idempotents)).tensor i) := by
  rfl

end MixedTensorFamily
end VasiuICM
