import Mathlib.LinearAlgebra.Pi

/-!
# Raw indexed infinitesimal tensor actions

This file gives the preferred input boundary for Lemma `lem:tangent` of
`Vasiu_integral_models_streamlined.tex`: an indexed family of raw actions on
tensor carriers.  The tensor-stabilizer Lie algebra and all quotient kernel
identities are derived rather than stored.
-/

universe uK uH uI uE

namespace VasiuICM

variable {k : Type uK} {H : Type uH}
variable [CommRing k] [AddCommGroup H] [Module k H]

/-- **Raw tensor-action family for Lemma `lem:tangent`.**  Each supplied tensor
has a target for its infinitesimal variation and a raw ambient-Lie action.
No tensor Lie algebra or common-kernel conclusion is stored. -/
structure RawTensorActionFamilyData (ι : Type uI) where
  EquationTarget : ι → Type uE
  targetAddCommGroup : ∀ i, AddCommGroup (EquationTarget i)
  targetModule : ∀ i, Module k (EquationTarget i)
  rawAction : ∀ i,
    let _ := targetAddCommGroup i
    let _ := targetModule i
    H →ₗ[k] EquationTarget i

namespace RawTensorActionFamilyData

variable {ι : Type uI}

attribute [local instance] RawTensorActionFamilyData.targetAddCommGroup
attribute [local instance] RawTensorActionFamilyData.targetModule

/-- **Simultaneous raw tensor action in Lemma `lem:tangent`.** -/
noncomputable def simultaneousRawAction (D : RawTensorActionFamilyData (k := k) (H := H) ι) :
    H →ₗ[k] ((i : ι) → D.EquationTarget i) :=
  LinearMap.pi D.rawAction

/-- The simultaneous raw action evaluates componentwise on the indexed tensor
family of Lemma `lem:tangent`. -/
@[simp] theorem simultaneousRawAction_apply
    (D : RawTensorActionFamilyData (k := k) (H := H) ι) (x : H) (i : ι) :
    D.simultaneousRawAction x i = D.rawAction i x := by
  rfl

/-- The simultaneous raw action vanishes exactly when every individual raw
tensor variation in Lemma `lem:tangent` vanishes. -/
theorem ker_simultaneousRawAction
    (D : RawTensorActionFamilyData (k := k) (H := H) ι) :
    LinearMap.ker D.simultaneousRawAction =
      ⨅ i, LinearMap.ker (D.rawAction i) := by
  exact LinearMap.ker_pi D.rawAction

/-- **Infinitesimal tensor stabilizer in Lemma `lem:tangent`.**  It is defined,
not assumed, as the kernel of the simultaneous raw action. -/
noncomputable def tensorLie (D : RawTensorActionFamilyData (k := k) (H := H) ι) : Submodule k H :=
  LinearMap.ker D.simultaneousRawAction

/-- The tensor Lie algebra is the intersection of the individual raw-action
kernels occurring in Lemma `lem:tangent`. -/
theorem tensorLie_eq_iInf_ker
    (D : RawTensorActionFamilyData (k := k) (H := H) ι) :
    D.tensorLie = ⨅ i, LinearMap.ker (D.rawAction i) := by
  exact D.ker_simultaneousRawAction

end RawTensorActionFamilyData
end VasiuICM
