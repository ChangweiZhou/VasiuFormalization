import RequestProject.Verified.TensorPowerInfinitesimalAction
import RequestProject.Verified.MixedTensorConventions

/-!
# Infinitesimal action on mixed tensors

This formalizes the Leibniz action on the mixed tensors of Sections 3.1--3.3 of
`Vasiu_integral_models_streamlined.tex`.

**Warning.** Mapping `X` in every tensor slot is not an infinitesimal action:
it is polynomial in `X`.  The required action is the sum of one-slot
insertions, with the negative contragredient action on dual slots.
-/

universe uK uH uM
namespace VasiuICM

variable {k : Type uK} {M : Type uM}
variable [CommRing k] [AddCommGroup M] [Module k M]

/-- **Mixed-tensor infinitesimal action — §3.1.**  On `u ⊗ v` this is
`D_X u ⊗ v + u ⊗ D_{X,dual} v`, where the second action contains the mandatory
contragredient minus sign. -/
noncomputable def mixedTensorInfinitesimalAction (a b : ℕ) :
    Module.End k M →ₗ[k] Module.End k (MixedTensorComponent k M a b) :=
  (LinearMap.rTensorHom (TensorPower k b (Module.Dual k M))).comp
      (tensorPowerInfinitesimalAction a) +
    (LinearMap.lTensorHom (TensorPower k a M)).comp
      (dualTensorPowerInfinitesimalAction b)

/-- **Leibniz formula on a decomposable mixed tensor — §3.1.** -/
@[simp] theorem mixedTensorInfinitesimalAction_tmul (a b : ℕ)
    (X : Module.End k M) (u : TensorPower k a M)
    (v : TensorPower k b (Module.Dual k M)) :
    mixedTensorInfinitesimalAction a b X (u ⊗ₜ[k] v) =
      tensorPowerInfinitesimalAction a X u ⊗ₜ[k] v +
      u ⊗ₜ[k] dualTensorPowerInfinitesimalAction b X v := by
  simp [mixedTensorInfinitesimalAction, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul]

/-- Bidegree `(0,0)` tensors are fixed, as in the source's Leibniz rule. -/
@[simp] theorem mixedTensorInfinitesimalAction_zero_zero
    (X : Module.End k M) : mixedTensorInfinitesimalAction 0 0 X = 0 := by
  apply LinearMap.ext; intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [mixedTensorInfinitesimalAction_tmul,
      dualTensorPowerInfinitesimalAction]
  | add x y hx hy => simp [hx, hy]

/-- On bidegree `(1,0)`, the source's mixed action is the original action. -/
theorem mixedTensorInfinitesimalAction_one_zero (X : Module.End k M)
    (u : TensorPower k 1 M) (v : TensorPower k 0 (Module.Dual k M)) :
    mixedTensorInfinitesimalAction 1 0 X (u ⊗ₜ[k] v) =
      tensorPowerSlotAction 1 0 X u ⊗ₜ[k] v := by
  rw [mixedTensorInfinitesimalAction_tmul,
    tensorPowerInfinitesimalAction_one]
  simp [dualTensorPowerInfinitesimalAction]

/-- On bidegree `(0,1)`, the source's mixed action visibly uses the negative
contragredient action. -/
theorem mixedTensorInfinitesimalAction_zero_one (X : Module.End k M)
    (u : TensorPower k 0 M) (v : TensorPower k 1 (Module.Dual k M)) :
    mixedTensorInfinitesimalAction 0 1 X (u ⊗ₜ[k] v) =
      u ⊗ₜ[k]
        tensorPowerSlotAction 1 0 (dualInfinitesimalAction X) v := by
  rw [mixedTensorInfinitesimalAction_tmul,
    tensorPowerInfinitesimalAction_zero]
  simp [dualTensorPowerInfinitesimalAction,
    tensorPowerInfinitesimalAction_one]

/-- **Underlying ambient infinitesimal representation — Lemma `lem:tangent`.**
No Lie bracket is required here; this is precisely the linear action on the
source's standard representation used to vary its supplied tensors. -/
structure AmbientLinearRepresentation (k : Type uK) (H : Type uH)
    (M : Type uM) [CommRing k] [AddCommGroup H] [Module k H]
    [AddCommGroup M] [Module k M] where
  action : H →ₗ[k] Module.End k M

namespace AmbientLinearRepresentation
variable {H : Type uH} [AddCommGroup H] [Module k H]

/-- Restriction of the source's mixed-tensor action along an ambient linear
representation. -/
noncomputable def mixedTensorAction (A : AmbientLinearRepresentation k H M)
    (a b : ℕ) : H →ₗ[k] Module.End k (MixedTensorComponent k M a b) :=
  (mixedTensorInfinitesimalAction a b).comp A.action

/-- **Actual variation of a supplied mixed tensor — Lemma `lem:tangent`.**
This replaces the formerly arbitrary raw equation map. -/
noncomputable def tensorVariation (A : AmbientLinearRepresentation k H M)
    {a b : ℕ} (s : MixedTensorComponent k M a b) :
    H →ₗ[k] MixedTensorComponent k M a b :=
  (LinearMap.applyₗ s).comp (A.mixedTensorAction a b)

/-- The variation map sends `X` to the actual induced action of `X` on the
supplied tensor, as asserted in Lemma `lem:tangent`. -/
@[simp] theorem tensorVariation_apply (A : AmbientLinearRepresentation k H M)
    {a b : ℕ} (s : MixedTensorComponent k M a b) (X : H) :
    A.tensorVariation s X = A.mixedTensorAction a b X s := by
  rfl

end AmbientLinearRepresentation
end VasiuICM
