import RequestProject.Verified.GroupedTensorToMixedTensor
import RequestProject.Verified.MixedTensorInfinitesimalAction

/-!
# Degree-two tensor-power action compatibility

This proves that the binary-tensor conversion used for the three degree-`(2,2)`
tensors in §3.2 of `Vasiu_integral_models_streamlined.tex` respects the two-slot
infinitesimal action, and derives the grouped mixed-tensor compatibility.
-/

open TensorProduct
open VasiuICM

universe uK uM
variable (k : Type uK) (M : Type uM)
variable [CommRing k] [AddCommGroup M] [Module k M]

/-- Ordinary Leibniz action on a binary tensor product, used in §3.2. -/
noncomputable def binaryTensorInfinitesimalAction :
    Module.End k M →ₗ[k] Module.End k (TensorProduct k M M) :=
  LinearMap.rTensorHom M + LinearMap.lTensorHom M

/-- Pure-tensor formula for the ordinary binary action in §3.2. -/
@[simp] theorem binaryTensorInfinitesimalAction_tmul
    (X : Module.End k M) (m n : M) :
    binaryTensorInfinitesimalAction k M X (m ⊗ₜ[k] n) =
      X m ⊗ₜ[k] n + m ⊗ₜ[k] X n := by rfl

/-- **Degree-two conversion compatibility required in §3.2.** -/
theorem tensorProductToTensorPowerTwoEquiv_action_compatible
    (X : Module.End k M) (z : TensorProduct k M M) :
    tensorProductToTensorPowerTwoEquiv k M
      (binaryTensorInfinitesimalAction k M X z) =
    tensorPowerInfinitesimalAction 2 X
      (tensorProductToTensorPowerTwoEquiv k M z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
      simp [tensorPowerInfinitesimalAction_tprod]
      congr
      · funext i; fin_cases i <;> rfl
      · funext i; fin_cases i <;> rfl
  | add x y hx hy => simp [hx, hy]

/-- Dual degree-two specialization of the conversion compatibility in §3.2. -/
theorem tensorProductToTensorPowerTwoEquiv_dual_action_compatible
    (X : Module.End k M)
    (z : TensorProduct k (Module.Dual k M) (Module.Dual k M)) :
    tensorProductToTensorPowerTwoEquiv_dual k M
      (binaryTensorInfinitesimalAction k (Module.Dual k M)
        (dualInfinitesimalAction X) z) =
    dualTensorPowerInfinitesimalAction 2 X
      (tensorProductToTensorPowerTwoEquiv_dual k M z) := by
  exact tensorProductToTensorPowerTwoEquiv_action_compatible k (Module.Dual k M)
    (dualInfinitesimalAction X) z

/-- Grouped primal/dual action on the four-factor carrier in §3.2. -/
noncomputable def groupedTensorInfinitesimalAction :
    Module.End k M →ₗ[k] Module.End k
      (TensorProduct k (TensorProduct k M M)
        (TensorProduct k (Module.Dual k M) (Module.Dual k M))) :=
  (LinearMap.rTensorHom
    (TensorProduct k (Module.Dual k M) (Module.Dual k M))).comp
      (binaryTensorInfinitesimalAction k M) +
  (LinearMap.lTensorHom (TensorProduct k M M)).comp
      ((binaryTensorInfinitesimalAction k (Module.Dual k M)).comp
        dualInfinitesimalAction)

/-- **Grouped carrier compatibility with the mixed action in §3.2.** -/
theorem groupedTensorToMixedTensorEquiv_action_compatible
    (X : Module.End k M)
    (z : TensorProduct k (TensorProduct k M M)
      (TensorProduct k (Module.Dual k M) (Module.Dual k M))) :
    groupedTensorToMixedTensorEquiv k M
      (groupedTensorInfinitesimalAction k M X z) =
    mixedTensorInfinitesimalAction 2 2 X
      (groupedTensorToMixedTensorEquiv k M z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
      change groupedTensorToMixedTensorEquiv k M
          (((binaryTensorInfinitesimalAction k M X u) ⊗ₜ[k] v) +
            (u ⊗ₜ[k] binaryTensorInfinitesimalAction k (Module.Dual k M)
              (dualInfinitesimalAction X) v)) = _
      rw [map_add]
      simp only [groupedTensorToMixedTensorEquiv, TensorProduct.congr_tmul,
        mixedTensorInfinitesimalAction_tmul]
      rw [tensorProductToTensorPowerTwoEquiv_action_compatible,
        tensorProductToTensorPowerTwoEquiv_dual_action_compatible]
  | add x y hx hy => simp [hx, hy]
