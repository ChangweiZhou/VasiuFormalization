import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Binary tensor products as tensor powers of degree two

This file constructs the canonical equivalence needed in §3.2 of
`Vasiu_integral_models_streamlined.tex` between two ordinary equal tensor
factors and the project's `TensorPower` convention.  It uses only the universal
`PiTensorProduct` API and has no basis choices.
-/

open TensorProduct

universe uR uM

variable (R : Type uR) (M : Type uM)
variable [CommRing R] [AddCommGroup M] [Module R M]

/-- The order-preserving identification of two singleton summands with the two
positions used by the degree-two tensors in §3.2. -/
private def twoSingletonsEquivFin : Unit ⊕ Unit ≃ Fin 2 where
  toFun
    | .inl _ => 0
    | .inr _ => 1
  invFun i := Fin.cases (.inl ()) (fun _ => .inr ()) i
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- **Binary-tensor/tensor-power equivalence for the degree-`(2,2)` tensors in
§3.2.**  This basis-free map sends `m₀ ⊗ m₁` to the `Fin 2`-indexed pure tensor
with entries `m₀,m₁`. -/
noncomputable def tensorProductToTensorPowerTwoEquiv :
    TensorProduct R M M ≃ₗ[R] TensorPower R 2 M :=
  (TensorProduct.congr
    (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Unit => M) ()).symm
    (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Unit => M) ()).symm).trans
  ((PiTensorProduct.tmulEquiv (ι := Unit) (ι₂ := Unit) R M).trans
    (PiTensorProduct.reindex R (fun _ : Unit ⊕ Unit => M) twoSingletonsEquivFin))

/-- **Pure-tensor formula for the binary/tensor-power identification in §3.2.** -/
@[simp] theorem tensorProductToTensorPowerTwoEquiv_tmul (m₀ m₁ : M) :
    tensorProductToTensorPowerTwoEquiv R M (m₀ ⊗ₜ[R] m₁) =
      PiTensorProduct.tprod R (fun i : Fin 2 => Fin.cases m₀ (fun _ => m₁) i) := by
  simp [tensorProductToTensorPowerTwoEquiv, twoSingletonsEquivFin]
  congr
  funext i
  fin_cases i <;> rfl

/-- **Reverse tensor-power/binary-tensor equivalence for §3.2.** -/
noncomputable def tensorPowerTwoToTensorProductEquiv :
    TensorPower R 2 M ≃ₗ[R] TensorProduct R M M :=
  (tensorProductToTensorPowerTwoEquiv R M).symm

/-- **Pure-tensor formula for the reverse degree-two identification in §3.2.** -/
@[simp] theorem tensorPowerTwoToTensorProductEquiv_tprod (f : Fin 2 → M) :
    tensorPowerTwoToTensorProductEquiv R M (PiTensorProduct.tprod R f) =
      f 0 ⊗ₜ[R] f 1 := by
  apply (tensorProductToTensorPowerTwoEquiv R M).injective
  simp [tensorPowerTwoToTensorProductEquiv]
  congr
  funext i
  fin_cases i <;> rfl

/-- **Dual specialization of the binary/tensor-power identification in §3.2.**
This is definitionally the common construction applied to `M*`, not a new
choice. -/
noncomputable def tensorProductToTensorPowerTwoEquiv_dual :
    TensorProduct R (Module.Dual R M) (Module.Dual R M) ≃ₗ[R]
      TensorPower R 2 (Module.Dual R M) :=
  tensorProductToTensorPowerTwoEquiv R (Module.Dual R M)
