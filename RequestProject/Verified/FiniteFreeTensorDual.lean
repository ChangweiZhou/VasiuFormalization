import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Canonical finite-free tensor duality

This file formalizes the dual-of-a-tensor identification required in the source's
operator-to-tensor bridge.  The forward map is the canonical evaluation pairing.
-/

open TensorProduct

universe uR uU uV

variable (R : Type uR) (U : Type uU) (V : Type uV)
variable [CommRing R]
variable [AddCommGroup U] [Module R U]
variable [AddCommGroup V] [Module R V]

/-- **Canonical tensor-of-duals map for the source's duality bridge.** -/
noncomputable def tensorDualToDualTensor :
    TensorProduct R (Module.Dual R U) (Module.Dual R V) →ₗ[R]
      Module.Dual R (TensorProduct R U V) :=
  TensorProduct.dualDistrib R U V

/-- **Evaluation formula requested for the source's tensor-dual bridge.** -/
@[simp]
theorem tensorDualToDualTensor_tmul_apply_tmul
    (a : Module.Dual R U) (b : Module.Dual R V) (u : U) (v : V) :
    tensorDualToDualTensor R U V (a ⊗ₜ[R] b) (u ⊗ₜ[R] v) = a u * b v := by
  rfl

variable [Module.Free R U] [Module.Finite R U]
variable [Module.Free R V] [Module.Finite R V]

/-- **Canonical finite-free tensor-dual equivalence for the source's bridge.**
The basis used internally by Mathlib proves bijectivity; the forward map is
literally `TensorProduct.dualDistrib`. -/
noncomputable def finiteFreeTensorDualEquiv :
    TensorProduct R (Module.Dual R U) (Module.Dual R V) ≃ₗ[R]
      Module.Dual R (TensorProduct R U V) :=
  TensorProduct.dualDistribEquiv R U V

/-- **Canonicity statement for the source's tensor-dual equivalence.** -/
@[simp]
theorem finiteFreeTensorDualEquiv_toLinearMap :
    (finiteFreeTensorDualEquiv R U V).toLinearMap =
      tensorDualToDualTensor R U V := by
  -- Mathlib v4.34: `dualDistribEquiv` is now built from `homTensorHomEquiv`.
  first
    | rfl
    | exact TensorProduct.toLinearMap_dualDistribEquiv
    | (simp only [finiteFreeTensorDualEquiv]; exact TensorProduct.toLinearMap_dualDistribEquiv)

/-- **Inverse orientation of the source's finite-free tensor-dual bridge.** -/
noncomputable def finiteFreeDualTensorEquiv :
    Module.Dual R (TensorProduct R U V) ≃ₗ[R]
      TensorProduct R (Module.Dual R U) (Module.Dual R V) :=
  (finiteFreeTensorDualEquiv R U V).symm

/-- **Pure-tensor evaluation through the source's finite-free tensor-dual equivalence.** -/
@[simp]
theorem finiteFreeTensorDualEquiv_tmul_apply_tmul
    (a : Module.Dual R U) (b : Module.Dual R V) (u : U) (v : V) :
    finiteFreeTensorDualEquiv R U V (a ⊗ₜ[R] b) (u ⊗ₜ[R] v) = a u * b v := by
  -- Mathlib v4.34: the new construction evaluates to `b v * a u`.
  first
    | rfl
    | exact (TensorProduct.dualDistribEquiv_tmul_tmul a b u v).trans (mul_comm _ _)
