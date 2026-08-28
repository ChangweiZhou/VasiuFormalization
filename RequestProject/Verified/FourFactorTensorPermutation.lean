import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Canonical permutations of four tensor factors

This file supplies the basis-free four-factor permutations needed to interpret
the three operators in §3.2 of `Vasiu_integral_models_streamlined.tex` as mixed
tensors.  They are built only from tensor associators and commutors.
-/

open TensorProduct

universe uR uA uB uC uD

variable (R : Type uR) (A : Type uA) (B : Type uB) (C : Type uC) (D : Type uD)
variable [CommRing R]
variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
variable [Module R A] [Module R B] [Module R C] [Module R D]

/-- **Four-factor interchange used for the Killing and inverse-Killing tensors
in §3.2.**  Canonically sends `(a ⊗ b) ⊗ (c ⊗ d)` to
`(a ⊗ c) ⊗ (b ⊗ d)`. -/
noncomputable def tensorFourInterchangeEquiv :
    TensorProduct R (TensorProduct R A B) (TensorProduct R C D) ≃ₗ[R]
      TensorProduct R (TensorProduct R A C) (TensorProduct R B D) :=
  (TensorProduct.assoc R A B (TensorProduct R C D)).trans
    ((TensorProduct.congr (LinearEquiv.refl R A)
      (TensorProduct.assoc R B C D).symm).trans
    ((TensorProduct.congr (LinearEquiv.refl R A)
      (TensorProduct.congr (TensorProduct.comm R B C) (LinearEquiv.refl R D))).trans
    ((TensorProduct.congr (LinearEquiv.refl R A)
      (TensorProduct.assoc R C B D)).trans
      (TensorProduct.assoc R A C (TensorProduct R B D)).symm)))

/-- **Pure-tensor formula for the four-factor interchange in §3.2.** -/
@[simp] theorem tensorFourInterchangeEquiv_tmul (a : A) (b : B) (c : C) (d : D) :
    tensorFourInterchangeEquiv R A B C D
      ((a ⊗ₜ[R] b) ⊗ₜ[R] (c ⊗ₜ[R] d)) =
      (a ⊗ₜ[R] c) ⊗ₜ[R] (b ⊗ₜ[R] d) := by
  simp [tensorFourInterchangeEquiv]

/-- **Inverse pure-tensor formula for the four-factor interchange in §3.2.** -/
@[simp] theorem tensorFourInterchangeEquiv_symm_tmul
    (a : A) (c : C) (b : B) (d : D) :
    (tensorFourInterchangeEquiv R A B C D).symm
      ((a ⊗ₜ[R] c) ⊗ₜ[R] (b ⊗ₜ[R] d)) =
      (a ⊗ₜ[R] b) ⊗ₜ[R] (c ⊗ₜ[R] d) := by
  apply (tensorFourInterchangeEquiv R A B C D).injective
  simp

/-- **Outer/inner permutation used for the projector tensor in §3.2.**
Canonically sends `(a ⊗ b) ⊗ (c ⊗ d)` to
`(a ⊗ d) ⊗ (b ⊗ c)`. -/
noncomputable def tensorFourOuterInnerEquiv :
    TensorProduct R (TensorProduct R A B) (TensorProduct R C D) ≃ₗ[R]
      TensorProduct R (TensorProduct R A D) (TensorProduct R B C) :=
  (TensorProduct.congr (LinearEquiv.refl R (TensorProduct R A B))
    (TensorProduct.comm R C D)).trans
      (tensorFourInterchangeEquiv R A B D C)

/-- **Pure-tensor formula for the projector's four-factor permutation in §3.2.** -/
@[simp] theorem tensorFourOuterInnerEquiv_tmul (a : A) (b : B) (c : C) (d : D) :
    tensorFourOuterInnerEquiv R A B C D
      ((a ⊗ₜ[R] b) ⊗ₜ[R] (c ⊗ₜ[R] d)) =
      (a ⊗ₜ[R] d) ⊗ₜ[R] (b ⊗ₜ[R] c) := by
  simp [tensorFourOuterInnerEquiv]

/-- **Inverse pure-tensor formula for the projector's four-factor permutation
in §3.2.** -/
@[simp] theorem tensorFourOuterInnerEquiv_symm_tmul
    (a : A) (d : D) (b : B) (c : C) :
    (tensorFourOuterInnerEquiv R A B C D).symm
      ((a ⊗ₜ[R] d) ⊗ₜ[R] (b ⊗ₜ[R] c)) =
      (a ⊗ₜ[R] b) ⊗ₜ[R] (c ⊗ₜ[R] d) := by
  apply (tensorFourOuterInnerEquiv R A B C D).injective
  simp
