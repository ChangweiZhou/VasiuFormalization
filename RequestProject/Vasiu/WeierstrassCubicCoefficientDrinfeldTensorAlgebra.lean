import Mathlib.RingTheory.TensorProduct.Finite

/-! # Concrete algebra maps for the coefficient-changed Drinfeld package

The new base ring is the first tensor factor. The right inclusion uses exactly
the induced scalar structure used by coefficient transport of actual points.
No representing-algebra comparison is assumed.
-/

set_option autoImplicit false

noncomputable section
namespace VasiuICM.WeierstrassCubic

open scoped TensorProduct

universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (K : Type u) [CommRing K] [Algebra A K]

/-- The right tensor inclusion with the induced `A`-algebra on the target. -/
def coefficientDrinfeldTensorRight :
    letI : Algebra A (B ⊗[A] K) :=
      ((algebraMap B (B ⊗[A] K)).comp (algebraMap A B)).toAlgebra
    K →ₐ[A] B ⊗[A] K := by
  let i : K →+* B ⊗[A] K :=
    (Algebra.TensorProduct.includeRight : K →ₐ[A] B ⊗[A] K).toRingHom
  have hi : ∀ a : A, i (algebraMap A K a) =
      algebraMap B (B ⊗[A] K) (algebraMap A B a) := by
    intro a
    exact (RingHom.congr_fun
      (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
        (R := A) (A := B) (B := K)) a).symm
  letI : Algebra A (B ⊗[A] K) :=
    ((algebraMap B (B ⊗[A] K)).comp (algebraMap A B)).toAlgebra
  exact { i with commutes' := hi }

@[simp] theorem coefficientDrinfeldTensorRight_apply (k : K) :
    coefficientDrinfeldTensorRight (A := A) (B := B) K k = 1 ⊗ₜ[A] k := rfl

/-- Extend an actual classifier using the tensor product universal property. -/
def coefficientDrinfeldTensorLift {T : Type u} [CommRing T] [Algebra B T]
    (φ : letI : Algebra A T :=
      ((algebraMap B T).comp (algebraMap A B)).toAlgebra
      K →ₐ[A] T) : (B ⊗[A] K) →ₐ[B] T := by
  letI : Algebra A T := ((algebraMap B T).comp (algebraMap A B)).toAlgebra
  letI : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Algebra.TensorProduct.lift (Algebra.ofId B T) φ (fun _ _ => Commute.all _ _)

@[simp] theorem coefficientDrinfeldTensorLift_tmul
    {T : Type u} [CommRing T] [Algebra B T]
    (φ : letI : Algebra A T :=
      ((algebraMap B T).comp (algebraMap A B)).toAlgebra
      K →ₐ[A] T) (b : B) (k : K) :
    coefficientDrinfeldTensorLift (A := A) (B := B) K φ (b ⊗ₜ[A] k) =
      algebraMap B T b * φ k := rfl

@[simp] theorem coefficientDrinfeldTensorLift_one_tmul
    {T : Type u} [CommRing T] [Algebra B T]
    (φ : letI : Algebra A T :=
      ((algebraMap B T).comp (algebraMap A B)).toAlgebra
      K →ₐ[A] T) (k : K) :
    coefficientDrinfeldTensorLift (A := A) (B := B) K φ (1 ⊗ₜ[A] k) = φ k := by
  rw [coefficientDrinfeldTensorLift_tmul, map_one, one_mul]

/-- A `B`-algebra map from the tensor ring is determined by the original factor. -/
theorem coefficientDrinfeldTensorHom_ext
    {T : Type u} [CommRing T] [Algebra B T]
    (φ ψ : (B ⊗[A] K) →ₐ[B] T)
    (h : ∀ k : K, φ (1 ⊗ₜ[A] k) = ψ (1 ⊗ₜ[A] k)) : φ = ψ := by
  apply AlgHom.coe_ringHom_injective
  apply Algebra.TensorProduct.ringHom_ext
  · apply RingHom.ext
    intro b
    change φ (algebraMap B (B ⊗[A] K) b) = ψ (algebraMap B (B ⊗[A] K) b)
    rw [φ.commutes, ψ.commutes]
  · apply RingHom.ext
    exact h

theorem coefficientDrinfeldTensor_finite [Module.Finite A K] :
    Module.Finite B (B ⊗[A] K) := inferInstance

end VasiuICM.WeierstrassCubic
