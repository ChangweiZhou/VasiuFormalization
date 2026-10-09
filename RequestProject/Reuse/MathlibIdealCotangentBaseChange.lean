/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
Selected from pinned Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
Modified 2026-10-09: supply the small quotient-inclusion and equality-transfer
helpers absent in Lean 4.28 Mathlib; remove newer elaborator options.
-/

import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Base change of cotangent spaces

Given an `R`-algebra `S`, an ideal `I` of `S` and a flat `R`-algebra `T`, we show that
the base change `T ⊗[R] I/I²` of the cotangent space of `I` is naturally isomorphic to the
cotangent space of the extended ideal `I · (T ⊗[R] S)`.

## Main definitions

- `Ideal.tensorCotangentHom`: The canonical map `T ⊗[R] I/I² → (I · (T ⊗[R] S))/(I · (T ⊗[R] S))²`.
- `Ideal.tensorCotangentEquiv`: When `T` is `R`-flat, `tensorCotangentHom` is an isomorphism.
-/

public noncomputable section

universe u

open TensorProduct

namespace Ideal

lemma cotangentToQuotientSquare_injective {R : Type*} [CommRing R] (I : Ideal R) :
    Function.Injective I.cotangentToQuotientSquare := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨x, rfl⟩ := I.toCotangent_surjective x
  rw [toCotangent_to_quotient_square] at hx
  rwa [Ideal.toCotangent_eq_zero, ← Submodule.Quotient.mk_eq_zero (I ^ 2)]

namespace Cotangent
variable {R : Type*} [CommRing R]
section
variable {S : Type*} [CommRing S] [Algebra R S] {I : Ideal S}
variable {M : Type*} [AddCommGroup M] [Module R M]
def lift (f : I →ₗ[R] M) (hf : ∀ (x y : I), f (x * y) = 0) :
    I.Cotangent →ₗ[R] M where
  __ := QuotientAddGroup.lift _ f.toAddMonoidHom <| fun x hx ↦ by
    simp only [Submodule.mem_toAddSubgroup, AddMonoidHom.mem_ker] at hx ⊢
    refine Submodule.smul_induction_on hx (fun r hr y _ ↦ hf ⟨r, hr⟩ y) fun x y hx hy ↦ ?_
    simp only [map_add, hx, hy, add_zero]
  map_smul' r x := by
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective x
    exact map_smul f _ _
@[simp]
lemma lift_toCotangent (f : I →ₗ[R] M) (hf : ∀ (x y : I), f (x * y) = 0) (x : I) :
    Cotangent.lift f hf (I.toCotangent x) = f x := rfl
end
def equivOfEq (I J : Ideal R) (hIJ : I = J) : I.Cotangent ≃ₗ[R] J.Cotangent := by
  subst hIJ
  exact LinearEquiv.refl R I.Cotangent

@[simp]
lemma equivOfEq_toCotangent (I J : Ideal R) (hIJ : I = J) (x : I) :
    Cotangent.equivOfEq I J hIJ (I.toCotangent x) =
      J.toCotangent (LinearEquiv.ofEq I J hIJ x) := by
  subst hIJ
  rfl
end Cotangent

variable (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable (T : Type*) [CommRing T] [Algebra R T] (I : Ideal S)

/-- The canonical map from the base change of the cotangent space `T ⊗[R] I/I²` to the
cotangent space `(I · (T ⊗[R] S))/(I · (T ⊗[R] S))²` of the extended ideal.
This map is always surjective (`tensorCotangentHom_surjective`) and injective
if `T` is `R`-flat (`tensorCotangentHom_injective_of_flat`). -/
def tensorCotangentHom :
    T ⊗[R] I.Cotangent →ₗ[T]
      (I.map <| (Algebra.TensorProduct.includeRight.toRingHom : S →+* T ⊗[R] S)).Cotangent :=
  LinearMap.liftBaseChange T <|
    Ideal.mapCotangent (R := R) I
      (I.map (Algebra.TensorProduct.includeRight.toRingHom : S →+* T ⊗[R] S))
      Algebra.TensorProduct.includeRight (fun _ hx => Ideal.mem_map_of_mem _ hx)

-- TODO: make this @[simp] when `Ideal.map` is refactored to only take `RingHom`s
lemma tensorCotangentHom_tmul (t : T) (x : I) :
    tensorCotangentHom R T I (t ⊗ₜ[R] I.toCotangent x) =
      t • (I.map (Algebra.TensorProduct.includeRight.toRingHom : S →+* T ⊗[R] S)).toCotangent
        ⟨1 ⊗ₜ x, Ideal.mem_map_of_mem _ x.2⟩ := by
  rfl

lemma tensorCotangentHom_surjective :
    Function.Surjective (I.tensorCotangentHom R T) := by
  let a : S →+* T ⊗[R] S := Algebra.TensorProduct.includeRight.toRingHom
  intro x
  obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.toCotangent_surjective _ x
  obtain ⟨y, rfl⟩ := I.map_includeRight_eq.le hx
  obtain rfl : hx = I.map_includeRight_eq.ge ⟨y, rfl⟩ := rfl
  induction y with
  | zero => exact ⟨0, by simp only [map_zero]; exact (map_zero _).symm⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by simp only [map_add, ha, hb]; rfl⟩
  | tmul t x =>
    use t ⊗ₜ I.toCotangent x
    apply Ideal.cotangentToQuotientSquare_injective
    simp [-AlgHom.toRingHom_eq_coe, tensorCotangentHom_tmul, Algebra.smul_def,
      ← Ideal.Quotient.mk_algebraMap, ← map_mul]

/-- If `T` is a flat `R`-module, the canonical map `tensorCotangentHom R T I` is injective. -/
lemma tensorCotangentHom_injective_of_flat [Module.Flat R T] :
    Function.Injective (I.tensorCotangentHom R T) := by
  let a : S →+* T ⊗[R] S := Algebra.TensorProduct.includeRight.toRingHom
  let f : (I.map a).Cotangent →ₗ[R] (T ⊗[R] S) ⧸ (I.map a) ^ 2 :=
    Cotangent.lift ((Ideal.Quotient.mkₐ R ((I.map a) ^ 2)).toLinearMap.comp
      ((I.map a).subtype.restrictScalars R)) (by
        intro x y
        change Ideal.Quotient.mk ((I.map a) ^ 2) ((x : T ⊗[R] S) * y) = 0
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        exact (pow_two (I.map a)).symm ▸ Ideal.mul_mem_mul x.2 y.2)
  suffices h : Function.Injective (f ∘ₗ (tensorCotangentHom R T I).restrictScalars R) from .of_comp h
  let g : T ⊗[R] I.Cotangent →ₗ[R] T ⊗[R] (S ⧸ I ^ 2) :=
    (I.cotangentToQuotientSquare.restrictScalars R).lTensor T
  have hrange : LinearMap.range
      (TensorProduct.map (LinearMap.id : T →ₗ[R] T) ((I ^ 2).restrictScalars R).subtype) =
      ((I.map a) ^ 2).restrictScalars R := by
    change (LinearMap.lTensor T ((I ^ 2).restrictScalars R).subtype).range = _
    rw [← (I ^ 2).map_includeRight_eq, Ideal.map_pow]
    rfl
  let hₐ : T ⊗[R] (S ⧸ I ^ 2) ≃ₗ[R] (T ⊗[R] S) ⧸ (I.map a) ^ 2 :=
    TensorProduct.congr (LinearEquiv.refl R T)
      (Submodule.Quotient.restrictScalarsEquiv R (I ^ 2)).symm ≪≫ₗ
      TensorProduct.tensorQuotientEquiv T ((I ^ 2).restrictScalars R) ≪≫ₗ
      Submodule.quotEquivOfEq _ _ hrange ≪≫ₗ
      Submodule.Quotient.restrictScalarsEquiv R ((I.map a) ^ 2)
  have : f ∘ₗ (tensorCotangentHom R T I).restrictScalars R = hₐ.toLinearMap ∘ₗ g := by
    ext t x
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective x
    change f ((tensorCotangentHom R T I) (t ⊗ₜ[R] I.toCotangent x)) = _
    rw [tensorCotangentHom_tmul]
    let y : I.map a := ⟨1 ⊗ₜ[R] (x : S), Ideal.mem_map_of_mem _ x.2⟩
    have ht : t • (I.map a).toCotangent y = (I.map a).toCotangent (t • y) := by
      rfl
    rw [ht]
    change (Ideal.Quotient.mk ((I.map a) ^ 2)) (t • (1 ⊗ₜ[R] (x : S))) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  rw [this, LinearMap.coe_comp]
  apply hₐ.injective.comp
  · apply Module.Flat.lTensor_preserves_injective_linearMap (M := T)
      (I.cotangentToQuotientSquare.restrictScalars R)
    apply cotangentToQuotientSquare_injective

/-- If `T` is a flat `R`-module, the base change of the cotangent space of `I` is linearly
equivalent to the cotangent space of the extended ideal `I · (T ⊗[R] S)`. -/
def tensorCotangentEquiv [Module.Flat R T] :
    T ⊗[R] I.Cotangent ≃ₗ[T]
      (I.map (Algebra.TensorProduct.includeRight.toRingHom : _ →+* T ⊗[R] S)).Cotangent :=
  LinearEquiv.ofBijective (I.tensorCotangentHom R T)
    ⟨I.tensorCotangentHom_injective_of_flat R T, I.tensorCotangentHom_surjective R T⟩

-- TODO: make this @[simp] when `Ideal.map` is refactored to only take `RingHom`s
lemma tensorCotangentEquiv_tmul [Module.Flat R T] (t : T) (x : I) :
    I.tensorCotangentEquiv R T (t ⊗ₜ I.toCotangent x) =
      t • (I.map (Algebra.TensorProduct.includeRight.toRingHom : S →+* T ⊗[R] S)).toCotangent
        ⟨1 ⊗ₜ x, Ideal.mem_map_of_mem _ x.2⟩ :=
  rfl

end Ideal

