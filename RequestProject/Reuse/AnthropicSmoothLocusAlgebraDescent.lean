/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Selected from S_AlgebraicGeometry_Scheme_Hom_smoothLocus_le_preimage_of_isPullback
at 6e837e75355538c7f80bab5b956861e86c4eacc2; blob
0ad34956553e6aabc727dd8874f24aabd0e445aa.
Modified 2026-10-09: split algebra and geometric descent; use narrow imports
and the selected licensed Mathlib flat-cotangent compatibility slice.
See RequestProject/Reuse/Anthropic/{LICENSE,NOTICE}.
-/
import RequestProject.Reuse.AnthropicSmoothLocusModuleDescent
import RequestProject.Reuse.MathlibFlatCotangentBaseChange
import Mathlib.RingTheory.Smooth.Locus

set_option autoImplicit false
noncomputable section
open TensorProduct
universe u
namespace AlgebraicGeometry
namespace SmoothLocusBC

open Algebra.TensorProduct in

theorem flat_right_baseChange {A B A' : Type u} [CommRing A] [CommRing B] [CommRing A'] [Algebra A B] [Algebra A A']
    [Module.Flat A A'] :
    letI : Algebra B (A' ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
    Module.Flat B (A' ⊗[A] B) := by
  letI : Algebra B (A' ⊗[A] B) := Algebra.TensorProduct.rightAlgebra

  let e₀ := (Algebra.TensorProduct.comm A A' B).toLinearEquiv.toAddEquiv
  have hsmul : ∀ (b : B) (z : A' ⊗[A] B), e₀ (b • z) = b • e₀ z := by
    intro b z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | tmul t b₀ =>
      change (Algebra.TensorProduct.comm A A' B) (((1 : A') ⊗ₜ[A] b) * (t ⊗ₜ[A] b₀)) =
        b • (Algebra.TensorProduct.comm A A' B) (t ⊗ₜ[A] b₀)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.comm_tmul,
        Algebra.TensorProduct.comm_tmul, TensorProduct.smul_tmul', smul_eq_mul]
  let e : (A' ⊗[A] B) ≃ₗ[B] (B ⊗[A] A') := { e₀ with map_smul' := hsmul }
  exact Module.Flat.of_linearEquiv e

set_option maxHeartbeats 3200000 in

theorem isSmoothAt_comap_of_isSmoothAt_baseChange
    {A B A' : Type u} [CommRing A] [CommRing B] [CommRing A'] [Algebra A B] [Algebra A A']
    [Algebra.FinitePresentation A B] [Module.Flat A A']
    (q' : Ideal (A' ⊗[A] B)) [q'.IsPrime] (h : Algebra.IsSmoothAt A' q') :
    Algebra.IsSmoothAt A (q'.comap (Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A] B).toRingHom) := by
  letI algB : Algebra B (A' ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  haveI : Module.Flat B (A' ⊗[A] B) := flat_right_baseChange

  let P' : PrimeSpectrum (A' ⊗[A] B) := ⟨q', inferInstance⟩
  have hP' : P' ∈ Algebra.smoothLocus A' (A' ⊗[A] B) := h
  rw [Algebra.smoothLocus_eq_compl_support_inter] at hP'
  obtain ⟨hH', hΩ'⟩ := hP'
  have halg : (algebraMap B (A' ⊗[A] B)) = (Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A] B).toRingHom := rfl
  suffices hP : P'.comap (algebraMap B (A' ⊗[A] B)) ∈ Algebra.smoothLocus A B by
    exact hP
  rw [Algebra.smoothLocus_eq_compl_support_inter]
  refine ⟨?_, ?_⟩
  ·
    let m : Algebra.H1Cotangent A B →ₗ[B] Algebra.H1Cotangent A' (A' ⊗[A] B) :=
      Algebra.H1Cotangent.map A A' B (A' ⊗[A] B)
    let eH : (A' ⊗[A] B) ⊗[B] Algebra.H1Cotangent A B →ₗ[A' ⊗[A] B] Algebra.H1Cotangent A' (A' ⊗[A] B) :=
      LinearMap.liftBaseChange (A' ⊗[A] B) m

    let c : A' ⊗[A] Algebra.H1Cotangent A B →ₗ[A] (A' ⊗[A] B) ⊗[B] Algebra.H1Cotangent A B :=
      TensorProduct.lift
        { toFun := fun t => (TensorProduct.mk B (A' ⊗[A] B) (Algebra.H1Cotangent A B) (t ⊗ₜ[A] (1 : B))).restrictScalars A
          map_add' := fun t t' => by ext x; simp [TensorProduct.add_tmul]
          map_smul' := fun a t => by
            ext x
            simp only [LinearMap.coe_restrictScalars, TensorProduct.mk_apply, RingHom.id_apply, LinearMap.smul_apply]
            rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul'] }
    have hc : ∀ (t : A') (x : Algebra.H1Cotangent A B), c (t ⊗ₜ[A] x) = (t ⊗ₜ[A] (1 : B)) ⊗ₜ[B] x := fun t x => rfl
    have hcomp : ∀ w, eH (c w) = Algebra.tensorH1CotangentOfFlat A B A' w := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
      | tmul t x =>
        rw [hc, Algebra.tensorH1CotangentOfFlat_tmul]
        change (t ⊗ₜ[A] (1 : B)) • m x = t • m x
        rw [show (t ⊗ₜ[A] (1 : B)) = algebraMap A' (A' ⊗[A] B) t from rfl, algebraMap_smul]
    have hcsurj : Function.Surjective c := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, map_zero _⟩
      | add x y hx hy =>
        obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, map_add _ _ _⟩
      | tmul s x =>
        induction s using TensorProduct.induction_on with
        | zero => exact ⟨0, by rw [map_zero, TensorProduct.zero_tmul]⟩
        | add s₁ s₂ h₁ h₂ =>
          obtain ⟨a, ha⟩ := h₁; obtain ⟨b, hb⟩ := h₂
          exact ⟨a + b, by rw [map_add, ha, hb, TensorProduct.add_tmul]⟩
        | tmul t b =>
          refine ⟨t ⊗ₜ[A] (b • x), ?_⟩
          rw [hc, ← TensorProduct.smul_tmul]
          congr 1
          rw [Algebra.smul_def]
          change ((1 : A') ⊗ₜ[A] b) * (t ⊗ₜ[A] (1 : B)) = t ⊗ₜ[A] b
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    have hbij : Function.Bijective eH := by
      constructor
      · intro z₁ z₂ hz
        obtain ⟨w₁, rfl⟩ := hcsurj z₁
        obtain ⟨w₂, rfl⟩ := hcsurj z₂
        rw [hcomp, hcomp] at hz
        rw [(Algebra.tensorH1CotangentOfFlat A B A').injective hz]
      · intro y
        obtain ⟨w, rfl⟩ := (Algebra.tensorH1CotangentOfFlat A B A').surjective y
        exact ⟨c w, hcomp w⟩
    let eH' := LinearEquiv.ofBijective eH hbij
    have hsupp : P' ∉ Module.support (A' ⊗[A] B) ((A' ⊗[A] B) ⊗[B] Algebra.H1Cotangent A B) := by
      intro hmem
      apply hH'
      exact Module.support_subset_of_injective eH'.toLinearMap eH'.injective hmem
    exact Module.comap_notMem_support_of_notMem_support_baseChange (Algebra.H1Cotangent A B) P' hsupp
  ·
    let eΩ : (A' ⊗[A] B) ⊗[B] Ω[B⁄A] ≃ₗ[A' ⊗[A] B] Ω[(A' ⊗[A] B)⁄A'] :=
      KaehlerDifferential.tensorKaehlerEquiv A A' B (A' ⊗[A] B)
    have hfree : P' ∈ Module.freeLocus (A' ⊗[A] B) ((A' ⊗[A] B) ⊗[B] Ω[B⁄A]) := by
      rw [Module.freeLocus_congr eΩ]
      exact hΩ'
    exact Module.comap_mem_freeLocus_of_mem_freeLocus_baseChange (Ω[B⁄A]) P' hfree

end AlgebraicGeometry.SmoothLocusBC

