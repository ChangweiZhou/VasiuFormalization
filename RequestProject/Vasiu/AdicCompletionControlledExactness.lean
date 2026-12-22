/-
Copyright (c) 2024 Judith Ludwig, Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Judith Ludwig, Christian Merten

Adapted from Mathlib/RingTheory/AdicCompletion/Exactness.lean: the native
Cauchy-lift construction is retained, with explicit uniform strictness
replacing the finite-module Artin--Rees invocation.
-/
import RequestProject.Vasiu.AdicCompletionControlledInjectivity

/-! The native completion exactness construction with only uniform
inverse-image filtration control, exactness and surjectivity as inputs.
Adapted directly from Mathlib.RingTheory.AdicCompletion.Exactness; the finite
module Artin--Rees invocation is replaced by a proved explicit bound.
This file does not assert any such bound for arbitrary modules. -/
noncomputable section
universe u
open LinearMap AdicCompletion
namespace VasiuICM
variable {R : Type u} [CommRing R] {I : Ideal R}
variable {M V P : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V] [AddCommGroup P] [Module R P]
variable {f : M →ₗ[R] V} {g : V →ₗ[R] P}
variable (hfg : Function.Exact f g) (hg : Function.Surjective g)
variable {k : ℕ}
variable (hstrict : ∀ n x, f x ∈ I ^ (k+n) • (⊤ : Submodule R V) →
  x ∈ I ^ n • (⊤ : Submodule R M))
section
variable (x : AdicCauchySequence I V)
  (hker : ∀ n, g (x n) ∈ (I ^ n • ⊤ : Submodule R P))

private noncomputable def controlledCompletionExactAuxDelta {n : ℕ} {d : V}
    (hdmem : d ∈ (I ^ (k + n + 1) • ⊤ : Submodule R V)) {y yₙ : M}
    (hd : f y = x (k + n + 1) - d) (hyₙ : f yₙ - x (k + n) ∈ (I ^ (k + n) • ⊤ : Submodule R V)) :
    { d : (I ^ n • ⊤ : Submodule R M)
      | f (yₙ + d) - x (k + n + 1) ∈ (I ^ (k + n + 1) • ⊤ : Submodule R V) } :=
  have h : f (y - yₙ) ∈ (I ^ (k + n) • ⊤ : Submodule R V) := by
    simp only [map_sub, hd]
    convert_to x (k + n + 1) - x (k + n) - d - (f yₙ - x (k + n)) ∈ I ^ (k + n) • ⊤
    · abel
    · refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) hyₙ
      · rw [← Submodule.Quotient.eq]
        exact AdicCauchySequence.mk_eq_mk (by lia) _
      · exact (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by lia))) hdmem
  have hyyₙ : y - yₙ ∈ (I ^ n • ⊤ : Submodule R M) :=
    hstrict n (y - yₙ) h
  ⟨⟨y - yₙ, hyyₙ⟩, by simpa [hd, Nat.succ_eq_add_one, Nat.add_assoc]⟩

open Submodule

include hfg in
/-- Inductively construct preimage of Cauchy sequence in kernel of `g.adicCompletion I`. -/
private noncomputable def controlledCompletionExactAux :
    (n : ℕ) → { a : M | f a - x (k + n) ∈ (I ^ (k + n) • ⊤ : Submodule R V) }
  | .zero =>
    let d := (h2 0).choose
    let y := (h2 0).choose_spec.choose
    have hdy : f y = x (k + 0) - d := (h2 0).choose_spec.choose_spec.right
    have hdmem := (h2 0).choose_spec.choose_spec.left
    ⟨y, by simpa [hdy]⟩
  | .succ n =>
    let d := (h2 <| n + 1).choose
    let y := (h2 <| n + 1).choose_spec.choose
    have hdy : f y = x (k + (n + 1)) - d := (h2 <| n + 1).choose_spec.choose_spec.right
    have hdmem := (h2 <| n + 1).choose_spec.choose_spec.left
    let ⟨yₙ, (hyₙ : f yₙ - x (k + n) ∈ (I ^ (k + n) • ⊤ : Submodule R V))⟩ :=
      controlledCompletionExactAux n
    let ⟨d, hd⟩ := controlledCompletionExactAuxDelta hstrict x hdmem hdy hyₙ
    ⟨yₙ + d, hd⟩
where
  h1 (n : ℕ) : g (x (k + n)) ∈ Submodule.map g (I ^ (k + n) • ⊤ : Submodule R V) := by
    rw [map_smul'', Submodule.map_top, range_eq_top.mpr hg]
    exact hker (k + n)
  h2 (n : ℕ) : ∃ (d : V) (y : M),
      d ∈ (I ^ (k + n) • ⊤ : Submodule R V) ∧ f y = x (k + n) - d := by
    obtain ⟨d, hdmem, hd⟩ := h1 n
    obtain ⟨y, hdy⟩ := (hfg (x (k + n) - d)).mp (by simp [hd])
    exact ⟨d, y, hdmem, hdy⟩

end

include hfg hg hstrict in
theorem adicCompletion_map_exact_of_uniform_strict :
    Function.Exact (AdicCompletion.map I f) (AdicCompletion.map I g) := by
  refine LinearMap.exact_of_comp_eq_zero_of_ker_le_range ?_ (fun y ↦ ?_)
  · rw [map_comp, hfg.linearMap_comp_eq_zero, AdicCompletion.map_zero]
  · apply AdicCompletion.induction_on I V y (fun b ↦ ?_)
    intro hz
    have hb (n : ℕ) : g (b n) ∈ (I ^ n • ⊤ : Submodule R P) := by
      simpa using! congrArg (fun x ↦ x.val n) hz
    let a := controlledCompletionExactAux hfg hg hstrict b hb
    refine ⟨AdicCompletion.mk I M (AdicCauchySequence.mk I M (fun n ↦ (a n : M)) ?_), ?_⟩
    · refine fun n ↦ SModEq.symm ?_
      simp [a, controlledCompletionExactAux, SModEq]
    · ext n
      suffices h : Submodule.Quotient.mk (p := (I ^ n • ⊤ : Submodule R V)) (f (a n)) =
            Submodule.Quotient.mk (p := (I ^ n • ⊤ : Submodule R V)) (b (k + n)) by
        simp [h, AdicCauchySequence.mk_eq_mk (show n ≤ k + n by lia)]
      rw [Submodule.Quotient.eq]
      have hle : (I ^ (k + n) • ⊤ : Submodule R V) ≤ (I ^ n • ⊤ : Submodule R V) :=
        Submodule.smul_mono_left (Ideal.pow_le_pow_right (by lia))
      exact hle (a n).property


end VasiuICM
#print axioms VasiuICM.adicCompletion_map_exact_of_uniform_strict
