/-
Copyright 2026 Anthropic, PBC.
Released under Apache-2.0; see RequestProject/Reuse/Anthropic/LICENSE and NOTICE.
Adapted from P2M/Sol/S_AlgebraicGeometry_RelEffCartierDiv_exists_I_eq_mul.lean
at upstream commit 6e837e75355538c7f80bab5b956861e86c4eacc2.
Modified 2026-10-09: extracted the colon, split-exact-sequence, and projective module engine into an independent prerequisite; removed P2M namespace aliases and made Ideal.span explicit.
-/
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Ideal.Colon

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AnthropicDivisorSum

section colon

variable {B : Type*} [CommRing B]

open Ideal

theorem eq_span_singleton_mul_colon (K : Ideal B) (t : B) (h : K ≤ Ideal.span {t}) :
    K = Ideal.span {t} * K.colon {t} := by
  refine le_antisymm (fun x hx => ?_) (span_singleton_mul_le_iff.mpr fun z hz => ?_)
  · obtain ⟨a, rfl⟩ := mem_span_singleton'.mp (h hx)
    exact mem_span_singleton_mul.mpr ⟨a, Submodule.mem_colon_singleton.mpr hx, mul_comm t a⟩
  · have := Submodule.mem_colon_singleton.mp hz
    rwa [smul_eq_mul, mul_comm] at this

theorem colon_span_singleton_mul {t : B} (ht : t ∈ nonZeroDivisors B) (J : Ideal B) :
    (Ideal.span {t} * J).colon {t} = J := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · have hx' : t * x ∈ Ideal.span {t} * J := by
      simpa [smul_eq_mul, mul_comm] using! Submodule.mem_colon_singleton.mp hx
    obtain ⟨j, hj, e⟩ := mem_span_singleton_mul.mp hx'
    obtain rfl : j = x := by
      have h0 : (j - x) * t = 0 := by rw [sub_mul, sub_eq_zero, mul_comm j, e, mul_comm]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp ht).2 _ h0)
    exact hj
  · exact Submodule.mem_colon_singleton.mpr (by
      rw [smul_eq_mul, mul_comm x t]; exact mul_mem_mul (mem_span_singleton_self t) hx)

theorem mul_mem_span_singleton_mul_iff {t : B} (ht : t ∈ nonZeroDivisors B) (J : Ideal B)
    (y : B) : y * t ∈ Ideal.span {t} * J ↔ y ∈ J := by
  constructor
  · intro h
    have hy : y ∈ (Ideal.span {t} * J).colon {t} :=
      Submodule.mem_colon_singleton.mpr (by rwa [smul_eq_mul])
    rwa [colon_span_singleton_mul ht J] at hy
  · intro hy
    rw [mul_comm y t]
    exact mul_mem_mul (mem_span_singleton_self t) hy

theorem ker_mkQ_comp_toSpanSingleton (K : Ideal B) (t : B) :
    LinearMap.ker (K.mkQ ∘ₗ LinearMap.toSpanSingleton B B t) = K.colon {t} := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_colon_singleton]

theorem range_mkQ_comp_toSpanSingleton (K : Ideal B) (t : B) :
    LinearMap.range (K.mkQ ∘ₗ LinearMap.toSpanSingleton B B t) =
      Submodule.map K.mkQ (Ideal.span {t}) := by
  rw [LinearMap.range_comp, ← LinearMap.span_singleton_eq_range, Ideal.submodule_span_eq]

noncomputable def quotColonEquivMapSpan (K : Ideal B) (t : B) :
    (B ⧸ K.colon {t}) ≃ₗ[B] ↥(Submodule.map K.mkQ (Ideal.span {t})) :=
  Submodule.quotEquivOfEq _ _ (ker_mkQ_comp_toSpanSingleton K t).symm ≪≫ₗ
    (K.mkQ ∘ₗ LinearMap.toSpanSingleton B B t).quotKerEquivRange ≪≫ₗ
      LinearEquiv.ofEq _ _ (range_mkQ_comp_toSpanSingleton K t)

noncomputable def quotEquivMapSpanOfMul {t : B} (ht : t ∈ nonZeroDivisors B) (J : Ideal B) :
    (B ⧸ J) ≃ₗ[B] ↥(Submodule.map (Ideal.span {t} * J).mkQ (Ideal.span {t})) :=
  Submodule.quotEquivOfEq _ _ (colon_span_singleton_mul ht J).symm ≪≫ₗ
    quotColonEquivMapSpan (Ideal.span {t} * J) t

@[scoped simp] theorem quotEquivMapSpanOfMul_apply_mk {t : B} (ht : t ∈ nonZeroDivisors B)
    (J : Ideal B) (x : B) :
    ((quotEquivMapSpanOfMul ht J (Ideal.Quotient.mk J x) : ↥(Submodule.map (Ideal.span {t} * J).mkQ
      (Ideal.span {t}))) : B ⧸ Ideal.span {t} * J) = Ideal.Quotient.mk (Ideal.span {t} * J) (x * t) := by
  rfl

theorem map_mkQ_eq_ker_factor {K I : Ideal B} (h : K ≤ I) :
    Submodule.map K.mkQ I =
      (RingHom.ker (Ideal.Quotient.factor h)).restrictScalars B := by
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [Submodule.restrictScalars_mem, RingHom.mem_ker, Ideal.Quotient.factor_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro ⟨y, hy, e⟩
    have : Ideal.Quotient.mk K y = Ideal.Quotient.mk K x := e
    rw [Ideal.Quotient.eq] at this
    simpa using! I.sub_mem hy (h this)
  · intro hx
    exact ⟨x, hx, rfl⟩

end colon

section split

variable {R : Type*} [CommRing R] {M P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P]

theorem nonempty_linearEquiv_ker_prod [Module.Projective R P] (f : M →ₗ[R] P)
    (hf : Function.Surjective f) : Nonempty (M ≃ₗ[R] (LinearMap.ker f × P)) := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hfs : ∀ b, f (s b) = b := fun b => LinearMap.congr_fun hs b
  have hmem : ∀ a : M, a - s (f a) ∈ LinearMap.ker f := fun a => by
    simp [LinearMap.mem_ker, hfs]
  refine ⟨LinearEquiv.ofLinear
    (LinearMap.prod ((LinearMap.id - s ∘ₗ f).codRestrict _ hmem) f)
    ((LinearMap.ker f).subtype ∘ₗ LinearMap.fst R _ P + s ∘ₗ LinearMap.snd R _ P) ?_ ?_⟩
  · apply LinearMap.ext
    rintro ⟨⟨k, hk⟩, b⟩
    have hk0 : f k = 0 := LinearMap.mem_ker.mp hk
    ext
    · simp [hk0, hfs]
    · simp [hk0, hfs]
  · apply LinearMap.ext
    intro a
    simp

theorem projective_of_projective_ker [Module.Projective R P] (f : M →ₗ[R] P)
    (hf : Function.Surjective f) [Module.Projective R (LinearMap.ker f)] :
    Module.Projective R M := by
  obtain ⟨e⟩ := nonempty_linearEquiv_ker_prod f hf
  exact Module.Projective.of_equiv e.symm

theorem flat_ker [Module.Projective R P] [Module.Flat R M] (f : M →ₗ[R] P)
    (hf : Function.Surjective f) : Module.Flat R (LinearMap.ker f) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_ker_prod f hf
  haveI : Module.Flat R (LinearMap.ker f × P) := Module.Flat.of_linearEquiv e.symm
  exact Module.Flat.of_retract (LinearMap.inl R _ P) (LinearMap.fst R _ P) (by ext; simp)

theorem finite_ker [Module.Projective R P] [Module.Finite R M] (f : M →ₗ[R] P)
    (hf : Function.Surjective f) : Module.Finite R (LinearMap.ker f) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_ker_prod f hf
  haveI : Module.Finite R (LinearMap.ker f × P) := Module.Finite.equiv e
  exact Module.Finite.of_surjective (LinearMap.fst R _ P) Prod.fst_surjective

theorem rankAtStalk_eq_ker_add [Module.Projective R P] [Module.Finite R M] [Module.Flat R M]
    [Module.Finite R P] (f : M →ₗ[R] P) (hf : Function.Surjective f) :
    Module.rankAtStalk (R := R) M = Module.rankAtStalk (LinearMap.ker f) + Module.rankAtStalk P := by
  obtain ⟨e⟩ := nonempty_linearEquiv_ker_prod f hf
  haveI := finite_ker f hf
  haveI := flat_ker f hf
  rw [Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_prod]

end split

section projective

theorem projective_of_finitePresentation_of_flat {R : Type*} [CommRing R] (P : Type*)
    [AddCommGroup P] [Module R P] [Module.Flat R P] [Module.FinitePresentation R P] :
    Module.Projective R P :=
  Module.Flat.projective_of_finitePresentation

end projective

end AnthropicDivisorSum
