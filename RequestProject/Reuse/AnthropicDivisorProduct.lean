/-
Copyright 2026 Anthropic, PBC.
Released under Apache-2.0; see RequestProject/Reuse/Anthropic/LICENSE and NOTICE.
Adapted from P2M/Sol/S_AlgebraicGeometry_RelEffCartierDiv_exists_I_eq_mul.lean
at upstream commit 6e837e75355538c7f80bab5b956861e86c4eacc2.
Modified 2026-10-09: made invertibility of the first divisor an explicit Fact hypothesis. This avoids the general divisor-removal and faithfully-flat Cartier descent closure. Interfaces and comparison proofs adapted for Lean 4.28 using explicit generic/category lemmas, while preserving the divisor construction; modules separate the basic comparisons, geometry, chart modules, localization, and final product.
-/
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import RequestProject.Reuse.AnthropicDivisorProductLocalization
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AnthropicDivisorSum

section construction

open AlgebraicGeometry.Scheme

variable {C S₀ : Scheme.{u}} {c : C ⟶ S₀}
  [IsSeparated c] [SmoothOfRelativeDimension 1 c]
  {T : Scheme.{u}} {t : T ⟶ S₀}


section chartModules

variable {r s : ℕ} (D : RelEffCartierDiv c r t) (E : RelEffCartierDiv c s t) (U : T.affineOpens)

variable [Fact D.I.IsInvertible]

set_option quotPrecheck false in
local notation "Rᵤ" => Γ(T, U.1)
set_option quotPrecheck false in
local notation "Aᵤ" => Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
set_option quotPrecheck false in
local notation "AJᵤ" => Γ(E.I.subscheme,
  (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
    ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1)
set_option quotPrecheck false in
local notation "AIᵤ" => Γ(D.I.subscheme,
  (Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I) ≫ ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1)



theorem span_setOf_localizedModule_equiv_eq_top :
    Ideal.span {h : Aᵤ | Nonempty (LocalizedModule (Submonoid.powers h) AJᵤ ≃ₗ[Aᵤ]
      LocalizedModule (Submonoid.powers h) (RingHom.ker (πI D E U).toRingHom))} =
    ⊤ := by
  refine (U.2.preimage ((D.I * E.I).subschemeι ≫ pullback.snd c t)).self_le_iSup_basicOpen_iff.mp
    (fun z hz => ?_)
  obtain ⟨h, hzh, hgood⟩ := exists_basicOpen_localizedModule_equiv D E U z hz
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨h, hgood⟩, hzh⟩


theorem flat_kerπI : Module.Flat Rᵤ (RingHom.ker (πI D E U).toRingHom) := by
  letI : Algebra Rᵤ AJᵤ := algRJ D E U
  letI : Module Rᵤ AJᵤ := @Algebra.toModule Rᵤ AJᵤ _ _ (algRJ D E U)
  haveI := flat_AJ D E U
  exact Module.flat_of_isLocalized_span (R := Rᵤ) (S := Aᵤ)
    (M := (RingHom.ker (πI D E U).toRingHom))
    (spn := span_setOf_localizedModule_equiv_eq_top D E U)
    (Mₛ := fun h => LocalizedModule (Submonoid.powers h.1) AJᵤ)
    (g := fun h => (Classical.choice h.2).symm.toLinearMap ∘ₗ
      LocalizedModule.mkLinearMap (Submonoid.powers h.1) _)
    (H := fun h => flat_localizedModule_of_flat (R₀ := Rᵤ) (A := Aᵤ)
      (M := AJᵤ) (Submonoid.powers h.1))


theorem rankAtStalk_kerπI (x : PrimeSpectrum Rᵤ) :
    Module.rankAtStalk (R := Rᵤ) (RingHom.ker (πI D E U).toRingHom) x = s := by
  letI : Algebra Rᵤ AJᵤ := algRJ D E U
  letI : Module Rᵤ AJᵤ := @Algebra.toModule Rᵤ AJᵤ _ _ (algRJ D E U)
  haveI := finite_A D E U
  haveI := finite_AJ D E U
  haveI := flat_AJ D E U
  haveI := flat_kerπI D E U
  haveI := finite_kerπI D E U
  rw [← Module.rankAtStalk_eq_of_forall_localizedModule_equiv (R := Rᵤ) (A := Aᵤ) AJᵤ
    (RingHom.ker (πI D E U).toRingHom) _
    (span_setOf_localizedModule_equiv_eq_top D E U) (fun h hh => hh)]
  exact rankAtStalk_AJ D E U x



theorem finitePresentation_kerπI :
    Module.FinitePresentation Rᵤ (RingHom.ker (πI D E U).toRingHom) :=
  haveI := flat_kerπI D E U
  haveI := finite_kerπI D E U
  Module.finitePresentation_of_rankAtStalk_eq _ s (rankAtStalk_kerπI D E U)


theorem projective_kerπI : Module.Projective Rᵤ (RingHom.ker (πI D E U).toRingHom) :=
  haveI := flat_kerπI D E U
  haveI := finitePresentation_kerπI D E U
  Module.Flat.projective_of_finitePresentation


theorem projective_A : Module.Projective Rᵤ Aᵤ := by
  haveI := projective_AI D E U
  haveI := projective_kerπI D E U
  haveI : Module.Projective Rᵤ ↥(LinearMap.ker (πI D E U).toLinearMap) :=
    Module.Projective.of_equiv (kerπIEquiv D E U)
  exact projective_of_projective_ker (πI D E U).toLinearMap (πI_surjective D E U)


theorem flat_A : Module.Flat Rᵤ Aᵤ :=
  haveI := projective_A D E U
  inferInstance


theorem rankAtStalk_A (x : PrimeSpectrum Rᵤ) : Module.rankAtStalk (R := Rᵤ) Aᵤ x = r + s := by
  haveI := finite_A D E U
  haveI := flat_A D E U
  haveI := projective_AI D E U
  haveI := finite_AI D E U
  have h := congrFun (rankAtStalk_eq_ker_add (πI D E U).toLinearMap (πI_surjective D E U)) x
  rw [Pi.add_apply, ← Module.rankAtStalk_eq_of_equiv (kerπIEquiv D E U), rankAtStalk_kerπI,
    rankAtStalk_AI] at h
  rw [h, add_comm]


theorem finitePresentation_A : Module.FinitePresentation Rᵤ Aᵤ :=
  haveI := finite_A D E U
  haveI := flat_A D E U
  Module.finitePresentation_of_rankAtStalk_eq Aᵤ (r + s) (rankAtStalk_A D E U)

end chartModules


theorem flat_mul {r s : ℕ} (D : RelEffCartierDiv c r t) (E : RelEffCartierDiv c s t) [Fact D.I.IsInvertible] :
    Flat ((D.I * E.I).subschemeι ≫ pullback.snd c t) := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @Flat) _ (iSup_affineOpens_eq_top T)]
  intro U
  haveI hU : IsAffine (U.1 : T.Opens) := U.2
  haveI hV : IsAffine (((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1) := U.2.preimage _
  rw [HasRingHomProperty.iff_of_isAffine (P := @Flat)]
  refine (hom_predicate_seam _ _ (fun {R S} g => (CommRingCat.Hom.hom g).Flat)).mpr ?_
  exact flat_A D E U


theorem locallyOfFinitePresentation_mul {r s : ℕ} (D : RelEffCartierDiv c r t)
    (E : RelEffCartierDiv c s t) [Fact D.I.IsInvertible] :
    LocallyOfFinitePresentation ((D.I * E.I).subschemeι ≫ pullback.snd c t) := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation) _
    (iSup_affineOpens_eq_top T)]
  intro U
  haveI hU : IsAffine (U.1 : T.Opens) := U.2
  haveI hV : IsAffine (((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1) := U.2.preimage _
  rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)]
  refine (hom_predicate_seam _ _
    (fun {R S} g => (CommRingCat.Hom.hom g).FinitePresentation)).mpr ?_
  haveI := finitePresentation_A D E U
  exact (Algebra.FinitePresentation.of_finitePresentation _ _ :
    Algebra.FinitePresentation Γ(T, U.1) Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1))


theorem finrank_mul {r s : ℕ} (D : RelEffCartierDiv c r t) (E : RelEffCartierDiv c s t) [Fact D.I.IsInvertible] (y : T) :
    ((D.I * E.I).subschemeι ≫ pullback.snd c t).finrank y = r + s := by
  haveI : Flat ((D.I * E.I).subschemeι ≫ pullback.snd c t) := flat_mul D E
  obtain ⟨U, hyU⟩ : ∃ U : T.affineOpens, y ∈ U.1 := by
    have hy : y ∈ (⊤ : T.Opens) := trivial
    rw [← iSup_affineOpens_eq_top T] at hy
    exact TopologicalSpace.Opens.mem_iSup.mp hy
  exact (forall_mem_finrank_eq_iff _ U (r + s)).mpr (fun x => rankAtStalk_A D E U x) y hyU

end construction

end AnthropicDivisorSum


theorem AlgebraicGeometry.RelEffCartierDiv.exists_I_eq_mul_of_isInvertible
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {r s : ℕ} {T : Scheme.{u}} {g : T ⟶ S}
    (D : RelEffCartierDiv f r g) (E : RelEffCartierDiv f s g) [Fact D.I.IsInvertible] :
    ∃ F : RelEffCartierDiv f (r + s) g, F.I = D.I * E.I :=
  ⟨{ I := D.I * E.I
     isFinite := AnthropicDivisorSum.isFinite_mul D E
     flat := AnthropicDivisorSum.flat_mul D E
     locallyOfFinitePresentation := AnthropicDivisorSum.locallyOfFinitePresentation_mul D E
     finrank_eq := AnthropicDivisorSum.finrank_mul D E }, rfl⟩


