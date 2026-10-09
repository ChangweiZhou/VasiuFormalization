/-
Copyright 2026 Anthropic, PBC.
Released under Apache-2.0; see RequestProject/Reuse/Anthropic/LICENSE and NOTICE.
Adapted from P2M/Sol/S_AlgebraicGeometry_RelEffCartierDiv_exists_I_eq_mul.lean
at upstream commit 6e837e75355538c7f80bab5b956861e86c4eacc2.
Modified 2026-10-09: made invertibility of the first divisor an explicit Fact hypothesis. This avoids the general divisor-removal and faithfully-flat Cartier descent closure. Interfaces and comparison proofs adapted for Lean 4.28 using explicit generic/category lemmas, while preserving the divisor construction; modules separate the basic comparisons, geometry, chart modules, localization, and final product.
-/
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import RequestProject.Reuse.AnthropicDivisorProductGeometry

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


noncomputable scoped instance algRA : Algebra Rᵤ Aᵤ :=
  (((D.I * E.I).subschemeι ≫ pullback.snd c t).appLE U.1
    (((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1) le_rfl).hom.toAlgebra


noncomputable scoped instance algAJ : Algebra Aᵤ AJᵤ :=
  ((Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I)).appLE
    (((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1) _ le_rfl).hom.toAlgebra


noncomputable scoped instance algRJ : Algebra Rᵤ AJᵤ :=
  ((Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
    ((D.I * E.I).subschemeι ≫ pullback.snd c t)).app U.1).hom.toAlgebra


scoped instance towerRAJ : IsScalarTower Rᵤ Aᵤ AJᵤ :=
  IsScalarTower.of_algebraMap_eq' (by
    change ((Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
        ((D.I * E.I).subschemeι ≫ pullback.snd c t)).app U.1).hom =
      ((Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I)).appLE
          (((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1) _ le_rfl).hom.comp
        (((D.I * E.I).subschemeι ≫ pullback.snd c t).appLE U.1
          (((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1) le_rfl).hom
    rw [Scheme.Hom.comp_app, Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE]
    rfl)


scoped instance isFinite_subschemeι_comp_snd : IsFinite ((D.I * E.I).subschemeι ≫ pullback.snd c t) := isFinite_mul D E


noncomputable scoped instance algRI : Algebra Rᵤ AIᵤ :=
  ((Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I) ≫
    ((D.I * E.I).subschemeι ≫ pullback.snd c t)).app U.1).hom.toAlgebra


theorem finite_A : Module.Finite Rᵤ Aᵤ := by
  haveI : IsAffine (U.1 : T.Opens) := U.2
  haveI : IsAffine (((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ (U.1 : T.Opens)) := U.2.preimage _
  exact (hom_predicate_seam ((D.I * E.I).subschemeι ≫ pullback.snd c t) U.1
    (fun {R S} g => (CommRingCat.Hom.hom g).Finite)).mp
    ((HasAffineProperty.iff_of_isAffine (P := @IsFinite)).mp
      (IsZariskiLocalAtTarget.restrict (isFinite_mul D E) U.1)).2


theorem inclusion_comp_eq_subschemeι_J :
    Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫ ((D.I * E.I).subschemeι ≫ pullback.snd c t) =
      E.I.subschemeι ≫ pullback.snd c t := by
  rw [← Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι]


scoped instance isFinite_inclusion_comp_J :
    IsFinite (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫ ((D.I * E.I).subschemeι ≫ pullback.snd c t)) := by
  rw [inclusion_comp_eq_subschemeι_J]
  exact E.isFinite


scoped instance flat_inclusion_comp_J :
    Flat (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫ ((D.I * E.I).subschemeι ≫ pullback.snd c t)) := by
  rw [inclusion_comp_eq_subschemeι_J]
  exact E.flat

section exactJAction

noncomputable local instance exactAlgRJ : Algebra Rᵤ AJᵤ := algRJ D E U

noncomputable local instance exactModuleRJ : Module Rᵤ AJᵤ :=
  @Algebra.toModule Rᵤ AJᵤ _ _ (exactAlgRJ D E U)


theorem finite_AJ : Module.Finite Rᵤ AJᵤ := by
  haveI : IsAffine (U.1 : T.Opens) := U.2
  haveI : IsAffine ((Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
      ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ (U.1 : T.Opens)) :=
    U.2.preimage _
  have h := (hom_predicate_seam (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
      ((D.I * E.I).subschemeι ≫ pullback.snd c t)) U.1
    (fun {R S} g => (CommRingCat.Hom.hom g).Finite)).mp
    ((HasAffineProperty.iff_of_isAffine (P := @IsFinite)).mp
      (IsZariskiLocalAtTarget.restrict (isFinite_inclusion_comp_J D E) U.1)).2
  rw [← Scheme.Hom.app_eq_appLE] at h
  exact h


theorem flat_AJ : Module.Flat Rᵤ AJᵤ := by
  haveI : IsAffine (U.1 : T.Opens) := U.2
  haveI : IsAffine ((Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
      ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ (U.1 : T.Opens)) :=
    U.2.preimage _
  have h := (hom_predicate_seam (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
      ((D.I * E.I).subschemeι ≫ pullback.snd c t)) U.1
    (fun {R S} g => (CommRingCat.Hom.hom g).Flat)).mp
    ((HasRingHomProperty.iff_of_isAffine (P := @Flat)).mp
      (IsZariskiLocalAtTarget.restrict (flat_inclusion_comp_J D E) U.1))
  rw [← Scheme.Hom.app_eq_appLE] at h
  exact h


theorem rankAtStalk_AJ (x : PrimeSpectrum Rᵤ) : Module.rankAtStalk (R := Rᵤ) AJᵤ x = s := by
  have h := (forall_mem_finrank_eq_iff (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
      ((D.I * E.I).subschemeι ≫ pullback.snd c t)) U s).mp (fun y _ => by
    rw [inclusion_comp_eq_subschemeι_J]; exact E.finrank_eq y) x
  rw [← Scheme.Hom.app_eq_appLE] at h
  exact h

end exactJAction


theorem inclusion_comp_eq_subschemeι_I :
    Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I) ≫ ((D.I * E.I).subschemeι ≫ pullback.snd c t) =
      D.I.subschemeι ≫ pullback.snd c t := by
  rw [← Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι]


scoped instance isFinite_inclusion_comp_I :
    IsFinite (Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I) ≫ ((D.I * E.I).subschemeι ≫ pullback.snd c t)) := by
  rw [inclusion_comp_eq_subschemeι_I]
  exact D.isFinite


scoped instance flat_inclusion_comp_I :
    Flat (Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I) ≫ ((D.I * E.I).subschemeι ≫ pullback.snd c t)) := by
  rw [inclusion_comp_eq_subschemeι_I]
  exact D.flat


theorem finite_AI : Module.Finite Rᵤ AIᵤ := by
  haveI : IsAffine (U.1 : T.Opens) := U.2
  haveI : IsAffine ((Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I) ≫
      ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ (U.1 : T.Opens)) :=
    U.2.preimage _
  have h := (hom_predicate_seam (Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I) ≫
      ((D.I * E.I).subschemeι ≫ pullback.snd c t)) U.1
    (fun {R S} g => (CommRingCat.Hom.hom g).Finite)).mp
    ((HasAffineProperty.iff_of_isAffine (P := @IsFinite)).mp
      (IsZariskiLocalAtTarget.restrict (isFinite_inclusion_comp_I D E) U.1)).2
  rw [← Scheme.Hom.app_eq_appLE] at h
  exact h


theorem flat_AI : Module.Flat Rᵤ AIᵤ := by
  haveI : IsAffine (U.1 : T.Opens) := U.2
  haveI : IsAffine ((Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I) ≫
      ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ (U.1 : T.Opens)) :=
    U.2.preimage _
  have h := (hom_predicate_seam (Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I) ≫
      ((D.I * E.I).subschemeι ≫ pullback.snd c t)) U.1
    (fun {R S} g => (CommRingCat.Hom.hom g).Flat)).mp
    ((HasRingHomProperty.iff_of_isAffine (P := @Flat)).mp
      (IsZariskiLocalAtTarget.restrict (flat_inclusion_comp_I D E) U.1))
  rw [← Scheme.Hom.app_eq_appLE] at h
  exact h


theorem rankAtStalk_AI (x : PrimeSpectrum Rᵤ) : Module.rankAtStalk (R := Rᵤ) AIᵤ x = r := by
  have h := (forall_mem_finrank_eq_iff (Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I) ≫
      ((D.I * E.I).subschemeι ≫ pullback.snd c t)) U r).mp (fun y _ => by
    rw [inclusion_comp_eq_subschemeι_I]; exact D.finrank_eq y) x
  rw [← Scheme.Hom.app_eq_appLE] at h
  exact h


theorem finitePresentation_AI : Module.FinitePresentation Rᵤ AIᵤ :=
  haveI := finite_AI D E U
  haveI := flat_AI D E U
  Module.finitePresentation_of_rankAtStalk_eq AIᵤ r (rankAtStalk_AI D E U)


theorem projective_AI : Module.Projective Rᵤ AIᵤ :=
  haveI := flat_AI D E U
  haveI := finitePresentation_AI D E U
  Module.Flat.projective_of_finitePresentation


theorem inclusion_app_comp_algebraMap :
    ((Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I)).app
        (((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)).hom.comp (algebraMap Rᵤ Aᵤ) =
      algebraMap Rᵤ AIᵤ := by
  rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, Scheme.Hom.comp_app,
    ← Scheme.Hom.app_eq_appLE]
  rfl


noncomputable def πI : Aᵤ →ₐ[Rᵤ] AIᵤ :=
  AlgHom.mk' ((Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I)).app
      (((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)).hom
    (fun cc x => by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      exact congrArg (· * _) (DFunLike.congr_fun (inclusion_app_comp_algebraMap D E U) cc))


theorem πI_surjective : Function.Surjective (πI D E U) :=
  haveI : IsClosedImmersion (Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I)) :=
    isClosedImmersion_inclusion (mul_le_fst D.I E.I)
  (Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I)).app_surjective _ (U.2.preimage _)


noncomputable def kerπIEquiv : (RingHom.ker (πI D E U).toRingHom) ≃ₗ[Rᵤ]
    ↥(LinearMap.ker (πI D E U).toLinearMap) :=
  { toFun := fun x => ⟨x.1, x.2⟩
    invFun := fun x => ⟨x.1, x.2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }


theorem finite_kerπI : Module.Finite Rᵤ (RingHom.ker (πI D E U).toRingHom) :=
  haveI := finite_A D E U
  haveI := projective_AI D E U
  haveI := finite_ker (πI D E U).toLinearMap (πI_surjective D E U)
  Module.Finite.equiv (kerπIEquiv D E U).symm


end chartModules

end construction

end AnthropicDivisorSum

