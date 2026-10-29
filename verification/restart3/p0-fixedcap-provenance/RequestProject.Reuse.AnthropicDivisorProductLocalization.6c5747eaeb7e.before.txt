/-
Copyright 2026 Anthropic, PBC.
Released under Apache-2.0; see RequestProject/Reuse/Anthropic/LICENSE and NOTICE.
Adapted from P2M/Sol/S_AlgebraicGeometry_RelEffCartierDiv_exists_I_eq_mul.lean
at upstream commit 6e837e75355538c7f80bab5b956861e86c4eacc2.
Modified 2026-10-09: made invertibility of the first divisor an explicit Fact hypothesis. This avoids the general divisor-removal and faithfully-flat Cartier descent closure. Interfaces and comparison proofs adapted for Lean 4.28 using explicit generic/category lemmas, while preserving the divisor construction; modules separate the basic comparisons, geometry, chart modules, localization, and final product.
-/
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import RequestProject.Reuse.AnthropicDivisorProductCharts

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



set_option maxHeartbeats 6400000 in

theorem exists_basicOpen_localizedModule_equiv (z : (D.I * E.I).subscheme)
    (hz : z ∈ ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1) :
    ∃ h : Aᵤ, z ∈ (D.I * E.I).subscheme.basicOpen h ∧
      Nonempty (LocalizedModule (Submonoid.powers h) AJᵤ ≃ₗ[Aᵤ]
        LocalizedModule (Submonoid.powers h) (RingHom.ker (πI D E U).toRingHom)) := by
  haveI hCIE : IsClosedImmersion
      (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I)) :=
    isClosedImmersion_inclusion _
  haveI hCI𝔞 : IsClosedImmersion (Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I)) :=
    isClosedImmersion_inclusion (mul_le_fst D.I E.I)

  have hx : ((D.I * E.I).subschemeι.base z : ↥(pullback c t)) ∈
      (pullback.snd c t) ⁻¹ᵁ (U.1 : T.Opens) := hz
  obtain ⟨W, hxW, hWle, g, hgnzd, hgspan⟩ :=
    exists_affineOpen_le_span_nonZeroDivisor D (V₀ := (pullback.snd c t) ⁻¹ᵁ U.1) hx

  obtain ⟨h, hhle, hzh⟩ := (U.2.preimage ((D.I * E.I).subschemeι ≫ pullback.snd c t) :
      IsAffineOpen _).exists_basicOpen_le
    (V := (D.I * E.I).subschemeι ⁻¹ᵁ W.1) ⟨z, hxW⟩ hz
  have hgood : Nonempty (LocalizedModule (Submonoid.powers h)
      Γ(E.I.subscheme,
        (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
          ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) ≃ₗ[Γ((D.I * E.I).subscheme,
        ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)]
      LocalizedModule (Submonoid.powers h) (RingHom.ker (πI D E U).toRingHom)) := by

    letI : Algebra
        Γ(E.I.subscheme,
          (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
            ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1)
        Γ(E.I.subscheme,
          E.I.subscheme.basicOpen
            (algebraMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
              Γ(E.I.subscheme,
                (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
                  ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) h)) :=
      ((E.I.subscheme.presheaf.map (homOfLE
        (E.I.subscheme.basicOpen_le _)).op).hom).toAlgebra
    haveI hBloc : IsLocalization.Away
        (algebraMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
          Γ(E.I.subscheme,
            (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
              ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) h)
        Γ(E.I.subscheme,
          E.I.subscheme.basicOpen
            (algebraMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
              Γ(E.I.subscheme,
                (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
                  ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) h)) :=
      (U.2.preimage (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
        ((D.I * E.I).subschemeι ≫ pullback.snd c t))).isLocalization_basicOpen _

    letI : Algebra Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
        Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h) :=
      (((D.I * E.I).subscheme.presheaf.map (homOfLE
        ((D.I * E.I).subscheme.basicOpen_le h)).op).hom).toAlgebra
    haveI hAloc : IsLocalization.Away h Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h) :=
      (U.2.preimage ((D.I * E.I).subschemeι ≫ pullback.snd c t)).isLocalization_basicOpen h

    letI : Algebra Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
        Γ(E.I.subscheme,
          E.I.subscheme.basicOpen
            (algebraMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
              Γ(E.I.subscheme,
                (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
                  ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) h)) :=
      ((algebraMap Γ(E.I.subscheme,
          (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
            ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1)
          Γ(E.I.subscheme,
          E.I.subscheme.basicOpen
            (algebraMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
              Γ(E.I.subscheme,
                (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
                  ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) h))).comp
        (algebraMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
          Γ(E.I.subscheme,
          (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
            ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1))).toAlgebra
    haveI htower2 : IsScalarTower Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
        Γ(E.I.subscheme,
          (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
            ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1)
        Γ(E.I.subscheme,
          E.I.subscheme.basicOpen
            (algebraMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
              Γ(E.I.subscheme,
                (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
                  ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) h)) :=
      IsScalarTower.of_algebraMap_eq' rfl
    haveI hBloc' : IsLocalization
        (Algebra.algebraMapSubmonoid Γ(E.I.subscheme,
          (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
            ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1)
          (Submonoid.powers h))
        Γ(E.I.subscheme,
          E.I.subscheme.basicOpen
            (algebraMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
              Γ(E.I.subscheme,
                (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
                  ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) h)) := by
      have heq : Algebra.algebraMapSubmonoid Γ(E.I.subscheme,
          (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
            ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1)
          (Submonoid.powers h) = Submonoid.powers (algebraMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
            Γ(E.I.subscheme,
          (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
            ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) h) :=
        Submonoid.map_powers _ _
      exact heq ▸ hBloc
    haveI hBmod : IsLocalizedModule (Submonoid.powers h)
        (IsScalarTower.toAlgHom Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
          Γ(E.I.subscheme,
          (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
            ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1)
          Γ(E.I.subscheme,
          E.I.subscheme.basicOpen
            (algebraMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
              Γ(E.I.subscheme,
                (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
                  ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) h))).toLinearMap :=
      isLocalizedModule_iff_isLocalization.mpr hBloc'

    have middle : Nonempty (Γ(E.I.subscheme,
          E.I.subscheme.basicOpen
            (algebraMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
              Γ(E.I.subscheme,
                (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
                  ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) h)) ≃ₗ[Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)]
        ↥((RingHom.ker (πI D E U).toRingHom).localized'
          Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h) (Submonoid.powers h)
          (Algebra.linearMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
            Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h)))) := by

      have hopen : E.I.subscheme.basicOpen
          (algebraMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
            Γ(E.I.subscheme,
          (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
            ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) h) =
          Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ⁻¹ᵁ
            ((D.I * E.I).subscheme.basicOpen h) := by
        rw [Scheme.preimage_basicOpen, RingHom.algebraMap_toAlgebra,
          ← Scheme.Hom.app_eq_appLE]
        rfl
      have hsurjB' : Function.Surjective
          ((Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I)).appLE
            ((D.I * E.I).subscheme.basicOpen h)
            (E.I.subscheme.basicOpen
              (algebraMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
                Γ(E.I.subscheme,
          (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
            ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) h)) hopen.le) := by
        have hs := (Scheme.IdealSheafData.inclusion
          (mul_le_snd D.I E.I)).app_surjective ((D.I * E.I).subscheme.basicOpen h)
          ((U.2.preimage ((D.I * E.I).subschemeι ≫ pullback.snd c t)).basicOpen h)
        rw [Scheme.Hom.app_eq_appLE] at hs
        exact ((Scheme.IdealSheafData.inclusion
          (mul_le_snd D.I E.I)).appLE_congr _ rfl hopen.symm
          (fun f => Function.Surjective f)).mp hs

      have hsq : (D.I * E.I).subscheme.presheaf.map (homOfLE
            ((D.I * E.I).subscheme.basicOpen_le h)).op ≫
          (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I)).appLE
            ((D.I * E.I).subscheme.basicOpen h)
            (E.I.subscheme.basicOpen
              (algebraMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
                Γ(E.I.subscheme,
          (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
            ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) h)) hopen.le =
          (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I)).appLE
            (((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
            ((Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
              ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) le_rfl ≫
          E.I.subscheme.presheaf.map (homOfLE (by
            rw [hopen]
            exact Scheme.Hom.preimage_mono _ ((D.I * E.I).subscheme.basicOpen_le h))).op := by
        rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

      set πB' : Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h) →ₐ[Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)]
          Γ(E.I.subscheme,
            E.I.subscheme.basicOpen
              (algebraMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
                Γ(E.I.subscheme,
          (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
            ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) h)) :=
        AlgHom.mk' ((Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I)).appLE
            ((D.I * E.I).subscheme.basicOpen h)
            (E.I.subscheme.basicOpen
              (algebraMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
                Γ(E.I.subscheme,
          (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
            ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) h)) hopen.le).hom
          (fun a x => by
            rw [Algebra.smul_def, map_mul, Algebra.smul_def]
            exact congrArg (· * _)
              (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hsq) a))
        with hπB'
      have eQuot := Ideal.quotientKerAlgEquivOfSurjective (f := πB') hsurjB'

      have hWD : (D.I * E.I).subschemeι ⁻¹ᵁ W.1 ≤
          ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1 :=
        Scheme.Hom.preimage_mono _ hWle
      obtain ⟨htil, hhtil⟩ := (D.I * E.I).subschemeι.app_surjective W.1 W.2
        (((D.I * E.I).subscheme.presheaf.map (homOfLE hWD).op).hom h)
      have hDh : (D.I * E.I).subschemeι ⁻¹ᵁ ((pullback c t).basicOpen htil) =
          (D.I * E.I).subscheme.basicOpen h := by
        rw [Scheme.preimage_basicOpen, hhtil, Scheme.basicOpen_res]
        exact inf_eq_right.mpr hhle

      have hkerWt : D.I.ideal ((pullback c t).affineBasicOpen htil) =
          Ideal.span {((pullback c t).presheaf.map (homOfLE
            ((pullback c t).basicOpen_le htil)).op).hom g} := by
        rw [← D.I.map_ideal_basicOpen W htil, hgspan, Ideal.map_span,
          Set.image_singleton]

      let Wt : (pullback c t).affineOpens := (pullback c t).affineBasicOpen htil
      let gt : Γ(pullback c t, Wt.1) :=
        ((pullback c t).presheaf.map (homOfLE ((pullback c t).basicOpen_le htil)).op).hom g
      have hgtnzd : gt ∈ nonZeroDivisors Γ(pullback c t, Wt.1) :=
        map_mem_nonZeroDivisors_basicOpen W htil hgnzd
      let VD : (D.I * E.I).subscheme.affineOpens :=
        ⟨((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1,
          U.2.preimage ((D.I * E.I).subschemeι ≫ pullback.snd c t)⟩

      let resh : Γ((D.I * E.I).subscheme, (D.I * E.I).subschemeι ⁻¹ᵁ Wt.1) ⟶
          Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h) :=
        (D.I * E.I).subscheme.presheaf.map (eqToHom hDh.symm).op
      have hreshinj : Function.Injective resh.hom :=
        presheaf_map_injective_of_eq hDh.symm _
      have hreshsurj : Function.Surjective resh.hom :=
        (ConcreteCategory.bijective_of_isIso resh).2
      have hsurjI := subschemeObjIso_inv_mk_surjective (D.I * E.I) Wt
      have hisoIinj : Function.Injective ((D.I * E.I).subschemeObjIso Wt).inv.hom :=
        (ConcreteCategory.bijective_of_isIso ((D.I * E.I).subschemeObjIso Wt).inv).1
      let gq : Γ((D.I * E.I).subscheme, (D.I * E.I).subschemeι ⁻¹ᵁ Wt.1) :=
        ((D.I * E.I).subschemeObjIso Wt).inv.hom (Ideal.Quotient.mk ((D.I * E.I).ideal Wt) gt)
      let ghat : Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h) := resh.hom gq

      have h𝔟 : (RingHom.ker (πI D E U).toRingHom).localized'
            Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h) (Submonoid.powers h)
            (Algebra.linearMap
              Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
              Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h)) =
          Ideal.span {ghat} := by
        have hkerC : RingHom.ker (πI D E U).toRingHom =
            (Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I)).ker.ideal VD := by
          rw [Scheme.Hom.ker_apply]
          rfl

        have e1 : (RingHom.ker (πI D E U).toRingHom).localized'
              Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h) (Submonoid.powers h)
              (Algebra.linearMap
                Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
                Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h)) =
            (Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I)).ker.ideal
              ((D.I * E.I).subscheme.affineBasicOpen (U := VD) h) := by
          rw [Submodule.localized'_eq_span,
            ← (Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I)).ker.map_ideal_basicOpen VD h, hkerC]
          rfl

        have e2 : (Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I)).ker.ideal
            ⟨(D.I * E.I).subschemeι ⁻¹ᵁ Wt.1, Wt.2.preimage (D.I * E.I).subschemeι⟩ = Ideal.span {gq} := by
          rw [Scheme.Hom.ker_apply]
          apply le_antisymm
          · intro x' hx'
            obtain ⟨y, rfl⟩ := hsurjI x'
            have hy := (inclusion_app_mk_eq_zero_iff (mul_le_fst D.I E.I) Wt y).mp hx'
            rw [hkerWt] at hy
            obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
            show ((D.I * E.I).subschemeObjIso Wt).inv.hom (Ideal.Quotient.mk _ (a * gt)) ∈ _
            rw [map_mul, map_mul]
            exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
          · rw [Ideal.span_singleton_le_iff_mem]
            refine (inclusion_app_mk_eq_zero_iff (mul_le_fst D.I E.I) Wt gt).mpr ?_
            rw [hkerWt]
            exact Ideal.mem_span_singleton_self _
        have e3 : (Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I)).ker.ideal
            ((D.I * E.I).subscheme.affineBasicOpen (U := VD) h) = Ideal.span {ghat} := by
          rw [← (Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I)).ker.map_ideal'
              (U := (D.I * E.I).subscheme.affineBasicOpen (U := VD) h)
              (V := ⟨(D.I * E.I).subschemeι ⁻¹ᵁ Wt.1, Wt.2.preimage (D.I * E.I).subschemeι⟩)
              (eqToHom hDh.symm).op,
            e2, Ideal.map_span, Set.image_singleton]
          rfl
        exact e1.trans e3

      have hreshB : ∀ x' : Γ((D.I * E.I).subscheme, (D.I * E.I).subschemeι ⁻¹ᵁ Wt.1),
          πB' (resh.hom x') = 0 ↔
            ((Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I)).app
              ((D.I * E.I).subschemeι ⁻¹ᵁ Wt.1)).hom x' = 0 := by
        intro x'
        have hcomp := (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I)).map_appLE
          hopen.le (eqToHom hDh.symm).op
        have HH := hopen.trans (congrArg (fun O => (Scheme.IdealSheafData.inclusion
          (mul_le_snd D.I E.I)) ⁻¹ᵁ O) hDh.symm)
        change ((D.I * E.I).subscheme.presheaf.map (eqToHom hDh.symm).op ≫
          (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I)).appLE _ _
            hopen.le).hom x' = 0 ↔ _
        rw [hcomp, Scheme.Hom.appLE]
        change (E.I.subscheme.presheaf.map (homOfLE _).op).hom
          (((Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I)).app _).hom x') = 0 ↔ _
        beta_reduce at HH
        exact map_eq_zero_iff _ (presheaf_map_injective_of_eq HH _)
      have hJiff : ∀ y : Γ(pullback c t, Wt.1),
          y ∈ E.I.ideal Wt ↔ y * gt ∈ (D.I * E.I).ideal Wt := by
        intro y
        rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hkerWt]
        exact (mul_mem_span_singleton_mul_iff hgtnzd (E.I.ideal Wt) y).symm
      have hleWt : (D.I * E.I).ideal Wt ≤ E.I.ideal Wt :=
        Scheme.IdealSheafData.le_def.mp (mul_le_snd D.I E.I) Wt
      have hK : (RingHom.ker πB'.toRingHom : Ideal Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h)) =
          LinearMap.ker (LinearMap.toSpanSingleton Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h)
            Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h) ghat) := by
        ext x
        obtain ⟨x', rfl⟩ := hreshsurj x
        obtain ⟨y, rfl⟩ := hsurjI x'
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul, RingHom.mem_ker]
        change πB' (resh.hom _) = 0 ↔ _
        rw [hreshB, inclusion_app_mk_eq_zero_iff (mul_le_snd D.I E.I) Wt y, hJiff,
          show ghat = resh.hom (((D.I * E.I).subschemeObjIso Wt).inv.hom
            (Ideal.Quotient.mk ((D.I * E.I).ideal Wt) gt)) from rfl,
          ← map_mul, map_eq_zero_iff _ hreshinj, ← map_mul,
          map_eq_zero_iff _ hisoIinj, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]

      exact ⟨eQuot.symm.toLinearEquiv ≪≫ₗ
        ((Submodule.quotEquivOfEq _ _ hK ≪≫ₗ
          (LinearMap.toSpanSingleton Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h)
            Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h) ghat).quotKerEquivRange ≪≫ₗ
          LinearEquiv.ofEq _ _ ((LinearMap.span_singleton_eq_range _ _ ghat).symm.trans
            h𝔟.symm)).restrictScalars
          Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1))⟩
    have eB : LocalizedModule (Submonoid.powers h)
        Γ(E.I.subscheme,
          (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
            ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) ≃ₗ[Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)]
        Γ(E.I.subscheme,
          E.I.subscheme.basicOpen
            (algebraMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
              Γ(E.I.subscheme,
                (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
                  ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) h)) :=
      IsLocalizedModule.iso (Submonoid.powers h)
        (IsScalarTower.toAlgHom Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
          Γ(E.I.subscheme,
          (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
            ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1)
          Γ(E.I.subscheme,
          E.I.subscheme.basicOpen
            (algebraMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
              Γ(E.I.subscheme,
                (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) ≫
                  ((D.I * E.I).subschemeι ≫ pullback.snd c t)) ⁻¹ᵁ U.1) h))).toLinearMap
    have e𝔞 : LocalizedModule (Submonoid.powers h) (RingHom.ker (πI D E U).toRingHom) ≃ₗ[Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)]
        ↥((RingHom.ker (πI D E U).toRingHom).localized'
          Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h) (Submonoid.powers h)
          (Algebra.linearMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
            Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h))) :=
      IsLocalizedModule.iso (Submonoid.powers h)
        ((RingHom.ker (πI D E U).toRingHom).toLocalized'
          Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h) (Submonoid.powers h)
          (Algebra.linearMap Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
            Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h)))
    exact ⟨eB.trans ((Classical.choice middle).trans e𝔞.symm)⟩
  exact ⟨h, hzh, hgood⟩


end chartModules

end construction

end AnthropicDivisorSum

