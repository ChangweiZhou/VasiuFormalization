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

noncomputable section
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



variable (h : Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1))
local instance localizationClosedJ : IsClosedImmersion
    (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I)) := isClosedImmersion_inclusion _
local instance localizationClosedI : IsClosedImmersion
    (Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I)) := isClosedImmersion_inclusion _
local instance localizationAlgebra1 : Algebra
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
local instance hBloc : IsLocalization.Away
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

local instance localizationAlgebra2 : Algebra Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
    Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h) :=
  (((D.I * E.I).subscheme.presheaf.map (homOfLE
    ((D.I * E.I).subscheme.basicOpen_le h)).op).hom).toAlgebra
local instance hAloc : IsLocalization.Away h Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h) :=
  (U.2.preimage ((D.I * E.I).subschemeι ≫ pullback.snd c t)).isLocalization_basicOpen h

local instance localizationAlgebra3 : Algebra Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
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
local instance htower2 : IsScalarTower Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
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
local instance hBloc' : IsLocalization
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
  exact heq ▸ inferInstance
local instance hBmod : IsLocalizedModule (Submonoid.powers h)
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
  isLocalizedModule_iff_isLocalization.mpr inferInstance

theorem appLE_eq_zero_iff_of_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U W : Y.Opens) (V : X.Opens) (hv : V = f ⁻¹ᵁ U) (hw : W = U)
    (x : Γ(Y,W)) :
    (f.appLE U V hv.le).hom ((Y.presheaf.map (eqToHom hw.symm).op).hom x) = 0 ↔
      (f.app W).hom x = 0 := by
  have hcomp := f.map_appLE hv.le (eqToHom hw.symm).op
  have HH := hv.trans (congrArg (fun O => f ⁻¹ᵁ O) hw.symm)
  change (Y.presheaf.map (eqToHom hw.symm).op ≫ f.appLE U V hv.le).hom x = 0 ↔ _
  rw [hcomp,Scheme.Hom.appLE]
  change (X.presheaf.map (homOfLE _).op).hom ((f.app W).hom x) = 0 ↔ _
  beta_reduce at HH
  exact map_eq_zero_iff _ (presheaf_map_injective_of_eq HH _)

theorem quotient_restriction_annihilator
    {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    (q : R →+* A) (r : A →+* B) (p : B →+* C)
    (hq : Function.Surjective q) (hr : Function.Bijective r) (g : R)
    (hc : ∀ y, p (r (q y)) = 0 ↔ q (y*g) = 0) :
    (RingHom.ker p : Ideal B) = LinearMap.ker (LinearMap.toSpanSingleton B B (r (q g))) := by
  ext x
  obtain ⟨a,rfl⟩ := hr.2 x
  obtain ⟨y,rfl⟩ := hq a
  rw [RingHom.mem_ker,LinearMap.mem_ker,LinearMap.toSpanSingleton_apply,smul_eq_mul,hc]
  rw [← map_mul,← map_mul,map_eq_zero_iff _ hr.1]

theorem localized_kernel_span_of_chart
    (Wt : (pullback c t).affineOpens) (gt : Γ(pullback c t, Wt.1))
    (hkerWt : D.I.ideal Wt = Ideal.span {gt})
    (hDh : (D.I * E.I).subschemeι ⁻¹ᵁ Wt.1 = (D.I * E.I).subscheme.basicOpen h) :
    (RingHom.ker (πI D E U).toRingHom).localized'
      Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h) (Submonoid.powers h)
      (Algebra.linearMap
        Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1)
        Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h)) =
      Ideal.span {(((D.I * E.I).subscheme.presheaf.map (eqToHom hDh.symm).op).hom
        (((D.I * E.I).subschemeObjIso Wt).inv.hom
          (Ideal.Quotient.mk ((D.I * E.I).ideal Wt) gt)))} := by
  let VD : (D.I * E.I).subscheme.affineOpens :=
    ⟨((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1,
      U.2.preimage ((D.I * E.I).subschemeι ≫ pullback.snd c t)⟩
  let resh : Γ((D.I * E.I).subscheme, (D.I * E.I).subschemeι ⁻¹ᵁ Wt.1) ⟶
      Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h) :=
    (D.I * E.I).subscheme.presheaf.map (eqToHom hDh.symm).op
  let gq := ((D.I * E.I).subschemeObjIso Wt).inv.hom
    (Ideal.Quotient.mk ((D.I * E.I).ideal Wt) gt)
  let ghat := resh.hom gq
  have hsurjI := subschemeObjIso_inv_mk_surjective (D.I * E.I) Wt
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

theorem localized_principal_middle (W : (pullback c t).affineOpens)
    (hWle : W.1 ≤ (pullback.snd c t) ⁻¹ᵁ U.1)
    (g : Γ(pullback c t, W.1)) (hgnzd : g ∈ nonZeroDivisors Γ(pullback c t, W.1))
    (hgspan : D.I.ideal W = Ideal.span {g})
    (hhle : (D.I * E.I).subscheme.basicOpen h ≤ (D.I * E.I).subschemeι ⁻¹ᵁ W.1) : Nonempty (Γ(E.I.subscheme,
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
      Ideal.span {(((pullback c t).presheaf.map (homOfLE
        ((pullback c t).basicOpen_le htil)).op).hom g)} := by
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

  have h𝔟 := localized_kernel_span_of_chart D E U h Wt gt hkerWt hDh

  have hreshB : ∀ x' : Γ((D.I * E.I).subscheme, (D.I * E.I).subschemeι ⁻¹ᵁ Wt.1),
      πB' (resh.hom x') = 0 ↔
        ((Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I)).app
          ((D.I * E.I).subschemeι ⁻¹ᵁ Wt.1)).hom x' = 0 := by
    intro x'
    exact appLE_eq_zero_iff_of_eq
      (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I))
      _ _ _ hopen hDh x'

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
    apply quotient_restriction_annihilator
      (((D.I * E.I).subschemeObjIso Wt).inv.hom.comp
        (Ideal.Quotient.mk ((D.I * E.I).ideal Wt)))
      resh.hom πB'.toRingHom hsurjI ⟨hreshinj,hreshsurj⟩ gt
    intro y
    change πB' (resh.hom (((D.I * E.I).subschemeObjIso Wt).inv.hom
      (Ideal.Quotient.mk ((D.I * E.I).ideal Wt) y))) = 0 ↔ _
    rw [hreshB,inclusion_app_mk_eq_zero_iff (mul_le_snd D.I E.I) Wt y,hJiff]
    change _ ↔ ((D.I * E.I).subschemeObjIso Wt).inv.hom
      (Ideal.Quotient.mk ((D.I * E.I).ideal Wt) (y*gt)) = 0
    rw [map_eq_zero_iff _ hisoIinj,Ideal.Quotient.eq_zero_iff_mem]


  exact ⟨eQuot.symm.toLinearEquiv ≪≫ₗ
    ((Submodule.quotEquivOfEq _ _ hK ≪≫ₗ
      (LinearMap.toSpanSingleton Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h)
        Γ((D.I * E.I).subscheme, (D.I * E.I).subscheme.basicOpen h) ghat).quotKerEquivRange ≪≫ₗ
      LinearEquiv.ofEq _ _ ((LinearMap.span_singleton_eq_range _ _ ghat).symm.trans
        h𝔟.symm)).restrictScalars
      Γ((D.I * E.I).subscheme, ((D.I * E.I).subschemeι ≫ pullback.snd c t) ⁻¹ᵁ U.1))⟩

theorem localized_equiv_of_principal_chart (W : (pullback c t).affineOpens)
    (hWle : W.1 ≤ (pullback.snd c t) ⁻¹ᵁ U.1)
    (g : Γ(pullback c t, W.1)) (hgnzd : g ∈ nonZeroDivisors Γ(pullback c t, W.1))
    (hgspan : D.I.ideal W = Ideal.span {g})
    (hhle : (D.I * E.I).subscheme.basicOpen h ≤ (D.I * E.I).subschemeι ⁻¹ᵁ W.1) :
    Nonempty (LocalizedModule (Submonoid.powers h) AJᵤ ≃ₗ[Aᵤ]
      LocalizedModule (Submonoid.powers h) (RingHom.ker (πI D E U).toRingHom)) := by
  have middle := localized_principal_middle D E U h W hWle g hgnzd hgspan hhle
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
  exact ⟨h,hzh,localized_equiv_of_principal_chart D E U h W hWle g hgnzd hgspan hhle⟩

end chartModules
end construction
end AnthropicDivisorSum

#print axioms AnthropicDivisorSum.localized_principal_middle
#print axioms AnthropicDivisorSum.localized_equiv_of_principal_chart
#print axioms AnthropicDivisorSum.exists_basicOpen_localizedModule_equiv

#print axioms AnthropicDivisorSum.localized_kernel_span_of_chart

#print axioms AnthropicDivisorSum.appLE_eq_zero_iff_of_eq
#print axioms AnthropicDivisorSum.quotient_restriction_annihilator
