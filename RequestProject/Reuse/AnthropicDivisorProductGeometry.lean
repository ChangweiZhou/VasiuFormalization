/-
Copyright 2026 Anthropic, PBC.
Released under Apache-2.0; see RequestProject/Reuse/Anthropic/LICENSE and NOTICE.
Adapted from P2M/Sol/S_AlgebraicGeometry_RelEffCartierDiv_exists_I_eq_mul.lean
at upstream commit 6e837e75355538c7f80bab5b956861e86c4eacc2.
Modified 2026-10-09: made invertibility of the first divisor an explicit Fact hypothesis. This avoids the general divisor-removal and faithfully-flat Cartier descent closure. Interfaces and comparison proofs adapted for Lean 4.28 using explicit generic/category lemmas, while preserving the divisor construction; modules separate the basic comparisons, geometry, chart modules, localization, and final product.
-/
import RequestProject.Reuse.AnthropicDivisorProductBasics

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AnthropicDivisorSum

section generic

open AlgebraicGeometry.Scheme


theorem eval_five_comp {A B C D E F : CommRingCat.{u}}
    (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E) (e : E ⟶ F) (f : A ⟶ F)
    (h : a ≫ (b ≫ ((c ≫ d) ≫ e)) = f) (x : A) :
    (d ≫ e).hom (c.hom (b.hom (a.hom x))) = f.hom x :=
  congrArg (fun g : A ⟶ F => g.hom x) h


theorem inclusion_preimage_eq {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (W : X.affineOpens) : J.subschemeι ⁻¹ᵁ W.1 =
      Scheme.IdealSheafData.inclusion h ⁻¹ᵁ (I.subschemeι ⁻¹ᵁ W.1) := by
  rw [← Scheme.IdealSheafData.inclusion_subschemeι h]
  rfl


noncomputable def inclusionToQuotient {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (W : X.affineOpens) :
    Γ(J.subscheme, Scheme.IdealSheafData.inclusion h ⁻¹ᵁ (I.subschemeι ⁻¹ᵁ W.1)) ⟶
      CommRingCat.of (Γ(X, W.1) ⧸ J.ideal W) :=
  J.subscheme.presheaf.map (eqToHom (inclusion_preimage_eq h W)).op ≫
    (J.subschemeObjIso W).hom


theorem inclusionToQuotient_apply_mk {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (W : X.affineOpens) (y : Γ(X, W.1)) :
    (inclusionToQuotient h W).hom
      (((Scheme.IdealSheafData.inclusion h).app (I.subschemeι ⁻¹ᵁ W.1)).hom
        ((I.subschemeObjIso W).inv.hom (Ideal.Quotient.mk (I.ideal W) y))) =
      Ideal.Quotient.mk (J.ideal W) y := by
  have result : (inclusionToQuotient h W).hom
      (((Scheme.IdealSheafData.inclusion h).app (I.subschemeι ⁻¹ᵁ W.1)).hom
        ((I.subschemeObjIso W).inv.hom (Ideal.Quotient.mk (I.ideal W) y))) =
      Ideal.Quotient.mk (J.ideal W) y :=
    eval_five_comp (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal W)))
      (I.subschemeObjIso W).inv
      ((Scheme.IdealSheafData.inclusion h).app (I.subschemeι ⁻¹ᵁ W.1))
      (J.subscheme.presheaf.map (eqToHom (inclusion_preimage_eq h W)).op)
      (J.subschemeObjIso W).hom (CommRingCat.ofHom (Ideal.Quotient.mk (J.ideal W)))
      (mk_subschemeObjIso_inclusion_appLE h W) y
  exact result


theorem inclusionToQuotient_injective {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (W : X.affineOpens) : Function.Injective (inclusionToQuotient h W).hom := by
  change Function.Injective ((J.subschemeObjIso W).hom.hom.comp
    (J.subscheme.presheaf.map (eqToHom (inclusion_preimage_eq h W)).op).hom)
  exact (ConcreteCategory.bijective_of_isIso (J.subschemeObjIso W).hom).1.comp
    (presheaf_map_injective_of_eq (inclusion_preimage_eq h W)
      (eqToHom (inclusion_preimage_eq h W)).op)


theorem inclusion_app_mk_eq_zero_iff {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (W : X.affineOpens) (y : Γ(X, W.1)) :
    ((Scheme.IdealSheafData.inclusion h).app (I.subschemeι ⁻¹ᵁ W.1)).hom
        ((I.subschemeObjIso W).inv.hom (Ideal.Quotient.mk (I.ideal W) y)) = 0 ↔
      y ∈ J.ideal W :=
  eq_zero_iff_mem_of_injective (J.ideal W) (inclusionToQuotient h W).hom
    (inclusionToQuotient_injective h W) _ y (inclusionToQuotient_apply_mk h W y)


theorem subschemeObjIso_inv_mk_surjective {X : Scheme.{u}} (I : X.IdealSheafData)
    (W : X.affineOpens) :
    Function.Surjective fun y : Γ(X, W.1) =>
      (I.subschemeObjIso W).inv.hom (Ideal.Quotient.mk (I.ideal W) y) :=
  (ConcreteCategory.bijective_of_isIso (I.subschemeObjIso W).inv).2.comp
    Ideal.Quotient.mk_surjective


theorem forall_finrank_eq_iff_of_isAffine {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (g : X ⟶ Y) [Flat g] [IsFinite g] (n : ℕ) :
    (∀ y : Y, g.finrank y = n) ↔
      ∀ x : PrimeSpectrum Γ(Y, ⊤), g.appTop.hom.finrank x = n := by
  have hfl : g.appTop.hom.Flat := g.flat_appTop
  have hfi : g.appTop.hom.Finite := g.finite_appTop
  haveI : Flat (Spec.map g.appTop) := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr hfl
  haveI : IsFinite (Spec.map g.appTop) := (IsFinite.SpecMap_iff _).mpr hfi
  have H : IsPullback X.isoSpec.hom g (Spec.map g.appTop) Y.isoSpec.hom :=
    IsPullback.of_horiz_isIso ⟨Scheme.isoSpec_hom_naturality g⟩
  have key : ∀ y, g.finrank y = g.appTop.hom.finrank (Y.isoSpec.hom y) := fun y => by
    rw [← Scheme.Hom.finrank_SpecMap_eq_finrank hfi hfl,
      Scheme.Hom.finrank_of_isPullback _ _ _ _ H y]
  simp_rw [key]
  exact (Y.isoSpec.hom.homeomorph.surjective.forall
    (p := fun x => g.appTop.hom.finrank x = n)).symm


theorem forall_mem_finrank_eq_iff {Z Y : Scheme.{u}} (q : Z ⟶ Y) [Flat q] [IsFinite q]
    (U : Y.affineOpens) (n : ℕ) :
    (∀ s ∈ U.1, q.finrank s = n) ↔
      ∀ x : PrimeSpectrum Γ(Y, U.1), (q.appLE U.1 (q ⁻¹ᵁ U.1) le_rfl).hom.finrank x = n := by
  haveI : IsAffine (U.1 : Y.Opens) := U.2
  haveI : IsAffine (q ⁻¹ᵁ U.1) := U.2.preimage q
  haveI : Flat (q ∣_ U.1) := IsZariskiLocalAtTarget.restrict ‹Flat q› U.1
  haveI : IsFinite (q ∣_ U.1) := IsZariskiLocalAtTarget.restrict ‹IsFinite q› U.1
  have h1 : (∀ s ∈ U.1, q.finrank s = n) ↔ ∀ y : U.1, (q ∣_ U.1).finrank y = n := by
    rw [Subtype.forall]
    refine forall₂_congr fun s hs => ?_
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_morphismRestrict q U.1).flip ⟨s, hs⟩]
    rfl
  exact h1.trans ((forall_finrank_eq_iff_of_isAffine (q ∣_ U.1) n).trans
    (hom_predicate_seam q U.1
      (fun {R S} φ => ∀ x : PrimeSpectrum R, (CommRingCat.Hom.hom φ).finrank x = n)))


theorem mul_le_fst {X : Scheme.{u}} (I J : X.IdealSheafData) : I * J ≤ I :=
  Scheme.IdealSheafData.le_def.mpr fun U => by
    rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
    exact Ideal.mul_le_left (I := I.ideal U) (J := J.ideal U)


theorem mul_le_snd {X : Scheme.{u}} (I J : X.IdealSheafData) : I * J ≤ J :=
  Scheme.IdealSheafData.le_def.mpr fun U => by
    rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
    exact Ideal.mul_le_right (I := I.ideal U) (J := J.ideal U)


theorem map_mem_nonZeroDivisors_basicOpen {X : Scheme.{u}} (V : X.affineOpens) (f : Γ(X, V.1))
    {g : Γ(X, V.1)} (hg : g ∈ nonZeroDivisors Γ(X, V.1)) :
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom g ∈
      nonZeroDivisors Γ(X, X.basicOpen f) := by
  haveI := V.2.isLocalization_basicOpen f
  exact IsLocalization.nonZeroDivisors_le_comap (M := .powers f) (S := Γ(X, X.basicOpen f)) hg

end generic

section construction

open AlgebraicGeometry.Scheme

variable {C S₀ : Scheme.{u}} {c : C ⟶ S₀}
  [IsSeparated c] [SmoothOfRelativeDimension 1 c]
  {T : Scheme.{u}} {t : T ⟶ S₀}


theorem exists_affineOpen_eq_span_nonZeroDivisor {r : ℕ} (D : RelEffCartierDiv c r t) [Fact D.I.IsInvertible]
    (x : ↥(pullback c t)) :
    ∃ U : (pullback c t).affineOpens, x ∈ U.1 ∧
      ∃ g ∈ nonZeroDivisors Γ(pullback c t, U.1), D.I.ideal U = Ideal.span {g} := by
  obtain ⟨U, u, hxu, g, hg, hU⟩ := (Fact.out : D.I.IsInvertible) x
  exact ⟨(pullback c t).affineBasicOpen u, hxu, g, hg, hU⟩


theorem exists_affineOpen_le_span_nonZeroDivisor {r : ℕ} (D : RelEffCartierDiv c r t) [Fact D.I.IsInvertible]
    {V₀ : TopologicalSpace.Opens ↥(pullback c t)} {x : ↥(pullback c t)} (hx : x ∈ V₀) :
    ∃ W : (pullback c t).affineOpens, x ∈ W.1 ∧ W.1 ≤ V₀ ∧
      ∃ g ∈ nonZeroDivisors Γ(pullback c t, W.1),
        D.I.ideal W = Ideal.span {g} := by
  obtain ⟨V, hxV, g, hgnzd, hg⟩ := exists_affineOpen_eq_span_nonZeroDivisor D x
  obtain ⟨f, hle, hxf⟩ := V.2.exists_basicOpen_le (V := V₀ ⊓ V.1) ⟨x, hx, hxV⟩ hxV
  letI := ((pullback c t).presheaf.map
    (homOfLE <| (pullback c t).basicOpen_le f).op).hom.toAlgebra
  haveI hloc : IsLocalization.Away f Γ(pullback c t, (pullback c t).basicOpen f) :=
    V.2.isLocalization_basicOpen f
  refine ⟨(pullback c t).affineBasicOpen f, hxf, hle.trans inf_le_left,
    algebraMap Γ(pullback c t, V.1) Γ(pullback c t, (pullback c t).basicOpen f) g, ?_, ?_⟩
  ·
    have hreg : IsSMulRegular Γ(pullback c t, V.1) g := fun a b hab => by
      have h0 : (a - b) * g = 0 := by
        rw [sub_mul, sub_eq_zero]
        simpa [smul_eq_mul, mul_comm] using! hab
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hgnzd).2 _ h0)
    have hreg' := hreg.of_isLocalization
      Γ(pullback c t, (pullback c t).basicOpen f) (Submonoid.powers f)
    have hcancel : ∀ y,
        y * algebraMap Γ(pullback c t, V.1)
          Γ(pullback c t, (pullback c t).basicOpen f) g = 0 → y = 0 := fun y hy => by
      have h2 : algebraMap Γ(pullback c t, V.1)
            Γ(pullback c t, (pullback c t).basicOpen f) g • y =
          algebraMap Γ(pullback c t, V.1)
            Γ(pullback c t, (pullback c t).basicOpen f) g • (0 : Γ(pullback c t,
              (pullback c t).basicOpen f)) := by
        simpa [smul_eq_mul, mul_comm] using! hy
      exact hreg' h2
    exact mem_nonZeroDivisors_iff.mpr
      ⟨fun y hy => hcancel y (by rwa [mul_comm] at hy), hcancel⟩
  ·
    rw [← D.I.map_ideal_basicOpen V f, hg, Ideal.map_span,
      Set.image_singleton]
    rfl


theorem isFinite_mul {r s : ℕ} (D : RelEffCartierDiv c r t) (E : RelEffCartierDiv c s t) :
    IsFinite ((D.I * E.I).subschemeι ≫ pullback.snd c t) := by
  haveI := D.isFinite
  haveI := E.isFinite
  haveI := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
  haveI : SmoothOfRelativeDimension 1 (pullback.snd c t) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  haveI : Smooth (pullback.snd c t) :=
    SmoothOfRelativeDimension.smooth (n := 1) (f := pullback.snd c t)
  haveI : LocallyOfFiniteType (pullback.snd c t) := inferInstance
  let pK := (D.I * E.I).subschemeι ≫ pullback.snd c t

  let cov : (D.I.subscheme ⨿ E.I.subscheme) ⟶ (D.I * E.I).subscheme :=
    coprod.desc (Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I))
      (Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I))
  have hcov : cov ≫ pK =
      coprod.desc (D.I.subschemeι ≫ pullback.snd c t) (E.I.subschemeι ≫ pullback.snd c t) := by
    ext1 <;> simp [cov, pK]
  haveI : IsFinite (cov ≫ pK) := by rw [hcov]; infer_instance
  haveI : Surjective cov := ⟨fun z => by
    have hz : (D.I * E.I).subschemeι z ∈ ((D.I * E.I).support : Set ↥(pullback c t)) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨z, rfl⟩
    rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup, Set.mem_union] at hz
    rcases hz with hD | hE
    · obtain ⟨w, hw⟩ := (Scheme.IdealSheafData.range_subschemeι D.I).ge hD
      refine ⟨(coprod.inl : D.I.subscheme ⟶ D.I.subscheme ⨿ E.I.subscheme) w,
        (D.I * E.I).subschemeι.isClosedEmbedding.injective ?_⟩
      have h1 : coprod.inl ≫ cov = Scheme.IdealSheafData.inclusion (mul_le_fst D.I E.I) :=
        coprod.inl_desc _ _
      have key : (coprod.inl ≫ cov) ≫ (D.I * E.I).subschemeι = D.I.subschemeι := by
        rw [h1, Scheme.IdealSheafData.inclusion_subschemeι]
      have key' := congrArg (fun φ : D.I.subscheme ⟶ pullback c t => φ w) key
      simp only [Scheme.Hom.comp_apply] at key'
      exact key'.trans hw
    · obtain ⟨w, hw⟩ := (Scheme.IdealSheafData.range_subschemeι E.I).ge hE
      refine ⟨(coprod.inr : E.I.subscheme ⟶ D.I.subscheme ⨿ E.I.subscheme) w,
        (D.I * E.I).subschemeι.isClosedEmbedding.injective ?_⟩
      have h1 : coprod.inr ≫ cov = Scheme.IdealSheafData.inclusion (mul_le_snd D.I E.I) :=
        coprod.inr_desc _ _
      have key : (coprod.inr ≫ cov) ≫ (D.I * E.I).subschemeι = E.I.subschemeι := by
        rw [h1, Scheme.IdealSheafData.inclusion_subschemeι]
      have key' := congrArg (fun φ : E.I.subscheme ⟶ pullback c t => φ w) key
      simp only [Scheme.Hom.comp_apply] at key'
      exact key'.trans hw⟩
  haveI : UniversallyClosed pK := UniversallyClosed.of_comp_surjective cov pK
  haveI : IsSeparated pK := inferInstance
  haveI : LocallyOfFiniteType pK := inferInstance
  haveI : IsProper pK := {}
  haveI : LocallyQuasiFinite pK := by
    rw [locallyQuasiFinite_iff_finite_preimage_singleton]
    intro x
    refine (((cov ≫ pK).finite_preimage_singleton x).image cov).subset ?_
    intro z hz
    obtain ⟨w, rfl⟩ := cov.surjective z
    refine ⟨w, ?_, rfl⟩
    simpa [Scheme.Hom.comp_apply] using! hz
  exact IsFinite.of_isProper_of_locallyQuasiFinite pK


end construction

end AnthropicDivisorSum

