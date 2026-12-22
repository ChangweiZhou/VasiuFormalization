/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Selected from S_AlgebraicGeometry_Scheme_Hom_smoothLocus_le_preimage_of_isPullback
at 6e837e75355538c7f80bab5b956861e86c4eacc2; blob
0ad34956553e6aabc727dd8874f24aabd0e445aa.
Modified 2026-10-09: split algebra and geometric descent; use narrow imports
and the selected licensed Mathlib flat-cotangent compatibility slice.
See RequestProject/Reuse/Anthropic/{LICENSE,NOTICE}.
-/
import RequestProject.Reuse.AnthropicSmoothLocusAlgebraDescent
import RequestProject.Reuse.AnthropicAffineCompat
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.PullbackCarrier

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
universe u


namespace AlgebraicGeometry
namespace SmoothLocusBC

theorem formallySmooth_localRingHom_iff {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (q : Ideal B) [q.IsPrime] :
    (Localization.localRingHom (q.comap φ) q φ rfl).FormallySmooth ↔
      letI := φ.toAlgebra; Algebra.FormallySmooth A (Localization.AtPrime q) := by
  letI := φ.toAlgebra
  letI alg1 : Algebra (Localization.AtPrime (q.comap φ)) (Localization.AtPrime q) :=
    (Localization.localRingHom (q.comap φ) q φ rfl).toAlgebra
  haveI : IsScalarTower A (Localization.AtPrime (q.comap φ)) (Localization.AtPrime q) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rw [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply A B (Localization.AtPrime q),
      Localization.localRingHom_to_map]
    rfl
  show Algebra.FormallySmooth (Localization.AtPrime (q.comap φ)) (Localization.AtPrime q) ↔
    Algebra.FormallySmooth A (Localization.AtPrime q)
  constructor
  · intro h
    haveI : Algebra.FormallySmooth A (Localization.AtPrime (q.comap φ)) :=
      Algebra.FormallySmooth.of_isLocalization (q.comap φ).primeCompl
    exact Algebra.FormallySmooth.comp A (Localization.AtPrime (q.comap φ)) (Localization.AtPrime q)
  · intro h
    exact Algebra.FormallySmooth.localization_base (q.comap φ).primeCompl

theorem mem_smoothLocus_SpecMap_iff {A B : CommRingCat.{u}} (φ : A ⟶ B)
    [LocallyOfFinitePresentation (Spec.map φ)] (q : PrimeSpectrum B) :
    (q : ↥(Spec B)) ∈ (Spec.map φ).smoothLocus ↔ letI := φ.hom.toAlgebra; Algebra.IsSmoothAt A q.asIdeal := by
  haveI : (RingHom.toMorphismProperty (fun f => RingHom.FormallySmooth f)).RespectsIso :=
    RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.FormallySmooth.respectsIso
  refine Scheme.Hom.mem_smoothLocus.trans ?_
  refine ((RingHom.toMorphismProperty (fun f => RingHom.FormallySmooth f)).arrow_mk_iso_iff
    (Scheme.arrowStalkMapSpecIso φ q)).trans ?_
  exact formallySmooth_localRingHom_iff φ.hom q.asIdeal

end AlgebraicGeometry.SmoothLocusBC

namespace AlgebraicGeometry
namespace SmoothLocusBC

theorem isSmoothAt_congr {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {p q : Ideal A}
    [p.IsPrime] [q.IsPrime] (h : p = q) : Algebra.IsSmoothAt R p ↔ Algebra.IsSmoothAt R q := by
  subst h; exact Iff.rfl

theorem isSmoothAt_comap_algEquiv {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (Q : Ideal B) [Q.IsPrime]
    (h : Algebra.IsSmoothAt R Q) : Algebra.IsSmoothAt R (Q.comap e.toRingHom) := by
  have H : (Q.comap e.toRingHom).primeCompl.map e.toRingEquiv.toMonoidHom = Q.primeCompl := by
    ext x
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, Ideal.mem_comap]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨e.symm x, by simpa using! hx, by simp⟩
  let re : Localization.AtPrime (Q.comap e.toRingHom) ≃+* Localization.AtPrime Q :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (Q.comap e.toRingHom)) (Localization.AtPrime Q)
      e.toRingEquiv H
  let ae : Localization.AtPrime (Q.comap e.toRingHom) ≃ₐ[R] Localization.AtPrime Q :=
    AlgEquiv.ofRingEquiv (f := re) fun r => by
      rw [IsScalarTower.algebraMap_apply R A (Localization.AtPrime (Q.comap e.toRingHom)),
        IsScalarTower.algebraMap_apply R B (Localization.AtPrime Q)]
      simp only [re]
      rw [IsLocalization.ringEquivOfRingEquiv_eq]
      simp
  haveI : Algebra.FormallySmooth R (Localization.AtPrime Q) := h
  exact Algebra.FormallySmooth.of_equiv ae.symm

theorem isSmoothAt_comap_of_isSmoothAt_of_isPushout
    {A B A' C : Type u} [CommRing A] [CommRing B] [CommRing A'] [CommRing C]
    [Algebra A B] [Algebra A A'] [Algebra A' C] [Algebra B C] [Algebra A C]
    [IsScalarTower A A' C] [IsScalarTower A B C] [Algebra.IsPushout A A' B C]
    [Algebra.FinitePresentation A B] [Module.Flat A A']
    (Q : Ideal C) [Q.IsPrime] (h : Algebra.IsSmoothAt A' Q) :
    Algebra.IsSmoothAt A (Q.comap (algebraMap B C)) := by
  let e : A' ⊗[A] B ≃ₐ[A'] C := Algebra.IsPushout.equiv A A' B C
  have h1 : Algebra.IsSmoothAt A' (Q.comap e.toRingHom) := isSmoothAt_comap_algEquiv e Q h
  have h2 := isSmoothAt_comap_of_isSmoothAt_baseChange (A := A) (B := B) (A' := A')
    (Q.comap e.toRingHom) h1
  have heq : (Q.comap e.toRingHom).comap
      (Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A] B).toRingHom = Q.comap (algebraMap B C) := by
    rw [Ideal.comap_comap]
    congr 1
    ext b
    simp [e, Algebra.IsPushout.equiv_tmul]
  exact (isSmoothAt_congr heq).mp h2

theorem smoothLocus_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (e : f = g)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] : f.smoothLocus = g.smoothLocus := by
  subst e; rfl

theorem smoothLocus_comp_of_isOpenImmersion {X Y Z : Scheme.{u}} (f : X ⟶ Y) (k : Y ⟶ Z)
    [LocallyOfFinitePresentation f] [IsOpenImmersion k] :
    (f ≫ k).smoothLocus = f.smoothLocus := by
  ext x
  change ((f ≫ k).stalkMap x).hom.FormallySmooth ↔ (f.stalkMap x).hom.FormallySmooth
  rw [Scheme.Hom.stalkMap_comp]
  exact RingHom.FormallySmooth.respectsIso.cancel_left_isIso (k.stalkMap (f.base x)) (f.stalkMap x)

theorem smoothLocus_le_preimage_of_isPullback_of_isAffine
    {X Y X' Y' : Scheme.{u}} [IsAffine X] [IsAffine Y] [IsAffine Y']
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X}
    (h : IsPullback g' f' f g) [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation f'] [Flat g] :
    f'.smoothLocus ≤ g' ⁻¹ᵁ f.smoothLocus := by
  intro x' hx'
  haveI : IsAffine X' := .of_isIso h.isoPullback.hom

  letI algB := (f.appLE ⊤ ⊤ le_top).hom.toAlgebra
  letI algA' := (g.appLE ⊤ ⊤ le_top).hom.toAlgebra
  letI algC := (f'.appLE ⊤ ⊤ le_top).hom.toAlgebra
  letI algBC := (g'.appLE ⊤ ⊤ le_top).hom.toAlgebra
  letI algAC : Algebra Γ(Y, ⊤) Γ(X', ⊤) := (f.appLE ⊤ ⊤ le_top ≫ g'.appLE ⊤ ⊤ le_top).hom.toAlgebra
  haveI : IsScalarTower Γ(Y, ⊤) Γ(X, ⊤) Γ(X', ⊤) := IsScalarTower.of_algebraMap_eq' rfl
  have hPO : IsPushout f.appTop g.appTop g'.appTop f'.appTop := isPushout_appTop_of_isPullback h
  have eT : ∀ {S T : Scheme.{u}} (k : S ⟶ T), k.appLE ⊤ ⊤ le_top = k.appTop :=
    fun k => (Scheme.Hom.app_eq_appLE k).symm
  have hw : f.appLE ⊤ ⊤ le_top ≫ g'.appLE ⊤ ⊤ le_top = g.appLE ⊤ ⊤ le_top ≫ f'.appLE ⊤ ⊤ le_top := by
    simp only [eT]; exact hPO.w
  haveI : IsScalarTower Γ(Y, ⊤) Γ(Y', ⊤) Γ(X', ⊤) :=
    IsScalarTower.of_algebraMap_eq' (by
      show (f.appLE ⊤ ⊤ le_top ≫ g'.appLE ⊤ ⊤ le_top).hom = _
      rw [hw]; rfl)
  haveI : Algebra.IsPushout Γ(Y, ⊤) Γ(Y', ⊤) Γ(X, ⊤) Γ(X', ⊤) := by
    refine Algebra.IsPushout.symm ?_
    refine CommRingCat.isPushout_iff_isPushout.mp ?_
    show IsPushout (f.appLE ⊤ ⊤ le_top) (g.appLE ⊤ ⊤ le_top) (g'.appLE ⊤ ⊤ le_top) (f'.appLE ⊤ ⊤ le_top)
    simpa only [eT] using! hPO
  haveI : Algebra.FinitePresentation Γ(Y, ⊤) Γ(X, ⊤) :=
    f.finitePresentation_appLE (isAffineOpen_top Y) (isAffineOpen_top X) le_top
  haveI : Module.Flat Γ(Y, ⊤) Γ(Y', ⊤) := g.flat_appLE (isAffineOpen_top Y) (isAffineOpen_top Y') le_top

  have hs := (formallySmooth_stalkMap_iff (f := f') ⊤ (isAffineOpen_top Y') ⊤ (isAffineOpen_top X') le_top
    (Set.mem_univ x')).mp hx'

  have key := isSmoothAt_comap_of_isSmoothAt_of_isPushout (A := Γ(Y, ⊤)) (B := Γ(X, ⊤)) (A' := Γ(Y', ⊤))
    (C := Γ(X', ⊤)) (((isAffineOpen_top X').primeIdealOf ⟨x', Set.mem_univ x'⟩).asIdeal) hs

  apply (formallySmooth_stalkMap_iff (f := f) ⊤ (isAffineOpen_top Y) ⊤ (isAffineOpen_top X) le_top
    (Set.mem_univ _)).mpr
  have hcomap := IsAffineOpen.comap_primeIdealOf_appLE (f := g') ⊤ (isAffineOpen_top X) ⊤ (isAffineOpen_top X')
    le_top (Set.mem_univ x')
  exact (isSmoothAt_congr (congrArg PrimeSpectrum.asIdeal hcomap)).mp key

theorem _root_.AlgebraicGeometry.Scheme.Hom.smoothLocus_le_preimage_of_isPullback
    {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X}
    (h : IsPullback g' f' f g) [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation f'] [Flat g] :
    f'.smoothLocus ≤ g' ⁻¹ᵁ f.smoothLocus := by
  intro x' hx'

  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base (g'.base x'))) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show g'.base x' ∈ f ⁻¹ᵁ U from hyU)
      (U.2.preimage f.continuous)
  have hy' : g.base (f'.base x') ∈ U := by
    have := congr($(h.w).base x')
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
    rwa [← this]
  obtain ⟨_, ⟨U', hU', rfl⟩, hxU', hU'U⟩ :=
    Y'.isBasis_affineOpens.exists_subset_of_mem_open (show f'.base x' ∈ g ⁻¹ᵁ U from hy')
      (U.2.preimage g.continuous)
  have hsq := Scheme.Hom.isPullback_resLE h hU'U hVU (UY := g' ⁻¹ᵁ V ⊓ f' ⁻¹ᵁ U') rfl
  haveI : IsAffine U := hU
  haveI : IsAffine V := hV
  haveI : IsAffine U' := hU'
  have hxW : x' ∈ g' ⁻¹ᵁ V ⊓ f' ⁻¹ᵁ U' := ⟨hxV, hxU'⟩
  have key := smoothLocus_le_preimage_of_isPullback_of_isAffine hsq

  have h1 : (⟨x', hxW⟩ : ↥(g' ⁻¹ᵁ V ⊓ f' ⁻¹ᵁ U')) ∈
      (f'.resLE U' (g' ⁻¹ᵁ V ⊓ f' ⁻¹ᵁ U') (by simp)).smoothLocus := by
    rw [← smoothLocus_comp_of_isOpenImmersion _ (Scheme.Opens.ι _),
      smoothLocus_congr (Scheme.Hom.resLE_comp_ι ..), ← Scheme.Hom.preimage_smoothLocus_eq]
    exact hx'
  have h2 := key h1

  rw [← smoothLocus_comp_of_isOpenImmersion _ (Scheme.Opens.ι _),
    smoothLocus_congr (Scheme.Hom.resLE_comp_ι ..), ← Scheme.Hom.preimage_smoothLocus_eq,
    ← Scheme.Hom.comp_preimage, Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_preimage] at h2
  exact h2

end AlgebraicGeometry.SmoothLocusBC


