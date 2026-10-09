/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Selected from S_NeronModelInfra_exists_hom_isIso_morphismRestrict_compl_iso_affineDilatation_of_antitone_isClosed
at 6e837e75355538c7f80bab5b956861e86c4eacc2; blob 93ac2db6a18dde5f7ca0fcc93332d5a0638ca9ce.
Modified 2026-10-09: split geometric support, finite-stratum induction, and the
actual modification theorem; use narrow imports and ordinary namespaces.
Mathematical hypotheses are retained. See Anthropic/{LICENSE,NOTICE}.
-/
import RequestProject.Reuse.AnthropicStratumDilatationInduction

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite NeronModelInfra
universe u
namespace NeronStratumDilatation
section Main

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
variable (Y : ℕ → Set X) (hY : ∀ i, IsClosed (Y i)) (hanti : ∀ i, Y (i + 1) ⊆ Y i)
  (hYs : ∀ m, ∀ y ∈ Y m, f y = IsLocalRing.closedPoint R)

include hanti hYs in
theorem nonempty_prev : ∀ n, Nonempty (Prev f Y hY n)
  | 0 => ⟨prevZero f Y hY hYs⟩
  | n + 1 => by
    obtain ⟨𝔓⟩ := nonempty_prev n
    obtain ⟨D, p, h1, h2, h3, h4, h5⟩ :=
      NeronModelInfra.exists_isAffineHom_isIso_morphismRestrict_iso_affineDilatation_of_isClosed f (Y n) (hY n)
        (hYs n)
    let 𝔇 : Dil f (Y n) := ⟨D, p, h1, h2, h3, h4, h5⟩
    exact ⟨prevSucc hY hYs 𝔓 𝔇 hanti⟩

end Main


end NeronStratumDilatation

open scoped NeronStratumDilatation

theorem NeronModelInfra.exists_hom_isIso_morphismRestrict_compl_iso_affineDilatation_of_antitone_isClosed
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
    (t : ℕ) (Y : ℕ → Set X) (hY : ∀ i, IsClosed (Y i)) (hanti : ∀ i, Y (i + 1) ⊆ Y i) (hYt : Y t = ∅)
    (hYs : ∀ y ∈ Y 0, f y = IsLocalRing.closedPoint R) :
    ∃ (X₁ : Scheme.{u}) (v : X₁ ⟶ X),
      IsSeparated v ∧ LocallyOfFiniteType v ∧ QuasiCompact v ∧
      IsIso (pullback.map (v ≫ f) (specGenericFibreInclusion R K) f (specGenericFibreInclusion R K) v
        (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)) ∧
      IsIso (v ∣_ ⟨(Y 0)ᶜ, (hY 0).isOpen_compl⟩) ∧
      (∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'],
        Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
          ∃! x₁ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (v ≫ f), x₁.1 ≫ v = x.1) ∧
      (∀ (i : ℕ), i < t → ∀ (U : X.Opens) (hU : IsAffineOpen U), (∀ y ∈ (U : Set X), y ∉ Y (i + 1)) →
        ∀ (π : R), IsLocalRing.maximalIdeal R = Ideal.span {π} →
        ∃ (W : X₁.Opens)
          (e : (W : Scheme.{u}) ≅
            Spec (CommRingCat.of (AffineDilatation.Ring
              (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y i}))
              ((X.presheaf.map (homOfLE le_top).op).hom
                (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π)))))),
          W.ι ≫ v = e.hom ≫
            Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (AffineDilatation.Ring
              (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y i}))
              ((X.presheaf.map (homOfLE le_top).op).hom
                (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π)))))) ≫ hU.fromSpec ∧
          ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'],
            Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' →
            ∀ x₁ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (v ≫ f),
              (x₁.1 ≫ v) (IsLocalRing.closedPoint R') ∈ Y i →
              (x₁.1 ≫ v) (IsLocalRing.closedPoint R') ∈ U →
              x₁.1 (IsLocalRing.closedPoint R') ∈ W) := by
  have hYs' : ∀ m, ∀ y ∈ Y m, f y = IsLocalRing.closedPoint R :=
    fun m y hy => hYs y ((antitone_nat_of_succ_le hanti) (Nat.zero_le m) hy)
  obtain ⟨𝔓⟩ := NeronStratumDilatation.nonempty_prev f Y hY hanti hYs' t
  refine ⟨𝔓.Q, 𝔓.w, 𝔓.sep, 𝔓.loft, 𝔓.qc, NeronStratumDilatation.isIso_genericFibre hY hYs' 𝔓.w 𝔓.isoC K, 𝔓.isoC, ?_,
    fun i hi U hU hUY π hπ => 𝔓.chart i hi U hU hUY π hπ⟩
  intro R' _ _ _ _ hR' x
  obtain ⟨x₁, hx₁⟩ := 𝔓.lift R' hR' x.1 x.2 (by rw [hYt]; exact Set.notMem_empty _)
  refine ⟨⟨x₁, by rw [← Category.assoc, hx₁]; exact x.2⟩, hx₁, ?_⟩
  rintro ⟨x₂, hx₂'⟩ hx₂
  exact Subtype.ext (NeronStratumDilatation.lift_unique hY hYs' 𝔓.w 𝔓.isoC R' hR' x₂ x₁ (hx₂.trans hx₁.symm) hx₂')

