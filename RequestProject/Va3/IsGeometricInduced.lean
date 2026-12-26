import RequestProject.Va3.IsGoodOfGeometric
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-!
# The morphism `U → V` as a geometric quotient (towards `IsGood`, Va3 3.2.15 / 6.2.3)

`U` a closed open piece of the full model `M`, stable under `ϕ(Γ₁)`, `π : M ⟶ Q` a quotient by a
level `K₂' ⊇ ϕ(K₁)`, `W` the union of the `K₂'`-translates of `U` (closed), and
`q = iU ≫ p : U ⟶ V` the morphism from `U` onto its image piece of `Q`. Here:

* `q` is `K₁`-invariant (no hypothesis);
* `q` is integral (so affine and universally closed) when `π` is integral;
* `q` is surjective when `π` is;
* `q` is injective on sections over affine opens when moreover `Q` is reduced.

So `q` is a geometric quotient (`IsGeometric`) as soon as the two section conditions hold
(open stabilisers, invariant sections pulled back), and then `IsGood` follows
(`isGood_of_sections`).
-/

noncomputable section

namespace VasiuICM.FiniteLevel.InducedQuotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel.ClopenQuotient

universe u v w

variable {Γ : Type v} [Group Γ] {Γ₁ : Type w} [Group Γ₁] {S M : Scheme.{u}} {f : M ⟶ S}
  (ρ : HeckeAction Γ f) (ϕ : Γ₁ →* Γ) (U : M.Opens)
  (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set M), (ρ γ).toHom.base x ∈ (U : Set M))
  (K₁ : Subgroup Γ₁) (K₂' : Subgroup Γ)
  (hWc : IsClosed ((translates ρ U K₂' : M.Opens) : Set M)) {Q : Scheme.{u}} {π : M ⟶ Q}
  (hπ : IsFiniteLevelQuotient ρ K₂' π)

/-- The morphism from `U` onto its image piece of `M/K₂'`. -/
abbrev qU : (U : Scheme) ⟶ (V ρ K₂' (translates ρ U K₂') hWc (translates_stable ρ U K₂') hπ : Scheme) :=
  iU U (translates ρ U K₂') (le_translates ρ U K₂') ≫
    p ρ K₂' (translates ρ U K₂') hWc (translates_stable ρ U K₂') hπ

@[reassoc] theorem qU_ι :
    qU ρ U K₂' hWc hπ ≫ (V ρ K₂' (translates ρ U K₂') hWc (translates_stable ρ U K₂') hπ).ι =
      U.ι ≫ π := by
  rw [Category.assoc, p_ι, iU_ι_assoc]

theorem qU_invariant (hK : K₁.map ϕ ≤ K₂') :
    ∀ γ ∈ K₁, (restrictActionVia ρ ϕ U hU γ).toHom ≫ qU ρ U K₂' hWc hπ = qU ρ U K₂' hWc hπ := by
  intro γ hγ
  rw [← cancel_mono (V ρ K₂' (translates ρ U K₂') hWc (translates_stable ρ U K₂') hπ).ι,
    Category.assoc, qU_ι, restrictActionVia_ι_assoc, hπ.invariant _ (hK ⟨γ, hγ, rfl⟩)]

theorem qU_isIntegralHom [IsIntegralHom π] (hUc : IsClosed (U : Set M)) :
    IsIntegralHom (qU ρ U K₂' hWc hπ) := by
  have : IsClosedImmersion U.ι :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact hUc)
  have : IsIntegralHom (qU ρ U K₂' hWc hπ ≫
      (V ρ K₂' (translates ρ U K₂') hWc (translates_stable ρ U K₂') hπ).ι) := by
    rw [qU_ι]; infer_instance
  exact IsIntegralHom.of_comp _ (V ρ K₂' (translates ρ U K₂') hWc (translates_stable ρ U K₂') hπ).ι

theorem qU_surjective (hs : Function.Surjective π) :
    Function.Surjective (qU ρ U K₂' hWc hπ) := by
  intro pt
  obtain ⟨m, hm⟩ := hs ((V ρ K₂' (translates ρ U K₂') hWc (translates_stable ρ U K₂') hπ).ι pt)
  have hmW : m ∈ ((translates ρ U K₂' : M.Opens) : Set M) := by
    have hpre := preimage_V ρ K₂' (translates ρ U K₂') hWc (translates_stable ρ U K₂') hπ
    have : m ∈ π ⁻¹ᵁ (V ρ K₂' (translates ρ U K₂') hWc (translates_stable ρ U K₂') hπ).ι.opensRange :=
      ⟨pt, hm.symm⟩
    rw [hpre] at this
    obtain ⟨w, hw⟩ := this
    rw [← hw, ← Scheme.Opens.range_ι]; exact ⟨w, rfl⟩
  obtain ⟨k, hk, hkm⟩ := (mem_translates ρ U K₂' m).1 hmW
  obtain ⟨z, hz⟩ : (ρ k).toHom.base m ∈ Set.range U.ι := by rw [Scheme.Opens.range_ι]; exact hkm
  refine ⟨z, (V ρ K₂' (translates ρ U K₂') hWc (translates_stable ρ U K₂') hπ).ι.isOpenEmbedding.injective ?_⟩
  have h1 : (V ρ K₂' (translates ρ U K₂') hWc (translates_stable ρ U K₂') hπ).ι
      (qU ρ U K₂' hWc hπ z) = π (U.ι z) := by
    rw [← Scheme.Hom.comp_apply, qU_ι, Scheme.Hom.comp_apply]
  rw [h1, hz, ← Scheme.Hom.comp_apply, hπ.invariant k hk, hm]

theorem qU_app_injective [IsIntegralHom π] [IsReduced Q] (hUc : IsClosed (U : Set M))
    (hs : Function.Surjective π) (W : (V ρ K₂' (translates ρ U K₂') hWc
      (translates_stable ρ U K₂') hπ : Scheme).Opens) :
    Function.Injective ((qU ρ U K₂' hWc hπ).app W) := by
  have := qU_isIntegralHom ρ U K₂' hWc hπ hUc
  have : Surjective (qU ρ U K₂' hWc hπ) := ⟨qU_surjective ρ U K₂' hWc hπ hs⟩
  have : IsSchemeTheoreticallyDominant (qU ρ U K₂' hWc hπ) :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  exact (qU ρ U K₂' hWc hπ).app_injective W

/-- **`U → V` is a geometric quotient by `K₁`**, given the two section conditions. -/
theorem isGeometric_qU [TopologicalSpace K₁] [CompactSpace K₁] [TotallyDisconnectedSpace K₁]
    [IsTopologicalGroup K₁] [IsIntegralHom π] [IsReduced Q] (hUc : IsClosed (U : Set M))
    (hs : Function.Surjective π) (hK : K₁.map ϕ ≤ K₂')
    (hcont : ∀ W : (V ρ K₂' (translates ρ U K₂') hWc (translates_stable ρ U K₂') hπ :
        Scheme).Opens, IsAffineOpen W → ∀ b : Γ((U : Scheme), qU ρ U K₂' hWc hπ ⁻¹ᵁ W),
      IsOpen {k : K₁ | InvarianceTransfer.secMap
        (GeometricLevelQuotient.τ (restrictActionVia ρ ϕ U hU) K₁) (qU ρ U K₂' hWc hπ)
        (fun k => qU_invariant ρ ϕ U hU K₁ K₂' hWc hπ hK k.1 k.2) k W b = b})
    (hinv : ∀ W : (V ρ K₂' (translates ρ U K₂') hWc (translates_stable ρ U K₂') hπ :
        Scheme).Opens, IsAffineOpen W → ∀ b : Γ((U : Scheme), qU ρ U K₂' hWc hπ ⁻¹ᵁ W),
      (∀ k, InvarianceTransfer.secMap
        (GeometricLevelQuotient.τ (restrictActionVia ρ ϕ U hU) K₁) (qU ρ U K₂' hWc hπ)
        (fun k => qU_invariant ρ ϕ U hU K₁ K₂' hWc hπ hK k.1 k.2) k W b = b) →
        ∃ a, (qU ρ U K₂' hWc hπ).app W a = b) :
    GeometricLevelQuotient.IsGeometric (restrictActionVia ρ ϕ U hU) K₁ (qU ρ U K₂' hWc hπ) := by
  have := qU_isIntegralHom ρ U K₂' hWc hπ hUc
  exact ⟨qU_invariant ρ ϕ U hU K₁ K₂' hWc hπ hK, inferInstance, inferInstance,
    qU_surjective ρ U K₂' hWc hπ hs, fun W _ => qU_app_injective ρ U K₂' hWc hπ hUc hs W,
    hcont, hinv⟩

omit hWc hπ in
/-- **`IsGood` from the level conditions and the two section conditions** (Va3 3.2.15 / 6.2.3,
direction 1, finite levels). At every level `K₂'` between `ϕ(K₁)` and `K₂`: the projection
`M → M/K₂'` is integral and surjective, `M/K₂'` is reduced, sections of `U` over preimages of
affine opens of its image have open stabilisers in `K₁`, and `K₁`-invariant ones are pulled back. -/
theorem isGood_of_sections (K₂ : Subgroup Γ) [TopologicalSpace K₁] [CompactSpace K₁]
    [TotallyDisconnectedSpace K₁] [IsTopologicalGroup K₁] (hUc : IsClosed (U : Set M))
    (hK : K₁.map ϕ ≤ K₂)
    (H : ∀ K₂' : Subgroup Γ, K₂' ≤ K₂ → ∀ hK' : K₁.map ϕ ≤ K₂',
      ∀ (hWc : IsClosed ((translates ρ U K₂' : M.Opens) : Set M)) {Q : Scheme.{u}} {π : M ⟶ Q}
        (hπ : IsFiniteLevelQuotient ρ K₂' π),
        IsIntegralHom π ∧ IsReduced Q ∧ Function.Surjective π ∧
        (∀ W : (V ρ K₂' (translates ρ U K₂') hWc (translates_stable ρ U K₂') hπ :
            Scheme).Opens, IsAffineOpen W → ∀ b : Γ((U : Scheme), qU ρ U K₂' hWc hπ ⁻¹ᵁ W),
          IsOpen {k : K₁ | InvarianceTransfer.secMap
            (GeometricLevelQuotient.τ (restrictActionVia ρ ϕ U hU) K₁) (qU ρ U K₂' hWc hπ)
            (fun k => qU_invariant ρ ϕ U hU K₁ K₂' hWc hπ hK' k.1 k.2) k W b = b}) ∧
        (∀ W : (V ρ K₂' (translates ρ U K₂') hWc (translates_stable ρ U K₂') hπ :
            Scheme).Opens, IsAffineOpen W → ∀ b : Γ((U : Scheme), qU ρ U K₂' hWc hπ ⁻¹ᵁ W),
          (∀ k, InvarianceTransfer.secMap
            (GeometricLevelQuotient.τ (restrictActionVia ρ ϕ U hU) K₁) (qU ρ U K₂' hWc hπ)
            (fun k => qU_invariant ρ ϕ U hU K₁ K₂' hWc hπ hK' k.1 k.2) k W b = b) →
            ∃ a, (qU ρ U K₂' hWc hπ).app W a = b)) :
    IsGood ρ ϕ U hU K₁ K₂ := by
  refine isGood_of_isGeometric ρ ϕ U hU K₁ K₂ hK (fun K₂' hle hK' hWc Q π hπ => ?_)
  obtain ⟨h1, h2, hs, hc, hi⟩ := H K₂' hle hK' hWc hπ
  exact isGeometric_qU ρ ϕ U hU K₁ K₂' hWc hπ hUc hs hK' hc hi

end VasiuICM.FiniteLevel.InducedQuotient
