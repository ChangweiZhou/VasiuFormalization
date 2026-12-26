import RequestProject.Va3.SectionContinuity
import RequestProject.Va3.LevelProjIntegral
import RequestProject.Va3.InvarianceFromInvariants

/-!
# `IsGood` for a closed open piece of a full model (Va3 3.2.15 / 6.2.3, direction 1)

`M` the limit of its levels `M/K` (`IsLimitOfAllLevels`) with finite transitions, `U ⊆ M` closed
open and stable under `ϕ(Γ₁)`, `K₁ ⊆ Γ₁` a profinite level with `ϕ` continuous on it, and
`K₂ ⊇ ϕ(K₁)` a level with `M → M/K₂` surjective onto a reduced scheme. Then `K₂` is good for `K₁`
provided, on the image piece `V ⊆ M/K₂` of `U` and for each affine open `W ⊆ V`, with `π_W` the
uniformiser on `W`:

* (N) `Γ(V, W)` has no `π_W`-torsion and is integrally closed in `Γ(V, W)[1/π_W]` (normality of the
  level, flat over the base);
* (T) the sections of `U` over the preimage of `W` have no `π_W`-torsion (flatness of `U`);
* (Gen) every `K₁`-invariant section of `U` over the preimage of `W` becomes, after multiplication
  by a power of `π_W`, a section pulled back from `W`. This is the generic statement: the generic
  fibre of `U/K₁` is that of `V` ((L1), (L2) and Va3 3.2.15 on generic fibres), in ring form.

Everything else (integrality of `U → V`, injectivity on sections, fibres = orbits, open
stabilisers, the gluing) is proved.
-/

noncomputable section

namespace VasiuICM.FiniteLevel.InducedQuotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel.ClopenQuotient

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {Γ₁ : Type}
  [Group Γ₁] {S M : Scheme.{0}} {f : M ⟶ S} {ρ : HeckeAction Γ f} (D : FiniteLevelSystem ρ)
  (ϕ : Γ₁ →* Γ) (U : M.Opens)
  (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set M), (ρ γ).toHom.base x ∈ (U : Set M))
  (K₁ : Subgroup Γ₁) [TopologicalSpace K₁] [IsTopologicalGroup K₁] [CompactSpace K₁]
  [TotallyDisconnectedSpace K₁]
  (K₂ : CompactOpenSubgroup Γ) (hK : K₁.map ϕ ≤ K₂.toSubgroup)
  (hWc₂ : IsClosed ((translates ρ U K₂.toSubgroup : M.Opens) : Set M))

/-- **`IsGood` for a closed open piece of a full model** (INTERMEDIATE: the generic statement is
here in elementwise ring form (Gen); the final form derives it from geometric inputs), from (N),
(T) and (Gen). -/
theorem isGood_fullModel (hUc : IsClosed (U : Set M)) (hlim : IsLimitOfAllLevels D)
    (hF : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsFinite (D.transition h))
    [IsReduced (D K₂).Q] (hs : Function.Surjective (D K₂).proj)
    (hϕc : Continuous (fun k : K₁ => ϕ k))
    (πV : ∀ W : (V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂
      (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient : Scheme).Opens, Γ(_, W))
    (hN : ∀ W, IsAffineOpen W →
      (∀ (n : ℕ) (a : Γ(_, W)), πV W ^ n * a = 0 → a = 0) ∧
      ∀ x : Localization.Away (πV W), IsIntegral Γ(_, W) x →
        ∃ a : Γ(_, W), algebraMap Γ(_, W) _ a = x)
    (hT : ∀ W, IsAffineOpen W → ∀ (n : ℕ) (b : Γ((U : Scheme),
        qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient ⁻¹ᵁ W)),
      (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient).app W (πV W) ^ n * b = 0 → b = 0)
    (hGen : ∀ W, IsAffineOpen W → ∀ b : Γ((U : Scheme),
        qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient ⁻¹ᵁ W),
      (∀ k, InvarianceTransfer.secMap
        (GeometricLevelQuotient.τ (restrictActionVia ρ ϕ U hU) K₁)
        (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient)
        (fun k => qU_invariant ρ ϕ U hU K₁ K₂.toSubgroup hWc₂ (D K₂).isQuotient hK k.1 k.2)
        k W b = b) →
      ∃ (m : ℕ) (a : Γ(_, W)), (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient).app W (πV W) ^ m * b =
        (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient).app W a) :
    IsGood ρ ϕ U hU K₁ K₂.toSubgroup := by
  have : IsIntegralHom (D K₂).proj := isIntegralHom_proj_of_finite hlim hF K₂
  have : ∀ {i j : LevelsBelow K₂} (h : i ⟶ j), IsAffineHom ((levelDiagram D K₂).map h) :=
    fun {i j} h => by
      have := hF (H := i.1) (H' := j.1) (leOfHom h)
      show IsAffineHom (D.transition (leOfHom h)); infer_instance
  have hqI := qU_isIntegralHom ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient hUc
  refine isGood_of_level_sections ρ ϕ U hU K₁ K₂.toSubgroup hUc hK hWc₂ (D K₂).isQuotient hs
    (fun W hW b => SectionContinuity.qU_isOpen_stab D ϕ U hU K₁ K₂ hK hWc₂ hUc hlim hϕc W hW b)
    (fun W hW b hb => ?_)
  have hint : letI := ((qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient).app W).hom.toAlgebra
      Algebra.IsIntegral Γ(_, W) Γ((U : Scheme),
        qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient ⁻¹ᵁ W) :=
    letI := ((qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient).app W).hom.toAlgebra
    ⟨fun x => (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient).isIntegral_app W hW x⟩
  exact InvarianceFromInvariants.invariant_of_generic _ W (πV W) hint
    (qU_app_injective ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient hUc hs W) (hT W hW)
    (hN W hW).2 b (hGen W hW b hb)

end VasiuICM.FiniteLevel.InducedQuotient
