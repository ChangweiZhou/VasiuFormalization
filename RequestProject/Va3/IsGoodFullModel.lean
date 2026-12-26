import RequestProject.Va3.SectionContinuity
import RequestProject.Va3.LevelProjIntegral
import RequestProject.Va3.InvarianceFromInvariants
import RequestProject.Va3.FlatTorsion
import RequestProject.Va3.GenericFibreInvariants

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
      H'.toSubgroup ≤ K₂.toSubgroup → IsFinite (D.transition h))
    [IsReduced (D K₂).Q] (hs : Function.Surjective (D K₂).proj)
    (hϕc : Continuous (fun k : K₁ => ϕ k))
    (πV : ∀ W : (V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂
      (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient : Scheme).Opens, Γ((V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂ (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient : Scheme), W))
    (hN : ∀ W, IsAffineOpen W →
      (∀ (n : ℕ) (a : Γ((V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂ (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient : Scheme), W)), πV W ^ n * a = 0 → a = 0) ∧
      ∀ x : Localization.Away (πV W), IsIntegral Γ((V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂ (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient : Scheme), W) x →
        ∃ a : Γ((V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂ (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient : Scheme), W), algebraMap Γ((V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂ (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient : Scheme), W) _ a = x)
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
      ∃ (m : ℕ) (a : Γ((V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂ (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient : Scheme), W)), (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient).app W (πV W) ^ m * b =
        (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient).app W a) :
    IsGood ρ ϕ U hU K₁ K₂.toSubgroup := by
  have : IsIntegralHom (D K₂).proj := isIntegralHom_proj_of_finite_below hlim K₂ hF
  have : ∀ {i j : LevelsBelow K₂} (h : i ⟶ j), IsAffineHom ((belowLevelDiagram D K₂).map h) :=
    fun {i j} h => by
      have := hF (H := i.1) (H' := j.1) (leOfHom h) j.2
      show IsAffineHom (D.transition (leOfHom h)); infer_instance
  have hqI := qU_isIntegralHom ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient hUc
  refine isGood_of_level_sections ρ ϕ U hU K₁ K₂.toSubgroup hUc hK hWc₂ (D K₂).isQuotient hs
    (fun W hW b => SectionContinuity.qU_isOpen_stab D ϕ U hU K₁ K₂ hK hWc₂ hUc hlim hϕc W hW b)
    (fun W hW b hb => ?_)
  have hint : letI := ((qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient).app W).hom.toAlgebra
      Algebra.IsIntegral Γ((V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂ (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient : Scheme), W) Γ((U : Scheme),
        qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient ⁻¹ᵁ W) :=
    letI := ((qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient).app W).hom.toAlgebra
    ⟨fun x => (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient).isIntegral_app W hW x⟩
  exact InvarianceFromInvariants.invariant_of_generic _ W (πV W) hint
    (qU_app_injective ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient hUc hs W) (hT W hW)
    (hN W hW).2 b (hGen W hW b hb)

/-- **`IsGood` for a closed open piece of a full model from normal flat levels** (Va3 3.2.15 / 6.2.3,
direction 1, finite level). The base `S` is affine with a regular element `π` (the uniformiser),
`M` and the level `M/K₂` are flat over `S`, `M/K₂` is normal. The only input left is the generic
statement (Gen), in elementwise form, with `π` pulled back to each affine open of the image piece. -/
theorem isGood_fullModel_of_normal (hUc : IsClosed (U : Set M)) (hlim : IsLimitOfAllLevels D)
    (hF : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      H'.toSubgroup ≤ K₂.toSubgroup → IsFinite (D.transition h))
    [IsAffine S] (π : Γ(S, ⊤)) (hπ : IsRegular π) [Flat f] [Flat (D K₂).structMor]
    (hnorm : VasiuICM.ICMGeometry.IsNormalScheme (D K₂).Q)
    (hs : Function.Surjective (D K₂).proj)
    (hϕc : Continuous (fun k : K₁ => ϕ k))
    (hGen : ∀ W : (V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂
        (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient : Scheme).Opens, IsAffineOpen W →
      ∀ b : Γ((U : Scheme), qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient ⁻¹ᵁ W),
      (∀ k, InvarianceTransfer.secMap
        (GeometricLevelQuotient.τ (restrictActionVia ρ ϕ U hU) K₁)
        (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient)
        (fun k => qU_invariant ρ ϕ U hU K₁ K₂.toSubgroup hWc₂ (D K₂).isQuotient hK k.1 k.2)
        k W b = b) →
      ∃ (m : ℕ) (a : Γ((V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂ (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient : Scheme), W)), (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient).app W
          (((V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂
            (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient).ι ≫ (D K₂).structMor).appLE
              ⊤ W le_top π) ^ m * b =
        (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient).app W a) :
    IsGood ρ ϕ U hU K₁ K₂.toSubgroup := by
  have : IsReduced (D K₂).Q := FlatTorsion.isReduced_of_isNormalScheme hnorm
  have : IsIntegralHom (D K₂).proj := isIntegralHom_proj_of_finite_below hlim K₂ hF
  have hqI := qU_isIntegralHom ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient hUc
  set Vo := V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂
    (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient
  set q := qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient
  have hqf : q ≫ Vo.ι ≫ (D K₂).structMor = U.ι ≫ f := by
    rw [← Category.assoc, qU_ι, Category.assoc, FiniteLevelQuotient.proj_structMor]
  have hπq : ∀ W : (Vo : Scheme).Opens, q.app W ((Vo.ι ≫ (D K₂).structMor).appLE ⊤ W le_top π) =
      (U.ι ≫ f).appLE ⊤ (q ⁻¹ᵁ W) le_top π := by
    intro W
    have h := Scheme.Hom.appLE_comp_appLE q (Vo.ι ≫ (D K₂).structMor) ⊤ W (q ⁻¹ᵁ W) le_top le_rfl
    rw [← Scheme.Hom.app_eq_appLE] at h
    have h2 := congrArg (fun φ => φ π) h
    simp only [CommRingCat.comp_apply] at h2
    rw [h2]
    exact congrArg (fun φ : Γ(S, ⊤) ⟶ Γ((U : Scheme), q ⁻¹ᵁ W) => φ π)
      (GeometricQuotient.appLE_congr' hqf ⊤ (q ⁻¹ᵁ W) _ le_top)
  refine isGood_fullModel D ϕ U hU K₁ K₂ hK hWc₂ hUc hlim hF hs hϕc
    (fun W => (Vo.ι ≫ (D K₂).structMor).appLE ⊤ W le_top π) (fun W hW => ?_) (fun W hW n b h => ?_)
    hGen
  · have htors : ∀ (n : ℕ) (a : Γ((V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂ (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient : Scheme), W)),
        (Vo.ι ≫ (D K₂).structMor).appLE ⊤ W le_top π ^ n * a = 0 → a = 0 :=
      fun n a h => FlatTorsion.eq_zero_of_pow_mul _ π hπ W hW n a h
    exact ⟨htors, FlatTorsion.closed_away_of_isNormalScheme
      (FlatTorsion.isNormalScheme_opens hnorm Vo) W hW _ htors⟩
  · rw [hπq] at h
    exact FlatTorsion.eq_zero_of_pow_mul (U.ι ≫ f) π hπ (q ⁻¹ᵁ W)
      (IsAffineHom.isAffine_preimage W hW) n b h

/-- **`IsGood` from normal flat levels and the generic fibre** (Va3 3.2.15 / 6.2.3, direction 1,
finite level). Same as `isGood_fullModel_of_normal`, with the elementwise input replaced by a
statement on the generic fibre `V_η` of the image piece `V ⊆ M/K₂` over `S`: on every open of
`V_η`, the `K₁`-invariant sections of `U` over its preimage come from `V`. This is the generic
quotient statement `U_η / K₁ = V_η`, which Va3 3.2.15 gives on `E(G,X)` from the identification of
the generic fibres with Shimura varieties. -/
theorem isGood_fullModel_of_generic (hUc : IsClosed (U : Set M)) (hlim : IsLimitOfAllLevels D)
    (hF : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      H'.toSubgroup ≤ K₂.toSubgroup → IsFinite (D.transition h))
    [IsAffine S] (π : Γ(S, ⊤)) (hπ : IsRegular π) [Flat f] [Flat (D K₂).structMor]
    (hnorm : VasiuICM.ICMGeometry.IsNormalScheme (D K₂).Q)
    (hs : Function.Surjective (D K₂).proj)
    (hϕc : Continuous (fun k : K₁ => ϕ k))
    (hgen : ∀ O : (V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂
        (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient : Scheme).Opens,
      O ≤ ((V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂
        (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient).ι ≫ (D K₂).structMor) ⁻¹ᵁ
          S.basicOpen π → IsAffineOpen O →
      ∀ b : Γ((U : Scheme), qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient ⁻¹ᵁ O),
      (∀ k, InvarianceTransfer.secMap
        (GeometricLevelQuotient.τ (restrictActionVia ρ ϕ U hU) K₁)
        (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient)
        (fun k => qU_invariant ρ ϕ U hU K₁ K₂.toSubgroup hWc₂ (D K₂).isQuotient hK k.1 k.2)
        k O b = b) →
      ∃ a, (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient).app O a = b) :
    IsGood ρ ϕ U hU K₁ K₂.toSubgroup := by
  have : IsIntegralHom (D K₂).proj := isIntegralHom_proj_of_finite_below hlim K₂ hF
  have hqI := qU_isIntegralHom ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient hUc
  exact isGood_fullModel_of_normal D ϕ U hU K₁ K₂ hK hWc₂ hUc hlim hF π hπ hnorm hs hϕc
    (fun W hW b hb => GenericFibreInvariants.exists_pow_mul_of_generic _ _ _ _ π hgen W hW b hb)

include hK in
/-- **`IsGood` from normal flat levels and the Shimura generic fibres** (Va3 3.2.15 / 6.2.3,
direction 1, finite level). The generic input is now given by geometric data, each an input:
* (L6'') a scheme `T` with a `K₁`-action `σ'` and a map `q' : T ⟶ Z` such that over every open of
  `Z` the `K₁`-invariant sections of `T` come from `Z` (for `T = Sh(G₁)` at infinite level and
  `Z = Sh_{K₁}(G₁)`: the level-`K₁` variety is the quotient on sections);
* (L2) an open immersion `hX : T ⟶ U` intertwining the actions, whose image contains the generic
  fibre of `U` (the generic fibre of the integral model of `G₁` is `Sh(G₁)`);
* (L1 with 3.2.15 over `E(G,X)`) an open immersion `j : Z ⟶ V` with `q' ≫ j = hX ≫ q`, whose image
  contains the generic fibre of `V` (the generic fibre of `M/K₂` is `Sh_{K₂}(G₂)`, and the map from
  `Sh_{K₁}(G₁)` is an open and closed immersion onto the image of `U`). -/
theorem isGood_fullModel_of_shimura (hUc : IsClosed (U : Set M)) (hlim : IsLimitOfAllLevels D)
    (hF : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      H'.toSubgroup ≤ K₂.toSubgroup → IsFinite (D.transition h))
    [IsAffine S] (π : Γ(S, ⊤)) (hπ : IsRegular π) [Flat f] [Flat (D K₂).structMor]
    (hnorm : VasiuICM.ICMGeometry.IsNormalScheme (D K₂).Q)
    (hs : Function.Surjective (D K₂).proj)
    (hϕc : Continuous (fun k : K₁ => ϕ k))
    {T Z : Scheme.{0}} (σ' : K₁ → (T ⟶ T)) (q' : T ⟶ Z) (hq' : ∀ k, σ' k ≫ q' = q')
    (hinv' : ∀ (P : Z.Opens), IsAffineOpen P → ∀ (b : Γ(T, q' ⁻¹ᵁ P)),
      (∀ k, InvarianceTransfer.secMap σ' q' hq' k P b = b) → ∃ a, q'.app P a = b)
    (hX : T ⟶ (U : Scheme)) [IsOpenImmersion hX]
    (j : Z ⟶ (V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂
        (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient : Scheme)) [IsOpenImmersion j]
    (hcomm : q' ≫ j = hX ≫ qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient)
    (hσ : ∀ k, σ' k ≫ hX = hX ≫ GeometricLevelQuotient.τ (restrictActionVia ρ ϕ U hU) K₁ k)
    (hrange : qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient ⁻¹ᵁ j.opensRange ≤ hX.opensRange)
    (hη : ((V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂
        (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient).ι ≫ (D K₂).structMor) ⁻¹ᵁ
          S.basicOpen π ≤ j.opensRange) :
    IsGood ρ ϕ U hU K₁ K₂.toSubgroup :=
  isGood_fullModel_of_generic D ϕ U hU K₁ K₂ hK hWc₂ hUc hlim hF π hπ hnorm hs hϕc
    (fun O hO hOa b hb => GenericFibreInvariants.exists_app_of_openImmersion _ _ _ σ' q' hq' hX j
      hcomm hσ hrange hinv' O (hO.trans hη) hOa b hb)

end VasiuICM.FiniteLevel.InducedQuotient
