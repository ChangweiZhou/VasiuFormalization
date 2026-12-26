import RequestProject.Va3.ShimuraGenericFromTowers

/-!
# Va3 6.2.3, direction 1: the generic-fibre data at every level from the towers

`hdata_of_towers` produces, for every prime-to-`p` level `K₁` of `G₁`, a level `K₂ ⊇ ϕ(K₁)` of the full
model `C` of `G₂` with the generic-fibre data, from: the towers (T1)–(T4), the product form of the levels
(`PrimeToPLevelLink`, with the `p`-adic hypothesis), the inputs (A)–(F) of Va3 3.2.15 at each level, and
the compatibility of (T4) with (T3) at the levels. This is the `hdata` of
`inducedFullModel_of_shimura_finite`.
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FiniteLevel ICMGeometry
  ICMGeometry.FullPrimeToPSourceConclusion

variable {S : ShimuraDatumBoundary.{0}} {B : ShimuraTowerBoundary S}
  {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ} {X₁ X₂ : S.Datum}
  {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
  {Γ₁ Γ₂ : Type} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
  [TotallyDisconnectedSpace Γ₁] [Group Γ₂] [TopologicalSpace Γ₂] [IsTopologicalGroup Γ₂]
  [T2Space Γ₂] [IsDiscreteValuationRing v₁.localRing] {T : HealthyRegularTestClass v₁.localRing}

/-- **The generic-fibre data at every level, from the towers** (Va3 6.2.3, direction 1). -/
theorem hdata_of_towers {H₂ : FiniteAdelicLevel G₂} (C : FullPrimeToPSourceConclusion Γ₂ T)
    (P₁ : PrimeToPShimuraTower B G₁ X₁ v₁ Γ₁) (P₂ : PrimeToPShimuraTower B G₂ X₂ v₂ Γ₂)
    {A' : Type} [CommRing A'] [Algebra ℚ A']
    (fam : ∀ K₁ : CompactOpenSubgroup Γ₁, FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ (P₁.level K₁) H₂ v₁ v₂)
    (L : ∀ K₁, PrimeToPLevelLink P₁ P₂ (fam K₁).tripleMap.pairMap.hom A')
    (ϕ : Γ₁ →* Γ₂) (hLϕ : ∀ K₁, (L K₁).ϕ = ϕ) (hϕc : Continuous ϕ) (hind : Topology.IsInducing ϕ)
    (hbasis : ∀ s ∈ nhds (1 : Γ₂), ∃ K : CompactOpenSubgroup Γ₂, (K : Set Γ₂) ⊆ s)
    (K₀ : CompactOpenSubgroup Γ₁ → CompactOpenSubgroup Γ₂)
    (hmaps : ∀ K₁, K₁.toSubgroup.map ϕ ≤ (K₀ K₁).toSubgroup)
    (hφ : ∀ K₁, (fam K₁).tripleMap.pairMap.hom.IsClosedImmersion)
    (hK₀H₂ : ∀ K₁, (P₂.level (K₀ K₁)).subgroup ≤ H₂.subgroup)
    (L3 : ∀ K₁, GenericFibreLink C P₂ (fam K₁).targetReflexField_le_source
      (fam K₁).sourcePrime_liesOver_target)
    (U : C.model.Opens) (hUc : IsClosed (U : Set C.model))
    (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set C.model), (C.action γ).toHom.base x ∈ (U : Set C.model))
    (π : Γ(baseScheme v₁.localRing, ⊤)) (hπ : π ≠ 0)
    (hs : ∀ K₂ : CompactOpenSubgroup Γ₂, Function.Surjective (C.levels K₂).proj)
    (hs₁ : ∀ K₁ : CompactOpenSubgroup Γ₁, Function.Surjective (P₁.levels K₁).proj)
    (ψ : P₁.model ⟶ C.model) [IsOpenImmersion ψ] (hψU : Set.range ψ.base ⊆ (U : Set C.model))
    (hψσ : ∀ γ : Γ₁, (P₁.action γ).toHom ≫ ψ = ψ ≫ (C.action (ϕ γ)).toHom)
    (hψη : ∀ x ∈ (U : Set C.model), C.structureMorphism x ∈ (baseScheme v₁.localRing).basicOpen π →
      x ∈ Set.range ψ.base)
    (hT4 : ∀ (K₁ : CompactOpenSubgroup Γ₁) (K₂ : CompactOpenSubgroup Γ₂)
      (hK : (P₁.level K₁).MapsTo (P₂.level K₂) (fam K₁).tripleMap.pairMap.hom),
      (P₁.levels K₁).proj ≫ GenericFibreLink.levelMap P₁ K₁ K₂ (fam K₁) (L3 K₁) hK ≫
        genericFibreProj (C.levels K₂).structMor = ψ ≫ (C.levels K₂).proj)
    (hA : ∀ K₁ : CompactOpenSubgroup Γ₁, ∀ (K : FiniteAdelicLevel G₂) (hK : (P₁.level K₁).MapsTo K (fam K₁).tripleMap.pairMap.hom),
      K.IsCompactOpen → K.subgroup ≤ (P₂.level (K₀ K₁)).subgroup →
        IsFinite (remark3214Hom B.toModelGeometryBoundary (fam K₁) K hK) ∧
        FormallyUnramified (remark3214Hom B.toModelGeometryBoundary (fam K₁) K hK))
    (hB : ∀ K₁ : CompactOpenSubgroup Γ₁, ∀ (K K' : FiniteAdelicLevel G₂) (hK : (P₁.level K₁).MapsTo K (fam K₁).tripleMap.pairMap.hom)
      (hK' : (P₁.level K₁).MapsTo K' (fam K₁).tripleMap.pairMap.hom) (hle : K.subgroup ≤ K'.subgroup),
      K.IsCompactOpen → K'.IsCompactOpen → K'.subgroup ≤ (P₂.level (K₀ K₁)).subgroup →
      remark3214Hom B.toModelGeometryBoundary (fam K₁) K hK ≫ pullback.fst _ _ ≫
          B.levelChange G₂ X₂ v₂ hle =
        remark3214Hom B.toModelGeometryBoundary (fam K₁) K' hK' ≫ pullback.fst _ _)
    (hLFT₁ : ∀ K₁ : CompactOpenSubgroup Γ₁, LocallyOfFiniteType (B.genericShimuraVariety G₁ (P₁.level K₁) X₁ _ v₁).structureMorphism)
    (hQC₁ : ∀ K₁ : CompactOpenSubgroup Γ₁, QuasiCompact (B.genericShimuraVariety G₁ (P₁.level K₁) X₁ _ v₁).structureMorphism)
    (hC : ∀ K₁ : CompactOpenSubgroup Γ₁, ∀ K : FiniteAdelicLevel G₂, K.IsCompactOpen → K.subgroup ≤ (P₂.level (K₀ K₁)).subgroup →
      IsSeparated (B.genericShimuraVariety G₂ K X₂ _ v₂).structureMorphism)
    (hC' : ∀ K₁ : CompactOpenSubgroup Γ₁, ∀ K : FiniteAdelicLevel G₂, K.IsCompactOpen → K.subgroup ≤ (P₂.level (K₀ K₁)).subgroup →
      LocallyOfFiniteType (B.genericShimuraVariety G₂ K X₂ _ v₂).structureMorphism)
    (hψinj : ∀ K₁ : CompactOpenSubgroup Γ₁, Function.Injective (B.hodgeDomainMap (fam K₁).tripleMap.pairMap))
    (hE : ∀ K₁ : CompactOpenSubgroup Γ₁, ∀ (x y : (B.hodgeDomain G₂ X₂).carrier) (g h : G₂.Points RationalFiniteAdeleRing),
      (adelicRelating (B.hodgeDomain G₂ X₂) (P₂.level (K₀ K₁)) x y g h).Finite)
    -- (F)
    (hF : ∀ K₁ : CompactOpenSubgroup Γ₁, ∀ (K : FiniteAdelicLevel G₂) (hK : (P₁.level K₁).MapsTo K (fam K₁).tripleMap.pairMap.hom),
      K.IsCompactOpen → K.subgroup ≤ (P₂.level (K₀ K₁)).subgroup →
        Flat (remark3214Hom B.toModelGeometryBoundary (fam K₁) K hK))   :
    ∀ K₁ : CompactOpenSubgroup Γ₁, ∃ K₂ : CompactOpenSubgroup Γ₂,
      K₁.toSubgroup.map ϕ ≤ K₂.toSubgroup ∧ Nonempty (ShimuraGenericData C ϕ U hUc hU K₁ K₂ π) := by
  intro K₁
  haveI := hLFT₁ K₁
  haveI := hQC₁ K₁
  obtain ⟨K₂, hK, hc, -, -, hopen⟩ := PrimeToPLevelLink.remark3215_generic_primeToP K₁ (K₀ K₁)
    (fam K₁) (L K₁) (by rw [hLϕ]; exact hϕc) (by rw [hLϕ]; exact hind) hbasis
    (by rw [hLϕ]; exact hmaps K₁) (hφ K₁) (hK₀H₂ K₁) (hA K₁) (hB K₁) (hC K₁) (hC' K₁)
    (hψinj K₁) (hE K₁) (hF K₁)
  haveI := GenericFibreLink.isOpenImmersion_levelMap P₁ K₁ K₂ (fam K₁) (L3 K₁) hK
  refine ⟨K₂, ?_, ⟨ShimuraGenericData.ofTowers C ϕ U hUc hU K₁ K₂ π hπ (hs K₂) P₁.levels
    P₁.isLimit P₁.transition_finite (hs₁ K₁) ψ hψU hψσ hψη
    (GenericFibreLink.levelMap P₁ K₁ K₂ (fam K₁) (L3 K₁) hK) (hT4 K₁ K₂ hK)⟩⟩
  rw [Subgroup.map_le_iff_le_comap, ← hLϕ K₁, hc]

end VasiuICM.Va3
