import RequestProject.Va3.ClosedPieceFullModel
import RequestProject.Va3.Lemma623Direction1Towers

/-!
# Va3 6.2.3, direction 1, from the Shimura towers

`embed_of_towers` gives input (I2) of the closed piece at every level `K₁` and below every `K₀ ⊇ ϕ(K₁)`,
from Va3 3.2.14/3.2.15 at finite level (`remark3215_generic_primeToP`, with the inputs (A)–(F) of 3.2.15),
(T3) `GenericFibreLink` and (T4) the compatibility of `ψ` with the level maps. `inputsOfTowers` collects
the inputs, and `lemma623Direction1` is the full model of `Sh(G₁,X₁)/H_{1,p}`.
Unlike `hdata_of_towers`, `ψ` need not be an open immersion and no piece `U` of `C.model` is given.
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

/-- **Input (I2) from the towers**: below every `K₀ ⊇ ϕ(K₁)` there is an embedded level. -/
theorem embed_of_towers {H₂ : FiniteAdelicLevel G₂} (C : FullPrimeToPSourceConclusion Γ₂ T)
    (P₁ : PrimeToPShimuraTower B G₁ X₁ v₁ Γ₁) (P₂ : PrimeToPShimuraTower B G₂ X₂ v₂ Γ₂)
    {A' : Type} [CommRing A'] [Algebra ℚ A']
    (fam : ∀ K₁ : CompactOpenSubgroup Γ₁, FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ (P₁.level K₁) H₂ v₁ v₂)
    (L : ∀ K₁, PrimeToPLevelLink P₁ P₂ (fam K₁).tripleMap.pairMap.hom A')
    (ϕ : Γ₁ →* Γ₂) (hLϕ : ∀ K₁, (L K₁).ϕ = ϕ) (hϕc : Continuous ϕ) (hind : Topology.IsInducing ϕ)
    (hbasis : ∀ s ∈ nhds (1 : Γ₂), ∃ K : CompactOpenSubgroup Γ₂, (K : Set Γ₂) ⊆ s)
    (K₀ : CompactOpenSubgroup Γ₁ → CompactOpenSubgroup Γ₂)
    (hφ : ∀ K₁, (fam K₁).tripleMap.pairMap.hom.IsClosedImmersion)
    (hK₀H₂ : ∀ K₁, (P₂.level (K₀ K₁)).subgroup ≤ H₂.subgroup)
    (L3 : ∀ K₁, GenericFibreLink C P₂ (fam K₁).targetReflexField_le_source
      (fam K₁).sourcePrime_liesOver_target)
    (ψ : P₁.model ⟶ C.model)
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
    (hF : ∀ K₁ : CompactOpenSubgroup Γ₁, ∀ (K : FiniteAdelicLevel G₂) (hK : (P₁.level K₁).MapsTo K (fam K₁).tripleMap.pairMap.hom),
      K.IsCompactOpen → K.subgroup ≤ (P₂.level (K₀ K₁)).subgroup →
        Flat (remark3214Hom B.toModelGeometryBoundary (fam K₁) K hK))
    (K₁ : CompactOpenSubgroup Γ₁) (K₀' : CompactOpenSubgroup Γ₂)
    (hmaps : K₁.toSubgroup.map ϕ ≤ K₀'.toSubgroup) (hmaps₀ : K₁.toSubgroup.map ϕ ≤ (K₀ K₁).toSubgroup) :
    ∃ K₂ : CompactOpenSubgroup Γ₂, K₂.toSubgroup ≤ K₀'.toSubgroup ∧
      Nonempty (ClosedPieceModel.GenericLevelEmbedding C ϕ P₁.levels ψ K₁ K₂) := by
  haveI := hLFT₁ K₁
  haveI := hQC₁ K₁
  set K₀'' := K₀'.inf (K₀ K₁)
  have hle'' : (P₂.level K₀'').subgroup ≤ (P₂.level (K₀ K₁)).subgroup :=
    P₂.level_mono (CompactOpenSubgroup.inf_le_right _ _)
  obtain ⟨K₂, hK, hc, hle, hcl, hopen⟩ := PrimeToPLevelLink.remark3215_generic_primeToP K₁ K₀''
    (fam K₁) (L K₁) (by rw [hLϕ]; exact hϕc) (by rw [hLϕ]; exact hind) hbasis
    (by rw [hLϕ]; exact le_inf hmaps hmaps₀) (hφ K₁) (hle''.trans (hK₀H₂ K₁))
    (fun K hK h1 h2 => hA K₁ K hK h1 (h2.trans hle''))
    (fun K K' hK hK' hkk h1 h2 h3 => hB K₁ K K' hK hK' hkk h1 h2 (h3.trans hle''))
    (fun K h1 h2 => hC K₁ K h1 (h2.trans hle''))
    (fun K h1 h2 => hC' K₁ K h1 (h2.trans hle''))
    (hψinj K₁)
    (fun x y g h => (hE K₁ x y g h).subset (adelicRelating_mono _ hle'' x y g h))
    (fun K hK h1 h2 => hF K₁ K hK h1 (h2.trans hle''))
  haveI := GenericFibreLink.isOpenImmersion_levelMap P₁ K₁ K₂ (fam K₁) (L3 K₁) hK
  refine ⟨K₂, hle.trans (CompactOpenSubgroup.inf_le_left _ _), ⟨?_⟩⟩
  refine
    { comap_eq := by rw [← hLϕ K₁]; exact hc
      j := GenericFibreLink.levelMap P₁ K₁ K₂ (fam K₁) (L3 K₁) hK
      isOpenImmersion := inferInstance
      isClosed_range := ?_
      fac := hT4 K₁ K₂ hK }
  have : IsClosedImmersion (GenericFibreLink.levelMap P₁ K₁ K₂ (fam K₁) (L3 K₁) hK) := by
    unfold GenericFibreLink.levelMap
    have h1 : IsClosedImmersion (P₁.levelIso K₁).hom := inferInstance
    have h3 : IsClosedImmersion ((L3 K₁).iso K₂).inv := inferInstance
    have h23 : IsClosedImmersion (remark3214Hom B.toModelGeometryBoundary (fam K₁) (P₂.level K₂) hK ≫
      ((L3 K₁).iso K₂).inv) := @IsClosedImmersion.comp _ _ _ _ _ hcl h3
    exact @IsClosedImmersion.comp _ _ _ _ _ h1 h23
  exact (GenericFibreLink.levelMap P₁ K₁ K₂ (fam K₁) (L3 K₁) hK).isClosedEmbedding.isClosed_range

/-- **The inputs of the closed piece, from the towers.** -/
def inputsOfTowers {H₂ : FiniteAdelicLevel G₂} (C : FullPrimeToPSourceConclusion Γ₂ T)
    (P₁ : PrimeToPShimuraTower B G₁ X₁ v₁ Γ₁) (P₂ : PrimeToPShimuraTower B G₂ X₂ v₂ Γ₂)
    {A' : Type} [CommRing A'] [Algebra ℚ A']
    (fam : ∀ K₁ : CompactOpenSubgroup Γ₁, FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ (P₁.level K₁) H₂ v₁ v₂)
    (L : ∀ K₁, PrimeToPLevelLink P₁ P₂ (fam K₁).tripleMap.pairMap.hom A')
    (ϕ : Γ₁ →* Γ₂) (hLϕ : ∀ K₁, (L K₁).ϕ = ϕ) (hϕc : Continuous ϕ) (hind : Topology.IsInducing ϕ)
    (hbasis : ∀ s ∈ nhds (1 : Γ₂), ∃ K : CompactOpenSubgroup Γ₂, (K : Set Γ₂) ⊆ s)
    (K₀ : CompactOpenSubgroup Γ₁ → CompactOpenSubgroup Γ₂)
    (hφ : ∀ K₁, (fam K₁).tripleMap.pairMap.hom.IsClosedImmersion)
    (hK₀H₂ : ∀ K₁, (P₂.level (K₀ K₁)).subgroup ≤ H₂.subgroup)
    (L3 : ∀ K₁, GenericFibreLink C P₂ (fam K₁).targetReflexField_le_source
      (fam K₁).sourcePrime_liesOver_target)
    (ψ : P₁.model ⟶ C.model)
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
    (hF : ∀ K₁ : CompactOpenSubgroup Γ₁, ∀ (K : FiniteAdelicLevel G₂) (hK : (P₁.level K₁).MapsTo K (fam K₁).tripleMap.pairMap.hom),
      K.IsCompactOpen → K.subgroup ≤ (P₂.level (K₀ K₁)).subgroup →
        Flat (remark3214Hom B.toModelGeometryBoundary (fam K₁) K hK))
    (hmaps : ∀ K₁, K₁.toSubgroup.map ϕ ≤ (K₀ K₁).toSubgroup)
    (hfinC : ∀ ⦃H H' : CompactOpenSubgroup Γ₂⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsFinite (C.levels.transition h))
    (ϖ : v₁.localRing) (hϖ : Irreducible ϖ)
    (hprop : ∀ K₂ : CompactOpenSubgroup Γ₂, IsCompact (ϕ ⁻¹' (K₂ : Set Γ₂)))
    (hs₁ : ∀ K₁ : CompactOpenSubgroup Γ₁, Function.Surjective (P₁.levels K₁).proj)
    (hψσ : ∀ γ : Γ₁, (P₁.action γ).toHom ≫ ψ = ψ ≫ (C.action (ϕ γ)).toHom)
    (hψo : ψ ≫ C.structureMorphism = P₁.structureMorphism ≫ genericInclusion v₁.localRing) :
    ClosedPieceModel.Inputs C ϕ P₁.levels ψ where
  finite := hfinC
  ϖ := ϖ
  irreducible := hϖ
  continuous := hϕc
  proper := hprop
  embed K₁ K₀' h := embed_of_towers C P₁ P₂ fam L ϕ hLϕ hϕc hind hbasis K₀ hφ hK₀H₂ L3 ψ hT4 hA hB hLFT₁ hQC₁ hC hC' hψinj hE hF K₁ K₀' h (hmaps K₁)
  surj := hs₁
  equivariant := hψσ
  bound K₁ := ⟨K₀ K₁, hmaps K₁⟩
  liesOver := hψo
  isLimit := P₁.isLimit
  finite₁ := P₁.transition_finite

/-- **Va3 6.2.3, direction 1, from the towers**: the full prime-to-`p` model of `Sh(G₁,X₁)/H_{1,p}`
inside the full model `C` of `(G₂,X₂)`, with generic fibre the tower `P₁`. -/
def lemma623Direction1 {H₂ : FiniteAdelicLevel G₂} (C : FullPrimeToPSourceConclusion Γ₂ T)
    (P₁ : PrimeToPShimuraTower B G₁ X₁ v₁ Γ₁) (P₂ : PrimeToPShimuraTower B G₂ X₂ v₂ Γ₂)
    {A' : Type} [CommRing A'] [Algebra ℚ A']
    (fam : ∀ K₁ : CompactOpenSubgroup Γ₁, FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ (P₁.level K₁) H₂ v₁ v₂)
    (L : ∀ K₁, PrimeToPLevelLink P₁ P₂ (fam K₁).tripleMap.pairMap.hom A')
    (ϕ : Γ₁ →* Γ₂) (hLϕ : ∀ K₁, (L K₁).ϕ = ϕ) (hϕc : Continuous ϕ) (hind : Topology.IsInducing ϕ)
    (hbasis : ∀ s ∈ nhds (1 : Γ₂), ∃ K : CompactOpenSubgroup Γ₂, (K : Set Γ₂) ⊆ s)
    (K₀ : CompactOpenSubgroup Γ₁ → CompactOpenSubgroup Γ₂)
    (hφ : ∀ K₁, (fam K₁).tripleMap.pairMap.hom.IsClosedImmersion)
    (hK₀H₂ : ∀ K₁, (P₂.level (K₀ K₁)).subgroup ≤ H₂.subgroup)
    (L3 : ∀ K₁, GenericFibreLink C P₂ (fam K₁).targetReflexField_le_source
      (fam K₁).sourcePrime_liesOver_target)
    (ψ : P₁.model ⟶ C.model)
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
    (hF : ∀ K₁ : CompactOpenSubgroup Γ₁, ∀ (K : FiniteAdelicLevel G₂) (hK : (P₁.level K₁).MapsTo K (fam K₁).tripleMap.pairMap.hom),
      K.IsCompactOpen → K.subgroup ≤ (P₂.level (K₀ K₁)).subgroup →
        Flat (remark3214Hom B.toModelGeometryBoundary (fam K₁) K hK))
    (hmaps : ∀ K₁, K₁.toSubgroup.map ϕ ≤ (K₀ K₁).toSubgroup)
    (hfinC : ∀ ⦃H H' : CompactOpenSubgroup Γ₂⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsFinite (C.levels.transition h))
    (ϖ : v₁.localRing) (hϖ : Irreducible ϖ)
    (hprop : ∀ K₂ : CompactOpenSubgroup Γ₂, IsCompact (ϕ ⁻¹' (K₂ : Set Γ₂)))
    (hs₁ : ∀ K₁ : CompactOpenSubgroup Γ₁, Function.Surjective (P₁.levels K₁).proj)
    (hψσ : ∀ γ : Γ₁, (P₁.action γ).toHom ≫ ψ = ψ ≫ (C.action (ϕ γ)).toHom)
    (hψo : ψ ≫ C.structureMorphism = P₁.structureMorphism ≫ genericInclusion v₁.localRing)
    (base₁ : CompactOpenSubgroup Γ₁) (hbase : base₁.toSubgroup.map ϕ ≤ C.baseLevel.toSubgroup)
    (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme v₁.localRing),
      T.IsHealthyRegular fY → DenseRange (genericFibreProj fY).base)
    (hsurj : Surjective (ClosedPieceModel.structureMorphism C ψ)) :
    FullPrimeToPSourceConclusion Γ₁ T :=
  ClosedPieceModel.closedPieceFullModel (inputsOfTowers C P₁ P₂ fam L ϕ hLϕ hϕc hind hbasis K₀ hφ hK₀H₂ L3 ψ hT4 hA hB hLFT₁ hQC₁ hC hC' hψinj hE hF hmaps hfinC ϖ hϖ hprop hs₁ hψσ hψo) base₁ hbase genericDense hsurj

end VasiuICM.Va3
