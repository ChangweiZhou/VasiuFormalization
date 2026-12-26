import RequestProject.Va3.BaseChangeGenericLink
import RequestProject.Va3.ClosedPieceICM
import RequestProject.Va3.ClosedPieceFromTowers

/-!
# Va3 6.2.3, direction 1, transfer item 6: `ExistsICM` for `Q₁` from a full model of `(G₂,X₂)` over `O_(v₂)`

`existsICM_of_baseChange`: a full model `C₂` of `(G₂,X₂)` over `O_(v₂)` with finite transitions whose levels
have the boundary's `Sh_{P₂.level K}(G₂,X₂)` as generic fibres (the identification of an integral canonical
model), base changed along a flat cartesian `O_(v₂) → O_(v₁)` that induces the reflex-field inclusion
(`FullModelBaseChange.baseChange`, OPEN-10), gives `ExistsICM` for `Q₁` through the closed piece, with (T3)
proved (`genericFibreLink_baseChange`) and the remaining Shimura inputs of `inputsOfTowers` as hypotheses.
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FiniteLevel ICMGeometry ICMBaseChange
  VasiuICM.Va3.FullModelBaseChange

variable {S : ShimuraDatumBoundary.{0}} {B : ShimuraTowerBoundary S} {p : ℕ} {hp : p.Prime}
  (Q₁ : Quadruple p hp S) [IsDiscreteValuationRing Q₁.O] [IsTopologicalGroup Q₁.AwayPoints]
  [TotallyDisconnectedSpace Q₁.AwayPoints]
  {G₂ : AffineGroupHopf.{0, 0} ℚ} {X₂ : S.Datum} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
  [IsDomain v₂.localRing] [IsDiscreteValuationRing v₂.localRing]
  {Γ₂ : Type} [Group Γ₂] [TopologicalSpace Γ₂] [IsTopologicalGroup Γ₂] [TotallyDisconnectedSpace Γ₂]
  [T2Space Γ₂]

/-- **Transfer item 6 of Va3 6.2.3, direction 1 (OPEN-10 closed).** -/
theorem existsICM_of_baseChange {T₂ : HealthyRegularTestClass v₂.localRing}
    (C₂ : FullPrimeToPSourceConclusion Γ₂ T₂)
    (hfin : ∀ ⦃H H' : CompactOpenSubgroup Γ₂⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsFinite (C₂.levels.transition h))
    (B' : ArithmeticBaseMap v₂.localRing Q₁.O) (hflat : Flat B'.baseMap) (hBc : IsCartesian B')
    (hR : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme Q₁.O),
      (B.toModelGeometryBoundary.healthyRegularTestClass (S.reflexField Q₁.datum) Q₁.prime).IsHealthyRegular fY →
        T₂.IsHealthyRegular (fY ≫ B'.baseMap))
    (P₁ : PrimeToPShimuraTower B Q₁.group Q₁.datum Q₁.prime Q₁.AwayPoints)
    (hlev : ∀ K, P₁.level K = productLevel Q₁.level K.toSubgroup)
    (P₂ : PrimeToPShimuraTower B G₂ X₂ v₂ Γ₂)
    (e : ∀ K : CompactOpenSubgroup Γ₂, genericFibre (C₂.levels K).structMor ≅
      (B.genericShimuraVariety G₂ (P₂.level K) X₂ _ v₂).carrier)
    (he : ∀ K, (e K).hom ≫ (B.genericShimuraVariety G₂ (P₂.level K) X₂ _ v₂).structureMorphism =
      genericFibreStruct (C₂.levels K).structMor)
    {H₂ : FiniteAdelicLevel G₂} {A' : Type} [CommRing A'] [Algebra ℚ A']
    (fam : ∀ K₁ : CompactOpenSubgroup Q₁.AwayPoints,
      FiniteShimuraQuadrupleMap S Q₁.group G₂ Q₁.datum X₂ (P₁.level K₁) H₂ Q₁.prime v₂)
    (hle : (S.reflexField X₂).field ≤ (S.reflexField Q₁.datum).field) (hlo : v₂.LiesOver hle Q₁.prime)
    (hgen : B'.genericMap = reflexBaseMap hle hlo)
    (L : ∀ K₁, PrimeToPLevelLink P₁ P₂ (fam K₁).tripleMap.pairMap.hom A')
    (ϕ : Q₁.AwayPoints →* Γ₂) (hLϕ : ∀ K₁, (L K₁).ϕ = ϕ) (hϕc : Continuous ϕ) (hind : Topology.IsInducing ϕ)
    (hbasis : ∀ s ∈ nhds (1 : Γ₂), ∃ K : CompactOpenSubgroup Γ₂, (K : Set Γ₂) ⊆ s)
    (K₀ : CompactOpenSubgroup Q₁.AwayPoints → CompactOpenSubgroup Γ₂)
    (hφ : ∀ K₁, (fam K₁).tripleMap.pairMap.hom.IsClosedImmersion)
    (hK₀H₂ : ∀ K₁, (P₂.level (K₀ K₁)).subgroup ≤ H₂.subgroup)
    (ψ : P₁.model ⟶ (FullModelBaseChange.baseChange C₂ hfin B' hflat hBc hR).model)
    (hT4 : ∀ (K₁ : CompactOpenSubgroup Q₁.AwayPoints) (K₂ : CompactOpenSubgroup Γ₂)
      (hK : (P₁.level K₁).MapsTo (P₂.level K₂) (fam K₁).tripleMap.pairMap.hom),
      (P₁.levels K₁).proj ≫ GenericFibreLink.levelMap P₁ K₁ K₂ (fam K₁)
          (genericFibreLink_baseChange C₂ hfin B' hflat hBc hR P₂ e he _ _ hgen) hK ≫
        genericFibreProj ((FullModelBaseChange.baseChange C₂ hfin B' hflat hBc hR).levels K₂).structMor =
        ψ ≫ ((FullModelBaseChange.baseChange C₂ hfin B' hflat hBc hR).levels K₂).proj)
    (hA : ∀ K₁ : CompactOpenSubgroup Q₁.AwayPoints, ∀ (K : FiniteAdelicLevel G₂)
      (hK : (P₁.level K₁).MapsTo K (fam K₁).tripleMap.pairMap.hom),
      K.IsCompactOpen → K.subgroup ≤ (P₂.level (K₀ K₁)).subgroup →
        IsFinite (remark3214Hom B.toModelGeometryBoundary (fam K₁) K hK) ∧
        FormallyUnramified (remark3214Hom B.toModelGeometryBoundary (fam K₁) K hK))
    (hB : ∀ K₁ : CompactOpenSubgroup Q₁.AwayPoints, ∀ (K K' : FiniteAdelicLevel G₂)
      (hK : (P₁.level K₁).MapsTo K (fam K₁).tripleMap.pairMap.hom)
      (hK' : (P₁.level K₁).MapsTo K' (fam K₁).tripleMap.pairMap.hom) (hle : K.subgroup ≤ K'.subgroup),
      K.IsCompactOpen → K'.IsCompactOpen → K'.subgroup ≤ (P₂.level (K₀ K₁)).subgroup →
      remark3214Hom B.toModelGeometryBoundary (fam K₁) K hK ≫ pullback.fst _ _ ≫
          B.levelChange G₂ X₂ v₂ hle =
        remark3214Hom B.toModelGeometryBoundary (fam K₁) K' hK' ≫ pullback.fst _ _)
    (hLFT₁ : ∀ K₁ : CompactOpenSubgroup Q₁.AwayPoints,
      LocallyOfFiniteType (B.genericShimuraVariety Q₁.group (P₁.level K₁) Q₁.datum _ Q₁.prime).structureMorphism)
    (hQC₁ : ∀ K₁ : CompactOpenSubgroup Q₁.AwayPoints,
      QuasiCompact (B.genericShimuraVariety Q₁.group (P₁.level K₁) Q₁.datum _ Q₁.prime).structureMorphism)
    (hC : ∀ K₁ : CompactOpenSubgroup Q₁.AwayPoints, ∀ K : FiniteAdelicLevel G₂, K.IsCompactOpen →
      K.subgroup ≤ (P₂.level (K₀ K₁)).subgroup →
      IsSeparated (B.genericShimuraVariety G₂ K X₂ _ v₂).structureMorphism)
    (hC' : ∀ K₁ : CompactOpenSubgroup Q₁.AwayPoints, ∀ K : FiniteAdelicLevel G₂, K.IsCompactOpen →
      K.subgroup ≤ (P₂.level (K₀ K₁)).subgroup →
      LocallyOfFiniteType (B.genericShimuraVariety G₂ K X₂ _ v₂).structureMorphism)
    (hψinj : ∀ K₁ : CompactOpenSubgroup Q₁.AwayPoints, Function.Injective (B.hodgeDomainMap (fam K₁).tripleMap.pairMap))
    (hE : ∀ K₁ : CompactOpenSubgroup Q₁.AwayPoints, ∀ (x y : (B.hodgeDomain G₂ X₂).carrier)
      (g h : G₂.Points RationalFiniteAdeleRing),
      (adelicRelating (B.hodgeDomain G₂ X₂) (P₂.level (K₀ K₁)) x y g h).Finite)
    (hF : ∀ K₁ : CompactOpenSubgroup Q₁.AwayPoints, ∀ (K : FiniteAdelicLevel G₂)
      (hK : (P₁.level K₁).MapsTo K (fam K₁).tripleMap.pairMap.hom),
      K.IsCompactOpen → K.subgroup ≤ (P₂.level (K₀ K₁)).subgroup →
        Flat (remark3214Hom B.toModelGeometryBoundary (fam K₁) K hK))
    (hmaps : ∀ K₁, K₁.toSubgroup.map ϕ ≤ (K₀ K₁).toSubgroup)
    (ϖ : Q₁.O) (hϖ : Irreducible ϖ)
    (hprop : ∀ K₂ : CompactOpenSubgroup Γ₂, IsCompact (ϕ ⁻¹' (K₂ : Set Γ₂)))
    (hs₁ : ∀ K₁ : CompactOpenSubgroup Q₁.AwayPoints, Function.Surjective (P₁.levels K₁).proj)
    (hψσ : ∀ γ : Q₁.AwayPoints, (P₁.action γ).toHom ≫ ψ =
      ψ ≫ ((FullModelBaseChange.baseChange C₂ hfin B' hflat hBc hR).action (ϕ γ)).toHom)
    (hψo : ψ ≫ (FullModelBaseChange.baseChange C₂ hfin B' hflat hBc hR).structureMorphism =
      P₁.structureMorphism ≫ genericInclusion Q₁.O)
    (base₁ : CompactOpenSubgroup Q₁.AwayPoints) (hbase : base₁.toSubgroup.map ϕ ≤ C₂.baseLevel.toSubgroup)
    (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme Q₁.O),
      (B.toModelGeometryBoundary.healthyRegularTestClass (S.reflexField Q₁.datum) Q₁.prime).IsHealthyRegular fY →
        DenseRange (genericFibreProj fY).base)
    (hsurj : Surjective (ClosedPieceModel.structureMorphism
      (FullModelBaseChange.baseChange C₂ hfin B' hflat hBc hR) ψ)) :
    ExistsICM B.toModelGeometryBoundary Q₁ :=
  existsICM_of_closedPiece B Q₁ (FullModelBaseChange.baseChange C₂ hfin B' hflat hBc hR) P₁ hlev
    (inputsOfTowers (FullModelBaseChange.baseChange C₂ hfin B' hflat hBc hR) P₁ P₂ fam L ϕ hLϕ hϕc hind
      hbasis K₀ hφ hK₀H₂ (fun _ => genericFibreLink_baseChange C₂ hfin B' hflat hBc hR P₂ e he _ _ hgen) ψ
      hT4 hA hB hLFT₁ hQC₁ hC hC' hψinj hE hF hmaps
      (FullModelBaseChange.baseChange_finite C₂ hfin B' hflat hBc hR) ϖ hϖ hprop hs₁ hψσ hψo)
    base₁ hbase genericDense hsurj

end VasiuICM.Va3
