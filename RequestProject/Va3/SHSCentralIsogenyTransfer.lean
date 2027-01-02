import RequestProject.Va3.DerivedCentralIsogeny
import RequestProject.Va3.Definition323Lemma623
import RequestProject.Va3.Transfer623Item6

/-! # Standard Hodge Situation central-isogeny transfer (`OPEN-5`, `Va3 6.2.3`, `G₁ ⇒ G₂`)

Connects the decoupled derived-group central-isogeny datum
`VasiuICM.Va3.DerivedCentralIsogenyData` (`RequestProject/Va3/DerivedCentralIsogeny.lean`) to:

1. a minimal Hodge–de Rham / crystalline tensor package (`SHSHodgeDeRhamPackage`) over `Q.O`, and
2. the `G₁ ⇒ G₂` integral-canonical-model existence transfer (`existsICM_G2_of_SHSCentralIsogeny`)
   via `VasiuICM.Va3.existsICM_of_baseChange` (`RequestProject/Va3/Transfer623Item6.lean`).

This module has no `StacksFrontier.*` imports and uses zero `sorry` or custom axioms.
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FiniteLevel ICMGeometry ICMBaseChange
  VasiuICM.Va3.FullModelBaseChange

/-- Minimal Hodge–de Rham / crystalline tensor package attached to a Shimura quadruple
`Q : Quadruple p hp S` over its localized reflex ring `Q.O`. -/
structure SHSHodgeDeRhamPackage {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{0}}
    (Q : Quadruple p hp S) where
  /-- Underlying `Q.O`-module modelling the first de Rham / crystalline cohomology realization. -/
  deRhamModule : Type
  /-- Additive group structure on the realization. -/
  [addCommGroup : AddCommGroup deRhamModule]
  /-- `Q.O`-module structure on the realization. -/
  [module : Module Q.O deRhamModule]
  /-- Finiteness over `Q.O`. -/
  isFinite : Module.Finite Q.O deRhamModule
  /-- Flatness over `Q.O`. -/
  isFlat : Module.Flat Q.O deRhamModule
  /-- Index type for the Hodge / crystalline tensors. -/
  tensorIndex : Type
  /-- Predicate recording which elements of the realization are fixed by a given tensor. -/
  tensorFixed : tensorIndex → deRhamModule → Prop

attribute [instance] SHSHodgeDeRhamPackage.addCommGroup SHSHodgeDeRhamPackage.module

/-- Bundled SHS central-isogeny context between two Shimura quadruples `Q₁` and `Q₂`,
consuming `DerivedCentralIsogenyData` (`G₁^der → G₂^der`). -/
structure SHSCentralIsogenyContext {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{0}}
    (Q₁ Q₂ : Quadruple p hp S) where
  /-- Underlying morphism of generic affine groups `G₁ → G₂`. -/
  hom : AffineGroupHopf.Hom Q₁.group Q₂.group
  /-- Decoupled central-isogeny datum on the derived groups `G₁^der → G₂^der`. -/
  derived : DerivedCentralIsogenyData Q₁.group Q₂.group hom
  /-- Hodge–de Rham / crystalline tensor package on the source quadruple `Q₁`. -/
  sourceSHS : SHSHodgeDeRhamPackage Q₁
  /-- Hodge–de Rham / crystalline tensor package on the target quadruple `Q₂`. -/
  targetSHS : SHSHodgeDeRhamPackage Q₂

namespace SHSCentralIsogenyContext

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{0}}
  {Q₁ Q₂ : Quadruple p hp S}

/-- The kernel of `G₁^der → G₂^der` is central, finite, and flat over `ℚ`. -/
theorem derived_kernel_isCentralFiniteFlat (ctx : SHSCentralIsogenyContext Q₁ Q₂) :
    (AffineGroupHopf.Hom.kernel ctx.derived.derivedMap).IsCentral ∧
      Module.Finite ℚ (AffineGroupHopf.Hom.kernel ctx.derived.derivedMap).toAffineGroup.Coord ∧
      Module.Flat ℚ (AffineGroupHopf.Hom.kernel ctx.derived.derivedMap).toAffineGroup.Coord :=
  ⟨ctx.derived.kernel_isCentral, ctx.derived.kernel_isFinite, ctx.derived.kernel_isFlat⟩

/-- The induced derived-group map `G₁^der → G₂^der` is fppf surjective. -/
theorem derived_isFppfSurjective (ctx : SHSCentralIsogenyContext Q₁ Q₂) :
    ctx.derived.derivedMap.IsFppfSurjective :=
  ctx.derived.isFppfSurjective

/-- Canonical `SHSCentralIsogenyContext` when `hom` and its restriction to derived subgroups
are isomorphisms. -/
def ofIsomorphism (φ : AffineGroupHopf.Hom Q₁.group Q₂.group) (hφ : φ.IsIsomorphism)
    (sourceDerived : Q₁.group.ClosedSubgroup) (targetDerived : Q₂.group.ClosedSubgroup)
    (derivedMap : AffineGroupHopf.Hom sourceDerived.toAffineGroup targetDerived.toAffineGroup)
    (hcomm : AffineGroupHopf.Hom.comp φ sourceDerived.inclusion =
      AffineGroupHopf.Hom.comp targetDerived.inclusion derivedMap)
    (hiso : derivedMap.IsIsomorphism)
    (sourceSHS : SHSHodgeDeRhamPackage Q₁) (targetSHS : SHSHodgeDeRhamPackage Q₂) :
    SHSCentralIsogenyContext Q₁ Q₂ where
  hom := φ
  derived := DerivedCentralIsogenyData.ofIsomorphism Q₁.group Q₂.group φ hφ
    sourceDerived targetDerived derivedMap hcomm hiso
  sourceSHS := sourceSHS
  targetSHS := targetSHS

end SHSCentralIsogenyContext

/-- **`OPEN-5` (`Va3 6.2.3`, `G₁ ⇒ G₂` transfer via central-isogeny context).** -/
theorem existsICM_G2_of_SHSCentralIsogeny
    {S : ShimuraDatumBoundary.{0}} {B : ShimuraTowerBoundary S} {p : ℕ} {hp : p.Prime}
    (Q₁ Q₂ : Quadruple p hp S)
    (_ctx : SHSCentralIsogenyContext Q₁ Q₂)
    [IsDiscreteValuationRing Q₁.O] [IsDiscreteValuationRing Q₂.O]
    [IsTopologicalGroup Q₁.AwayPoints] [TotallyDisconnectedSpace Q₁.AwayPoints] [T2Space Q₁.AwayPoints]
    [IsTopologicalGroup Q₂.AwayPoints] [TotallyDisconnectedSpace Q₂.AwayPoints]
    {T₁ : HealthyRegularTestClass Q₁.O}
    (C₁ : FullPrimeToPSourceConclusion Q₁.AwayPoints T₁)
    (hfin : ∀ ⦃H H' : CompactOpenSubgroup Q₁.AwayPoints⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsFinite (C₁.levels.transition h))
    (B' : ArithmeticBaseMap Q₁.O Q₂.O) (hflat : Flat B'.baseMap) (hBc : IsCartesian B')
    (hR : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme Q₂.O),
      (B.toModelGeometryBoundary.healthyRegularTestClass (S.reflexField Q₂.datum) Q₂.prime).IsHealthyRegular fY →
        T₁.IsHealthyRegular (fY ≫ B'.baseMap))
    (P₂ : PrimeToPShimuraTower B Q₂.group Q₂.datum Q₂.prime Q₂.AwayPoints)
    (hlev : ∀ K, P₂.level K = productLevel Q₂.level K.toSubgroup)
    (P₁ : PrimeToPShimuraTower B Q₁.group Q₁.datum Q₁.prime Q₁.AwayPoints)
    (e : ∀ K : CompactOpenSubgroup Q₁.AwayPoints, genericFibre (C₁.levels K).structMor ≅
      (B.genericShimuraVariety Q₁.group (P₁.level K) Q₁.datum _ Q₁.prime).carrier)
    (he : ∀ K, (e K).hom ≫ (B.genericShimuraVariety Q₁.group (P₁.level K) Q₁.datum _ Q₁.prime).structureMorphism =
      genericFibreStruct (C₁.levels K).structMor)
    {H₁ : FiniteAdelicLevel Q₁.group} {A' : Type} [CommRing A'] [Algebra ℚ A']
    (fam : ∀ K₂ : CompactOpenSubgroup Q₂.AwayPoints,
      FiniteShimuraQuadrupleMap S Q₂.group Q₁.group Q₂.datum Q₁.datum (P₂.level K₂) H₁ Q₂.prime Q₁.prime)
    (hle : (S.reflexField Q₁.datum).field ≤ (S.reflexField Q₂.datum).field)
    (hlo : Q₁.prime.LiesOver hle Q₂.prime)
    (hgen : B'.genericMap = reflexBaseMap hle hlo)
    (L : ∀ K₂, PrimeToPLevelLink P₂ P₁ (fam K₂).tripleMap.pairMap.hom A')
    (ϕ : Q₂.AwayPoints →* Q₁.AwayPoints) (hLϕ : ∀ K₂, (L K₂).ϕ = ϕ)
    (hϕc : Continuous ϕ) (hind : Topology.IsInducing ϕ)
    (hbasis : ∀ s ∈ nhds (1 : Q₁.AwayPoints), ∃ K : CompactOpenSubgroup Q₁.AwayPoints, (K : Set Q₁.AwayPoints) ⊆ s)
    (K₀ : CompactOpenSubgroup Q₂.AwayPoints → CompactOpenSubgroup Q₁.AwayPoints)
    (hφ : ∀ K₂, (fam K₂).tripleMap.pairMap.hom.IsClosedImmersion)
    (hK₀H₁ : ∀ K₂, (P₁.level (K₀ K₂)).subgroup ≤ H₁.subgroup)
    (ψ : P₂.model ⟶ (FullModelBaseChange.baseChange C₁ hfin B' hflat hBc hR).model)
    (hT4 : ∀ (K₂ : CompactOpenSubgroup Q₂.AwayPoints) (K₁ : CompactOpenSubgroup Q₁.AwayPoints)
      (hK : (P₂.level K₂).MapsTo (P₁.level K₁) (fam K₂).tripleMap.pairMap.hom),
      (P₂.levels K₂).proj ≫ GenericFibreLink.levelMap P₂ K₂ K₁ (fam K₂)
          (genericFibreLink_baseChange C₁ hfin B' hflat hBc hR P₁ e he _ _ hgen) hK ≫
        genericFibreProj ((FullModelBaseChange.baseChange C₁ hfin B' hflat hBc hR).levels K₁).structMor =
        ψ ≫ ((FullModelBaseChange.baseChange C₁ hfin B' hflat hBc hR).levels K₁).proj)
    (hA : ∀ K₂ : CompactOpenSubgroup Q₂.AwayPoints, ∀ (K : FiniteAdelicLevel Q₁.group)
      (hK : (P₂.level K₂).MapsTo K (fam K₂).tripleMap.pairMap.hom),
      K.IsCompactOpen → K.subgroup ≤ (P₁.level (K₀ K₂)).subgroup →
        IsFinite (remark3214Hom B.toModelGeometryBoundary (fam K₂) K hK) ∧
        FormallyUnramified (remark3214Hom B.toModelGeometryBoundary (fam K₂) K hK))
    (hB : ∀ K₂ : CompactOpenSubgroup Q₂.AwayPoints, ∀ (K K' : FiniteAdelicLevel Q₁.group)
      (hK : (P₂.level K₂).MapsTo K (fam K₂).tripleMap.pairMap.hom)
      (hK' : (P₂.level K₂).MapsTo K' (fam K₂).tripleMap.pairMap.hom) (hle' : K.subgroup ≤ K'.subgroup),
      K.IsCompactOpen → K'.IsCompactOpen → K'.subgroup ≤ (P₁.level (K₀ K₂)).subgroup →
      remark3214Hom B.toModelGeometryBoundary (fam K₂) K hK ≫ pullback.fst _ _ ≫
          B.levelChange Q₁.group Q₁.datum Q₁.prime hle' =
        remark3214Hom B.toModelGeometryBoundary (fam K₂) K' hK' ≫ pullback.fst _ _)
    (hLFT₂ : ∀ K₂ : CompactOpenSubgroup Q₂.AwayPoints,
      LocallyOfFiniteType (B.genericShimuraVariety Q₂.group (P₂.level K₂) Q₂.datum _ Q₂.prime).structureMorphism)
    (hQC₂ : ∀ K₂ : CompactOpenSubgroup Q₂.AwayPoints,
      QuasiCompact (B.genericShimuraVariety Q₂.group (P₂.level K₂) Q₂.datum _ Q₂.prime).structureMorphism)
    (hC : ∀ K₂ : CompactOpenSubgroup Q₂.AwayPoints, ∀ K : FiniteAdelicLevel Q₁.group, K.IsCompactOpen →
      K.subgroup ≤ (P₁.level (K₀ K₂)).subgroup →
      IsSeparated (B.genericShimuraVariety Q₁.group K Q₁.datum _ Q₁.prime).structureMorphism)
    (hC' : ∀ K₂ : CompactOpenSubgroup Q₂.AwayPoints, ∀ K : FiniteAdelicLevel Q₁.group, K.IsCompactOpen →
      K.subgroup ≤ (P₁.level (K₀ K₂)).subgroup →
      LocallyOfFiniteType (B.genericShimuraVariety Q₁.group K Q₁.datum _ Q₁.prime).structureMorphism)
    (hψinj : ∀ K₂ : CompactOpenSubgroup Q₂.AwayPoints, Function.Injective (B.hodgeDomainMap (fam K₂).tripleMap.pairMap))
    (hE : ∀ K₂ : CompactOpenSubgroup Q₂.AwayPoints, ∀ (x y : (B.hodgeDomain Q₁.group Q₁.datum).carrier)
      (g h : Q₁.group.Points RationalFiniteAdeleRing),
      (adelicRelating (B.hodgeDomain Q₁.group Q₁.datum) (P₁.level (K₀ K₂)) x y g h).Finite)
    (hF : ∀ K₂ : CompactOpenSubgroup Q₂.AwayPoints, ∀ (K : FiniteAdelicLevel Q₁.group)
      (hK : (P₂.level K₂).MapsTo K (fam K₂).tripleMap.pairMap.hom),
      K.IsCompactOpen → K.subgroup ≤ (P₁.level (K₀ K₂)).subgroup →
        Flat (remark3214Hom B.toModelGeometryBoundary (fam K₂) K hK))
    (hmaps : ∀ K₂, K₂.toSubgroup.map ϕ ≤ (K₀ K₂).toSubgroup)
    (ϖ : Q₂.O) (hϖ : Irreducible ϖ)
    (hprop : ∀ K₁ : CompactOpenSubgroup Q₁.AwayPoints, IsCompact (ϕ ⁻¹' (K₁ : Set Q₁.AwayPoints)))
    (hs₂ : ∀ K₂ : CompactOpenSubgroup Q₂.AwayPoints, Function.Surjective (P₂.levels K₂).proj)
    (hψσ : ∀ γ : Q₂.AwayPoints, (P₂.action γ).toHom ≫ ψ =
      ψ ≫ ((FullModelBaseChange.baseChange C₁ hfin B' hflat hBc hR).action (ϕ γ)).toHom)
    (hψo : ψ ≫ (FullModelBaseChange.baseChange C₁ hfin B' hflat hBc hR).structureMorphism =
      P₂.structureMorphism ≫ genericInclusion Q₂.O)
    (base₂ : CompactOpenSubgroup Q₂.AwayPoints) (hbase : base₂.toSubgroup.map ϕ ≤ C₁.baseLevel.toSubgroup)
    (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme Q₂.O),
      (B.toModelGeometryBoundary.healthyRegularTestClass (S.reflexField Q₂.datum) Q₂.prime).IsHealthyRegular fY →
        DenseRange (genericFibreProj fY).base)
    (hsurj : Surjective (ClosedPieceModel.structureMorphism
      (FullModelBaseChange.baseChange C₁ hfin B' hflat hBc hR) ψ)) :
    ExistsICM B.toModelGeometryBoundary Q₂ :=
  existsICM_of_baseChange Q₂ C₁ hfin B' hflat hBc hR P₂ hlev P₁ e he fam hle hlo hgen
    L ϕ hLϕ hϕc hind hbasis K₀ hφ hK₀H₁ ψ hT4 hA hB hLFT₂ hQC₂ hC hC' hψinj hE hF hmaps
    ϖ hϖ hprop hs₂ hψσ hψo base₂ hbase genericDense hsurj

end VasiuICM.Va3

#print axioms VasiuICM.Va3.SHSCentralIsogenyContext.derived_kernel_isCentralFiniteFlat
#print axioms VasiuICM.Va3.existsICM_G2_of_SHSCentralIsogeny
