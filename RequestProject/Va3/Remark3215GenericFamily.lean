import RequestProject.Va3.Remark3215Generic
import RequestProject.Va3.Remark3214TowerAway

/-!
# Va3 3.2.15, generic part, for a given family of target levels

For the full model the target levels are `H_{2,p} × K₂`; `remark3215_generic_of_family` finds the
open and closed immersion at a member of a given family of such levels.
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {S : ShimuraDatumBoundary.{0}} (B : ShimuraTowerBoundary S)

/-- **Va3 3.2.15, generic part, for a given family of target levels** (e.g. levels with a fixed
`p`-part): as `remark3215_generic_of_inputs`, but the family `𝒦` of compact open levels below `K₀`
is given, with `φ⁻¹(⨅ 𝒦) = H₁` and the condition after `ρ`, and the level found is a member of it. -/
theorem remark3215_generic_of_family
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ} {X₁ X₂ : S.Datum}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂)
    (hφ : f.tripleMap.pairMap.hom.IsClosedImmersion) (hH₁ : H₁.IsCompactOpen)
    (K₀ : FiniteAdelicLevel G₂) (hK₀H₂ : K₀.subgroup ≤ H₂.subgroup)
    {ι : Type} [Preorder ι] [Nonempty ι] (𝒦 : ι → FiniteAdelicLevel G₂)
    (hmono : ∀ {i j : ι}, i ≤ j → (𝒦 i).subgroup ≤ (𝒦 j).subgroup)
    (hdir : ∀ i j : ι, ∃ k, k ≤ i ∧ k ≤ j)
    (h𝒦 : ∀ i, H₁.MapsTo (𝒦 i) f.tripleMap.pairMap.hom)
    (hco : ∀ i, (𝒦 i).IsCompactOpen ∧ (𝒦 i).subgroup ≤ K₀.subgroup)
    {A' : Type} [CommRing A'] [Algebra ℚ A'] (ρ : RationalFiniteAdeleRing →ₐ[ℚ] A')
    (hι : Function.Injective (ρ.comp (Algebra.ofId ℚ RationalFiniteAdeleRing)))
    (h1 : (⨅ i, (𝒦 i).subgroup).comap
      (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing) f.tripleMap.pairMap.hom) =
        H₁.subgroup)
    (h2 : ∀ k ∈ (⨅ i, (𝒦 i).subgroup), AffineGroupHopf.Points.mapAlg G₂ ρ k ∈
      Set.range (AffineGroupHopf.Hom.pointsMap (A := A') f.tripleMap.pairMap.hom))
    (hA : ∀ (K : FiniteAdelicLevel G₂) (hK : H₁.MapsTo K f.tripleMap.pairMap.hom),
      K.IsCompactOpen → K.subgroup ≤ K₀.subgroup →
        IsFinite (remark3214Hom B.toModelGeometryBoundary f K hK) ∧
        FormallyUnramified (remark3214Hom B.toModelGeometryBoundary f K hK))
    (hB : ∀ (K K' : FiniteAdelicLevel G₂) (hK : H₁.MapsTo K f.tripleMap.pairMap.hom)
      (hK' : H₁.MapsTo K' f.tripleMap.pairMap.hom) (hle : K.subgroup ≤ K'.subgroup),
      K.IsCompactOpen → K'.IsCompactOpen → K'.subgroup ≤ K₀.subgroup →
      remark3214Hom B.toModelGeometryBoundary f K hK ≫ pullback.fst _ _ ≫
          B.levelChange G₂ X₂ v₂ hle =
        remark3214Hom B.toModelGeometryBoundary f K' hK' ≫ pullback.fst _ _)
    [LocallyOfFiniteType (B.genericShimuraVariety G₁ H₁ X₁ _ v₁).structureMorphism]
    [QuasiCompact (B.genericShimuraVariety G₁ H₁ X₁ _ v₁).structureMorphism]
    (hC : ∀ K : FiniteAdelicLevel G₂, K.IsCompactOpen → K.subgroup ≤ K₀.subgroup →
      IsSeparated (B.genericShimuraVariety G₂ K X₂ _ v₂).structureMorphism)
    (hC' : ∀ K : FiniteAdelicLevel G₂, K.IsCompactOpen → K.subgroup ≤ K₀.subgroup →
      LocallyOfFiniteType (B.genericShimuraVariety G₂ K X₂ _ v₂).structureMorphism)
    (hψinj : Function.Injective (B.hodgeDomainMap f.tripleMap.pairMap))
    (hE : ∀ (x y : (B.hodgeDomain G₂ X₂).carrier) (g h : G₂.Points RationalFiniteAdeleRing),
      (adelicRelating (B.hodgeDomain G₂ X₂) K₀ x y g h).Finite)
    -- (F)
    (hF : ∀ (K : FiniteAdelicLevel G₂) (hK : H₁.MapsTo K f.tripleMap.pairMap.hom),
      K.IsCompactOpen → K.subgroup ≤ K₀.subgroup →
        Flat (remark3214Hom B.toModelGeometryBoundary f K hK)) :
    ∃ i, IsClosedImmersion (remark3214Hom B.toModelGeometryBoundary f (𝒦 i) (h𝒦 i)) ∧
      IsOpenImmersion (remark3214Hom B.toModelGeometryBoundary f (𝒦 i) (h𝒦 i)) := by
  haveI : ∀ i, IsFinite (remark3214Hom B.toModelGeometryBoundary f (𝒦 i) (h𝒦 i)) :=
    fun i => (hA _ _ (hco i).1 (hco i).2).1
  haveI : ∀ i, FormallyUnramified (remark3214Hom B.toModelGeometryBoundary f (𝒦 i) (h𝒦 i)) :=
    fun i => (hA _ _ (hco i).1 (hco i).2).2
  haveI : ∀ i, IsSeparated (B.genericShimuraVariety G₂ (𝒦 i) X₂ _ v₂).structureMorphism :=
    fun i => hC _ (hco i).1 (hco i).2
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨i, hi⟩ := exists_closedImmersion_remark3214Hom_away B f hφ 𝒦 hmono hdir h𝒦 ρ hι h1 h2
    (fun {i j} hij => hB _ _ (h𝒦 i) (h𝒦 j) (hmono hij) (hco i).1 (hco j).1 (hco j).2)
    hψinj i₀ (fun x y g h => (hE x y g h).subset
      (adelicRelating_mono _ (hco i₀).2 x y g h))
  refine ⟨i, hi, ?_⟩
  haveI := hF _ (h𝒦 i) (hco i).1 (hco i).2
  haveI := hC' _ (hco i).1 (hco i).2
  haveI : IsLocallyNoetherian (ICMGeometry.genericBase v₁.localRing) :=
    (inferInstance : IsLocallyNoetherian (Spec (CommRingCat.of (FractionRing v₁.localRing))))
  haveI : IsLocallyNoetherian (towerTarget B f (𝒦 i)) := inferInstance
  exact isOpenImmersion_of_isClosedImmersion_of_flat _

end VasiuICM.Va3
