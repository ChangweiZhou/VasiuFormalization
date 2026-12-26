import RequestProject.Va3.Remark3214Boundary
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Va3 Remark 3.2.15, generic part: open and closed when `G^der = G₁^der`

Va3 3.2.15 (paper l. 2012–2016): if moreover `G^der = G₁^der`, then `Sh_H(G,X)` is an open closed
subscheme of `Sh_{H₁}(G₁,X₁)_{E}` (and `E(G,X) = E(G₁,X₁)` by [De1, 3.8], so the base change is
trivial). Here: if the comparison morphism of 3.2.14 at a level `K` is a closed immersion and is
flat (input (F): when the derived groups agree, `X → X₁` is a union of components of `X₁` and the
morphism is étale; [De1, 1.15, 3.8] via the complex uniformization), then it is an open immersion,
because a flat monomorphism locally of finite presentation is an open immersion
(`IsOpenImmersion.of_flat_of_mono`). The equality of reflex fields is not used here.

This is the generic part only. The integral statement ("`𝓜` is open closed in `𝓜₁`") needs the link
between integral models and the boundary's Shimura varieties, which is not yet formalized.
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {S : ShimuraDatumBoundary.{0}} (B : ShimuraTowerBoundary S)

/-- A flat closed immersion locally of finite type over a locally Noetherian target is an open
and closed immersion. -/
theorem isOpenImmersion_of_isClosedImmersion_of_flat {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsClosedImmersion f] [Flat f] [IsLocallyNoetherian Y] : IsOpenImmersion f :=
  IsOpenImmersion.of_flat_of_mono f

/-- **Va3 3.2.15, generic part, from 3.2.14 and input (F).** Under the inputs of
`remark3214_of_inputs`, with every `Sh_K(G₂,X₂)` below `K₀` locally of finite type over its base
and every comparison morphism below `K₀` flat (input (F)), some comparison morphism is both an open
and a closed immersion. -/
theorem remark3215_generic_of_inputs
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ} {X₁ X₂ : S.Datum}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂)
    (hφ : f.tripleMap.pairMap.hom.IsClosedImmersion) (hH₁ : H₁.IsCompactOpen)
    (K₀ : FiniteAdelicLevel G₂) (hK₀ : K₀.IsCompactOpen) (hK₀H₂ : K₀.subgroup ≤ H₂.subgroup)
    (hK₀m : H₁.MapsTo K₀ f.tripleMap.pairMap.hom)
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
    ∃ (K : FiniteAdelicLevel G₂) (hK : H₁.MapsTo K f.tripleMap.pairMap.hom),
      K.IsCompactOpen ∧ K.subgroup ≤ H₂.subgroup ∧
      IsClosedImmersion (remark3214Hom B.toModelGeometryBoundary f K hK) ∧
      IsOpenImmersion (remark3214Hom B.toModelGeometryBoundary f K hK) := by
  -- re-run 3.2.14 with `K₀` kept, to know the level found lies below `K₀`
  obtain ⟨ι, _, _, 𝒦, hmono, hdir, h𝒦, hinf, hco⟩ :=
    exists_levelFamily f.tripleMap.pairMap.hom hφ H₁ hH₁ K₀ hK₀ hK₀m
  haveI : ∀ i, IsFinite (remark3214Hom B.toModelGeometryBoundary f (𝒦 i) (h𝒦 i)) :=
    fun i => (hA _ _ (hco i).1 (hco i).2).1
  haveI : ∀ i, FormallyUnramified (remark3214Hom B.toModelGeometryBoundary f (𝒦 i) (h𝒦 i)) :=
    fun i => (hA _ _ (hco i).1 (hco i).2).2
  haveI : ∀ i, IsSeparated (B.genericShimuraVariety G₂ (𝒦 i) X₂ _ v₂).structureMorphism :=
    fun i => hC _ (hco i).1 (hco i).2
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨i, hi⟩ := exists_closedImmersion_remark3214Hom B f hφ 𝒦 hmono hdir h𝒦 hinf
    (fun {i j} hij => hB _ _ (h𝒦 i) (h𝒦 j) (hmono hij) (hco i).1 (hco j).1 (hco j).2)
    hψinj i₀ (fun x y g h => (hE x y g h).subset
      (adelicRelating_mono _ (hco i₀).2 x y g h))
  refine ⟨𝒦 i, h𝒦 i, (hco i).1, (hco i).2.trans hK₀H₂, hi, ?_⟩
  haveI := hF _ (h𝒦 i) (hco i).1 (hco i).2
  haveI := hC' _ (hco i).1 (hco i).2
  haveI : IsLocallyNoetherian (ICMGeometry.genericBase v₁.localRing) :=
    (inferInstance : IsLocallyNoetherian (Spec (CommRingCat.of (FractionRing v₁.localRing))))
  haveI : IsLocallyNoetherian (towerTarget B f (𝒦 i)) := inferInstance
  exact isOpenImmersion_of_isClosedImmersion_of_flat _

end VasiuICM.Va3
