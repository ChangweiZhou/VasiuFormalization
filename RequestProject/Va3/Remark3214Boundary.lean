import RequestProject.Va3.Remark3214Tower
import RequestProject.Va3.Remark3214Levels

/-!
# Va3 Remark 3.2.14 for the Shimura tower boundary, in the paper's form

Given a finite map `f` of quadruples whose group map is a closed immersion, compact open levels
`H₁`, `H₂`, and a compact open `K₀ ⊆ H₂` containing the image of `H₁` below which the inputs
(A)–(C) hold and at which (E) holds, there is a compact open `K ⊆ K₀` containing the image of `H₁`
for which `Sh_{H₁}(G₁,X₁) → Sh_K(G₂,X₂) ×_{E₂} E₁` is a closed immersion.

The inputs, each a hypothesis (see `Remark3214Tower.lean`):
(A) [Va3 §2.4] finite and unramified comparison morphisms below `K₀`;
(B) [De2 5.4] compatibility of the comparison morphisms with level changes below `K₀`;
(C) `Sh_{H₁}(G₁,X₁)` of finite type, each `Sh_K(G₂,X₂)` separated;
(D) `X₁ → X₂` injective;
(E) proper discontinuity at `K₀` (centre-free form);
and the fields of `ShimuraTowerBoundary` ([De2 2.1–2.5, 5.4]).
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {S : ShimuraDatumBoundary.{0}} (B : ShimuraTowerBoundary S)

/-- **Va3 Remark 3.2.14 ([De1, 1.15]) for the tower boundary, from inputs (A)–(E).** -/
theorem remark3214_of_inputs
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ} {X₁ X₂ : S.Datum}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂)
    (hφ : f.tripleMap.pairMap.hom.IsClosedImmersion) (hH₁ : H₁.IsCompactOpen)
    (K₀ : FiniteAdelicLevel G₂) (hK₀ : K₀.IsCompactOpen) (hK₀H₂ : K₀.subgroup ≤ H₂.subgroup)
    (hK₀m : H₁.MapsTo K₀ f.tripleMap.pairMap.hom)
    -- (A)
    (hA : ∀ (K : FiniteAdelicLevel G₂) (hK : H₁.MapsTo K f.tripleMap.pairMap.hom),
      K.IsCompactOpen → K.subgroup ≤ K₀.subgroup →
        IsFinite (remark3214Hom B.toModelGeometryBoundary f K hK) ∧
        FormallyUnramified (remark3214Hom B.toModelGeometryBoundary f K hK))
    -- (B)
    (hB : ∀ (K K' : FiniteAdelicLevel G₂) (hK : H₁.MapsTo K f.tripleMap.pairMap.hom)
      (hK' : H₁.MapsTo K' f.tripleMap.pairMap.hom) (hle : K.subgroup ≤ K'.subgroup),
      K.IsCompactOpen → K'.IsCompactOpen → K'.subgroup ≤ K₀.subgroup →
      remark3214Hom B.toModelGeometryBoundary f K hK ≫ pullback.fst _ _ ≫
          B.levelChange G₂ X₂ v₂ hle =
        remark3214Hom B.toModelGeometryBoundary f K' hK' ≫ pullback.fst _ _)
    -- (C)
    [LocallyOfFiniteType (B.genericShimuraVariety G₁ H₁ X₁ _ v₁).structureMorphism]
    [QuasiCompact (B.genericShimuraVariety G₁ H₁ X₁ _ v₁).structureMorphism]
    (hC : ∀ K : FiniteAdelicLevel G₂, K.IsCompactOpen → K.subgroup ≤ K₀.subgroup →
      IsSeparated (B.genericShimuraVariety G₂ K X₂ _ v₂).structureMorphism)
    -- (D)
    (hψinj : Function.Injective (B.hodgeDomainMap f.tripleMap.pairMap))
    -- (E)
    (hE : ∀ (x y : (B.hodgeDomain G₂ X₂).carrier) (g h : G₂.Points RationalFiniteAdeleRing),
      (adelicRelating (B.hodgeDomain G₂ X₂) K₀ x y g h).Finite) :
    ∃ (K : FiniteAdelicLevel G₂) (hK : H₁.MapsTo K f.tripleMap.pairMap.hom),
      K.IsCompactOpen ∧ K.subgroup ≤ H₂.subgroup ∧
      IsClosedImmersion (remark3214Hom B.toModelGeometryBoundary f K hK) := by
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
  exact ⟨𝒦 i, h𝒦 i, (hco i).1, (hco i).2.trans hK₀H₂, hi⟩

end VasiuICM.Va3
