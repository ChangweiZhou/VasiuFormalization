import RequestProject.Conditional.CorrectedPreabelianTransferBase
import RequestProject.Concrete.AffineGroupMorphismProperties

/-!
# Va3 Remark 3.2.14, stated for the model boundary (open item of roadmap step 5)

Source: Va3 (`Va2.tex` l. 2003–2010): "Let `f : Sh(G,X) ↪ Sh(G₁,X₁)` be an injective map … Then for
any compact open subgroup `H^p` of `G(𝔸_f^p)`, the natural morphism
`Sh_{H^p × H}(G,X) → Sh_{H^p × H₁}(G₁,X₁) ×_{E(G₁,X₁)} E(G,X)` is a closed embedding. The proof
… is entirely similar to the proof of [De1, 1.15] … In particular `Sh_H(G,X)` is a closed subscheme
of `Sh_{H₁}(G₁,X₁) ×_{E(G₁,X₁)} E(G,X)`."

As in [De1, 1.15], the level on the target is a compact open subgroup containing the image of the
source level and small enough; this is stated as an existence. The morphism is the base change map
that the boundary attaches to a finite map of quadruples (`finiteMapFunctoriality`).

`Remark3214Statement B` is a **proposition about the boundary**, not proved here. It does not
follow from the boundary's fields: `finiteMapFunctoriality` supplies an integral morphism and
nothing more. What is missing is Deligne's [De1, 1.15], whose proof uses the adelic double-coset
description of the complex points and the finiteness of the relevant arithmetic groups.
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory

universe v

variable {S : ShimuraDatumBoundary.{v}}

/-- Replace the target level of a finite map of quadruples by a smaller one that still contains
the image of the source level. -/
def FiniteShimuraQuadrupleMap.withTargetLevel {G₁ G₂ : AffineGroupHopf.{0, v} ℚ}
    {X₁ X₂ : S.Datum} {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂) (H₂' : FiniteAdelicLevel G₂)
    (h : H₁.MapsTo H₂' f.tripleMap.pairMap.hom) :
    FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂' v₁ v₂ where
  tripleMap :=
    { sourceIsShimuraPair := f.tripleMap.sourceIsShimuraPair
      targetIsShimuraPair := f.tripleMap.targetIsShimuraPair
      pairMap := f.tripleMap.pairMap
      sourceDerived := f.tripleMap.sourceDerived
      targetDerived := f.tripleMap.targetDerived
      derivedMap := f.tripleMap.derivedMap
      derivedMap_commutes := f.tripleMap.derivedMap_commutes
      derivedMap_isCentralIsogeny := f.tripleMap.derivedMap_isCentralIsogeny
      levelCompatibility := h }
  targetReflexField_le_source := f.targetReflexField_le_source
  sourcePrime_liesOver_target := f.sourcePrime_liesOver_target

/-- **[Va3, Remark 3.2.14] / [De1, 1.15], for the boundary `B`.** For a finite map of quadruples
whose group map is a closed immersion (an injective map of Shimura pairs) and a compact open
source level, the target level can be shrunk, still containing the image of the source level, so
that the boundary's morphism `Sh_{H}(G,X) → Sh_{H₁}(G₁,X₁) ×_{E₁} E` is a closed immersion. -/
def Remark3214Statement (B : ModelGeometryBoundary S) : Prop :=
  ∀ {G₁ G₂ : AffineGroupHopf.{0, v} ℚ} {X₁ X₂ : S.Datum}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂),
    f.tripleMap.pairMap.hom.IsClosedImmersion → H₁.IsCompactOpen → H₂.IsCompactOpen →
    ∃ (H₂' : FiniteAdelicLevel G₂) (hH₂' : H₁.MapsTo H₂' f.tripleMap.pairMap.hom),
      H₂'.IsCompactOpen ∧ H₂'.subgroup ≤ H₂.subgroup ∧
      IsClosedImmersion (B.finiteMapFunctoriality (FiniteShimuraQuadrupleMap.withTargetLevel f H₂' hH₂')).hom

end VasiuICM.Va3
