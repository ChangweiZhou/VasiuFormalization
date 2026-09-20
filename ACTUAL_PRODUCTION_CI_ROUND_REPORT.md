# The corrected production at the actual generic objects: Va3 6.1.2, and the
# source fields `C` and `I`

Round date: 2026-09-13 (after the actual-boundary Va3 6.1.2 / 6.2.3 round).

Everything below compiles; the whole project builds with no `sorry`, and the new
endpoints depend only on `propext`, `Classical.choice`, `Quot.sound`.

## New modules

* `RequestProject/Vasiu/StandardModularActualExactPresentation.lean`
* `RequestProject/Vasiu/StandardModularActualProduction.lean`

## Changed modules

* `RequestProject/Vasiu/StandardModularVa3GenericBoundaryComponent.lean` —
  `ModularGenericPresentation.k0` (Va3's `K₀` clause) is now required **only at
  the datum indices whose generic object the component step inspects**, i.e. at
  the Hodge-cover and toric-target indices; the adjoint index carries the base
  object of the transfer, whose components the step never looks at.  `hK0` and
  `va3ComponentComparison` carry the corresponding index hypothesis
  `D.hodgeCover.coverDatum ≠ .adjoint`.  Nothing else changed: all general
  component lemmas are intact.
* `RequestProject/Vasiu/StandardModularActualVa3Component.lean` — adjusted to
  the new field shape; its general endpoints are unchanged.
* `RequestProject/Vasiu/StandardModularHeckeVa3Component.lean` — the
  *collapsed-boundary* specializations (`connectedSpace_heckeCoverModel`,
  `surjective_heckeCoverModel`, `heckeVa3ComponentComparison`,
  `heckeVa3SourceIntegralComponent`, `heckeVa3SourceFaithfulFlatness`,
  `heckeVa3SourceDataProducerExactCI`) are commented out with the reason; the
  general machinery (`GenericObjectPresentation`, `boundaryPresentation`,
  `fixedBoundaryPresentation`, `levelThreeGenericObjectPresentation`) and the
  field `A` at that index are retained.

## 1. Is the corrected normalization still an isomorphism?

**No — and it is not proved to be one.**  At the corrected production index the
normalization morphism `ν` is the relative normalization of the *adjoint* base
model `𝓜` in the *Hodge-cover* generic object; the two generic objects are the
genuinely different schemes `Spec R^σ` and `Spec R`.

* `ActualModularProductionInput.isIso_coverNormalizationMorphism_iff` — `ν` is
  invertible exactly when the source's finite cover morphism `ν₁ : 𝓜₁ ⟶ 𝓜` is.
* `ActualModularProductionInput.cover_iso_adjoint_of_isIso_coverNormalizationMorphism`
  — if `ν` were invertible, the actual Hodge-cover object and the actual adjoint
  object would be isomorphic schemes.  The only actual morphism between them
  that the source provides is the degree-two deck quotient, which is proved not
  to be an isomorphism (`coverToAdjointHom_not_isIso`).

So the collapsed-boundary conclusion `isIso_coverNormalizationMorphism` is *not*
recovered, and nothing downstream uses it any more.

## 2. Are cover pro-étaleness and cover ICM now honestly proved?

**Yes, at the corrected index, from the source's own model data.**

* `ActualModularProductionInput.normalization_isNormalization` — Va3 6.1.2's
  construction step: `ν₁` **is** the relative normalization (smooth model over
  the integrally closed base is its own normalization in its generic fibre;
  normalization is transitive across the integral `ν₁`).
* `ActualModularProductionInput.normalization_isVasiuProEtaleCover` — clause
  (i), from `ν₁` being an étale surjection (the pro-étale cover is the one-stage
  realization) and `ν ≅ ν₁` over `𝓜`.
* `ActualModularProductionInput.normalizationModel_isICM` — clause (ii), from
  the integral-canonical-model property of `𝓜₁`.

Honest scope: étaleness and surjectivity of `ν₁ : 𝓜₁ ⟶ 𝓜`, the smoothness of
`𝓜₁`, its integral-canonical-model property and the base model `𝓜` itself are
fields of `ActualModularProductionInput`, i.e. Va3's own [3.2.3] / [6.1.2]
inputs.  What is *proved*, and what was previously an artefact of index
blindness, is that Va3's relative normalization of `𝓜` in the Hodge-cover
generic object is that model, hence the two clauses hold for the constructed
normalization consumed by the transfer carrier.  No field of the input mentions
the normalization, its pro-étaleness or its ICM property.

## 3. Exact producer for `C`

`VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3ComponentComparisonC`

```
va3ComponentComparison
  (StandardModularActualExactPresentation.exactModularBoundaryPresentation five_le_p)
  M.transferData rfl (Datum.cover ≠ .adjoint)
  (StandardModularActualVa3Component.toricToCover_functoriality_hom_isIso …)
```

with no caller argument.  Its ingredients: the trivial reflex-generated Galois
base `E`; Va3's comparison base `K₀ = Frac(W(𝔽̄_p))`; the primitive cube root in
`K₀` and the cyclotomic splitting of the fine level-three base (the `K₀`
clause); the actual toric-target→cover scheme isomorphism of Round 2 (whence the
toric-target object is connected and its `K₀` clause holds); Deligne
functoriality at the toric-target-to-cover index, invertible there by the
class-set theorem `ℚ^× \ 𝔸_f^× / H^{tor} = {1}` — *not* by identifying indices.
Va3's component is the canonical one: the target generic object is connected, so
its only connected component is the whole scheme; no component is caller
supplied.

## 4. Exact producer for `I`

`VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3SourceIntegralComponentI`

```
sourceIntegralComponent
  (StandardModularActualExactPresentation.exactModularBoundaryPresentation five_le_p)
  M.transferData rfl M.va3ComponentComparisonC
```

again with no caller argument.  It is built inside the **actual normalized
Hodge-cover integral canonical model** of the corrected datum, not inside a
finite level: the connectedness it needs is that of the source's `𝓜₁`,
transported to the normalization by
`ActualModularProductionInput.connectedSpace_coverModel` (via the canonical
isomorphism of the normalization with `𝓜₁` over `𝓜`).  Its generic fibre is the
selected generic component of `C`, and both compatibility identifications
required by the `I` field type are constructed.  The faithful-flatness field
`SFF` is available for a surjective cover model
(`va3SourceIntegralComponent_faithfullyFlat`) but is left as a caller argument.

## 5. Final source count

**6 / 17** at the corrected production datum, in
`ActualModularProductionInput.va3SourceDataProducer`:

* internal: `E`, `A`, `C`, `I`, `hrestrict`, `hp2`;
* still caller supplied (eleven): `K`, `Q`, `H`, `R`, `P`, `N`, `SFF`, `T`,
  `G`, `V`, `F`.

The old 4/17 producer at the collapsed boundary is retired.

## 6. Next blocker for `K`

`K : I.BaseChangeCompatibility` — the compatibility of the selected integral
source component with base change along the reflex-generated Galois base.  At
the corrected index the blocker is that the component's model is now the
normalized cover `𝓜₁`, whose base change along the (iso) arithmetic base map has
to be identified with the component's own model, together with the generic-fibre
compatibility of that identification; the machinery available is
`normalization under base change`, the arithmetic base map being an isomorphism
at the modular indices (`StandardModularVa3Arithmetic.arithmeticBaseMap_isIso`).
Nothing about `K` is attempted in this round.

## 7. Live modular M1 caller signature

```
ActualModularProductionInput.honestM1Witness
  (M : ActualModularProductionInput p hp five_le_p)
  (sourceData : Va3Lemma623SourceData M.transferData)
  (tower_nonconstant : M.transferData.baseTower.IsNonconstant)
  (transfer_nontrivial : sourceData.HasNontrivialTransfer) :
  HonestM1Witness p hp (ActualShimuraDatum.ofCorrected M.transferData.hodgeCover)
    StandardModularGoodEmbedding.rankTwoBoundary
    (actualModularBoundary (exactModularGenericPackage p hp five_le_p))
```

where `sourceData` is produced by `va3SourceDataProducer` from the eleven
remaining Va3 6.2.3 fields.  The earlier endpoint
`StandardModularHeckeProduction.heckeModularHonestM1Witness` over the
index-blind boundary is unchanged and still live, so the Round-1 anti-vacuity
accounting (13 / 14, only `transfer_nontrivial` open) is untouched.
