# Reindexing Va3 6.2.3's fields `C` and `I` to the prime-to-`p` boundary

Round objective: item (i) of the frozen order recorded in `CURRENT_FRONTIER.md`
— move Va3 Lemma 6.2.3's component fields `C` (generic component comparison)
and `I` (integral component `C''_p`) from the **fixed** level-three boundary to
`StandardModularGenericBoundary.boundaryOfGeneric`, i.e. to the boundary of the
**full prime-to-`p` Hecke-equivariant integral canonical model**, *reindexing*
the existing mathematics rather than reproving it.

Everything called *proved* below is a `sorry`-free Lean declaration whose axioms
are exactly `propext`, `Classical.choice`, `Quot.sound`.  The whole project
builds (8909 jobs).

---

## 1. What the old proofs actually used

`StandardModularVa3K0ClauseAtFixedBoundary` and
`StandardModularVa3SourceIntegralComponent` construct `C` and `I` for transfer
data over `StandardModularFixedModelBoundary.modularModelGeometryBoundary`.
Their proofs use the fixed boundary only through three facts:

1. at the modular reflex prime the boundary's generic Shimura variety is one and
   the same scheme `W` over `Spec ℚ`, at every group, level and datum index
   (level-blindness);
2. `W` is connected and satisfies the source's `K₀`-level clause
   (`Va3_src/Va3_2003.tex`, line 4712, with `K₀ = W(𝔽)[1/p]` from line 664);
3. Deligne functoriality at the boundary is an isomorphism.

## 2. The new abstraction

`RequestProject/Vasiu/StandardModularVa3GenericBoundaryComponent.lean` isolates
exactly those three facts in

* `ModularGenericPresentation p hp B` — fields `W`, `wq`, `connectedW`, `k0`,
  `exists_iso`, `functoriality_isIso`,

and re-derives, for **every** boundary `B` carrying one and **every** modular
transfer datum `D` over `B` at the modular reflex prime:

* `genericBaseMap_isIso`, `arithmeticBaseMap_genericMap_isIso`,
  `sourceBase_genericMap_isIso` — the three arithmetic generic base maps are
  isomorphisms;
* `connectedSpace_coverGenericOverExtension` — the cover-side generic object
  over Va3's (trivial) Galois base is connected;
* `hK0` — **Va3 6.2.3's `K₀` clause**, at the exact index at which
  `Va3GenericComponentComparison` consumes it;
* `connectedSpace_targetGeneric`, `targetCanonicalComponent`,
  `genericComparisonOverExtension_isIso`, `exactCoverComponent`,
  `exactComparison`, and hence **the field `C`**: `va3ComponentComparison`;
* `coverGenericIso`, `sourceAmbientIso`, `exists_coverGenericComparison`,
  `ambientGenericIso(_over)`, `connectedSpace_sourceModel`, and hence **the
  field `I`**: `sourceIntegralComponent` (for a datum whose Hodge-cover model is
  connected).

No component argument is reproved: the proofs are the fixed-boundary ones with
the level-three scheme replaced by the presentation's `W`, the level-three `K₀`
computation replaced by the presentation's `k0`, and the fixed functoriality
isomorphism replaced by the presentation's `functoriality_isIso`.

## 3. The two instances

`RequestProject/Vasiu/StandardModularHeckeVa3Component.lean`:

* `fixedBoundaryPresentation (hp3 : p ≠ 3)` — the fixed modular boundary carries
  a presentation (`W = Spec` of the level-three coordinate ring).  So the
  abstraction is **not vacuous** and the old fixed-boundary results are
  instances of the new ones.
* `GenericObjectPresentation p hp V` — the same data for a *generic object* `V`:
  an identification of `V` with a scheme `W` over `Spec ℚ`, connectedness of
  `W`, and Va3's `K₀` clause for `W`.  Inhabited:
  `levelThreeGenericObjectPresentation`.
* `boundaryPresentation` — a presented generic object presents the boundary
  `StandardModularGenericBoundary.boundaryOfGeneric` attached to it, using
  `boundaryOfGeneric_genericShimuraVariety_base` and
  `boundaryOfGeneric_functoriality_hom_isIso`.
* At the source-faithful production
  `StandardModularHeckeProduction.heckeModularTransferData X five_le_p`:
  * `heckeModularTransferData_basePrime` (definitional),
  * `connectedSpace_heckeCoverModel` — the Hodge-cover model is connected
    whenever `𝓜` is, because Va3 6.1.2's normalization morphism is an
    isomorphism at this boundary (`isIso_coverNormalizationMorphism`, which
    needs only smoothness),
  * `heckeVa3ComponentComparison` — **the field `C`**,
  * `heckeVa3SourceIntegralComponent` — **the field `I`**,
  * `heckeVa3SourceExtensionData` — **the field `A`** (the healthy-base-change
    package, from `trivialGaloisBase_sourceExtensionData`; the boundary
    interprets healthy regularity by the smooth test class and the modular
    arithmetic base map is an isomorphism),
  * `surjective_heckeCoverModel`, `heckeVa3SourceFaithfulFlatness` — **the
    field `SFF`** (faithful flatness of the selected integral component), from
    [Va3, 3.2.3 1)] surjectivity of `𝓜 → Spec O_(v)`; generally
    `sourceIntegralComponent_faithfullyFlat` at any presented boundary,
  * `heckeVa3SourceDataProducerExactCI` — the Va3 6.2.3 source-data producer
    with `E`, `A`, `C`, `I`, `hrestrict`, `hp2` supplied internally (`SFF` is
    the theorem above, passed in its argument slot).

## 4. Remaining caller assumptions at the new index

Beyond `X : ModularSmoothPrimeToPICM p hp` and `5 ≤ p`, which the production
already required, the fields `C` and `I` need exactly:

* `Q : GenericObjectPresentation p hp X.genericObject` — the generic fibre of
  `𝓜` is a connected `ℚ`-scheme whose components stay geometrically connected
  over `K₀`.  These are Va3's own two properties of `Sh_H(G,X)`; no finite-level
  computation can supply them for the full object, and they are not derivable
  from the other clauses of `ModularPrimeToPICM`.
* `[ConnectedSpace X.model.carrier]` — connectedness of `𝓜` itself, used only
  for the integral component `I`.

## 5. Accounting

Va3 6.2.3 fields proved at the **prime-to-`p`** production index:
`E`, `A`, `C`, `I`, `SFF`, `hrestrict`, `hp2` — 7 / 17.  Six of them were
available at the superseded fixed index; `SFF` is new.  The ten remaining
fields (`K`, `Q`, `H`, `R`, `P`, `N`, `T`, `G`, `V`, `F`) are unchanged.

`ModularPrimeToPICM p hp` is still not inhabited; nothing in this round claims
it is.
