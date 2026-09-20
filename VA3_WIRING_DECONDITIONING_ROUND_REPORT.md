# Round report: deconditioning the caller scaffolding of the honest M1 witness

Scope of this round: only the caller scaffolding around the honest M1 witness.
The seventeen fields of Va3 Lemma 6.2.3, the corrected `H₀⁺`, the deck
quotient, the deck torsor, the corrected transfer nontriviality and
`honestM1WitnessCorrectedFinal/Core` were not reopened.

## 1. Closed this round

### Local compactness (Part A and Part B)

* `VasiuICM.compactSpace_adicCompletionIntegers_rat`,
  `VasiuICM.locallyCompactSpace_adicCompletion_rat`,
  `VasiuICM.locallyCompactSpace_finiteAdeleRing_rat`
  (`RequestProject/Foundations/FiniteAdeleLocallyCompact.lean`).  The finite
  adele ring of `ℚ` *is* the restricted product of the adic completions with
  respect to their rings of integers; each ring of integers is compact, by
  Mathlib's continuous `ℤ`-algebra isomorphism
  `Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv` with `ℤ_[p]`,
  and open, so Mathlib's restricted-product criterion
  `RestrictedProduct.locallyCompactSpace_of_addGroup` applies.  This is the
  smallest dependency closure of the authorized FLT donor instance
  `NumberField.AdelicHaar.locallyCompactSpace_finiteAdeleRing`
  (`Definitions/Def_NumberField_AdelicHaar.lean`, commit
  `aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`), specialized to `R = ℤ`,
  `K = ℚ`; no Haar-measure material was ported.  Recorded in
  `FLT_REUSE_LEDGER.md`.  The claim in the previous `CURRENT_FRONTIER.md` that
  finite-adelic local compactness was unavailable is therefore withdrawn.

* `StandardModularAdelicTopologicalGroup.rationalFiniteAdeleRing_locallyCompact`,
  `...toricIdeleGroup_locallyCompact`, `...fullAmbientGroup_locallyCompact`
  (`RequestProject/Vasiu/StandardModularAdelicLocalCompactness.lean`).

  The two point groups were *not* attacked through a homeomorphism between the
  coordinate-evaluation topology and the topology of units: that comparison is
  unnecessary here, because this repository already proves that each of the two
  ambient groups has an actual **compact open subgroup** for the
  coordinate-evaluation topology, namely its integral level
  (`multiplicativeFiniteAdeleIntegralSubgroup_isCompact` / `_isOpen`,
  `toricTargetFiniteAdeleIntegralSubgroup_isCompact`,
  `toricTargetFiniteAdelicLevel_isOpen`), and that each is a topological group
  for that topology.  A topological group with a compact open subgroup is
  locally compact (`locallyCompactSpace_of_isCompact_isOpen_nhds_one`).  This is
  strictly easier than the general finite-type affine statement and uses the
  explicit represented groups, as required.

  Consequently **every clause of [Va3, §2.1] is now a theorem** at the modular
  production index, for both ambient groups.

### `hsurj` (Part C)

`ActualModularProductionInput.va3WiringInputs_hsurj` — no argument beyond `M`:

```
(actualModularBoundary (exactModularGenericPackage p hp five_le_p)).icm_surjective
  M.normalizationModel_isICM
```

The carrier's `coverModel` *is* the constructed relative normalization, and
`normalizationModel_isICM` is the statement that it is an integral canonical
model; surjectivity is part of that property.  No `simpa` was needed.

### Wiring signatures (Part E)

`Va3WiringInputs` lost the fields `htop`, `hlc`, `htd`, `hft`, `hsurj`.  They
are now the theorems `va3WiringInputs_htop`, `va3WiringInputs_hlc`,
`va3WiringInputs_htd`, `descendedComponent_locallyOfFiniteType`,
`va3WiringInputs_hsurj`, all proved in
`RequestProject/Vasiu/StandardModularActualProductionIndex.lean` and consumed
directly by the fields `H`, `R`, `P`, `SFF` at that index.  The fields `va3H`
and `va3SFF`, which no longer depend on the caller bundle, moved from the
`Va3WiringInputs` namespace to the `ActualModularProductionInput` namespace, so
they are now written `M.va3H`, `M.va3SFF`.

`Va3CorrectedHeckeCore` lost the field `hlcFull`; it is the theorem
`hlcFullDerived`, next to the already internal `htopFullDerived` and
`htdFullDerived`.

No replacement wrapper and no replacement assumption were introduced.  The
module `StandardModularVa3RedundantWiringClauses` now only records the
soundness checks of the five deconditioned clauses.

New signature of the honest witness:

```
VasiuICM.StandardModularActualProduction.ActualModularProductionInput.Va3CorrectedHeckeCore.honestM1WitnessCorrectedCore :
  {p : ℕ} → {hp : Nat.Prime p} → [inst : Fact (Nat.Prime p)] → {five_le_p : 5 ≤ p} →
  {M : ActualModularProductionInput p hp five_le_p} →
  (W : M.Va3WiringInputs) → Va3CorrectedHeckeCore W →
  M.transferData.baseTower.IsNonconstant →
  VasiuICM.HonestM1Witness p hp (ActualShimuraDatum.ofCorrected M.transferData.hodgeCover)
    StandardModularGoodEmbedding.rankTwoBoundary
    (actualModularBoundary (exactModularGenericPackage p hp five_le_p))
```

with

```
structure Va3WiringInputs where
  hproj : ...                -- the M-coordinate naturality equation of the field K
  hqc : QuasiCompact ...     -- quasi-compactness of the descended component
  baseAction : FiniteLevel.HeckeAction ...   -- [Va3, §3.2.3(1)]

structure Va3CorrectedHeckeCore where
  hbaseLevel : ...           -- [Va3, §3.2.3(1)] finite-level condition
  hequiv : ...               -- [Va3, §2.4] equivariance
```

So the residual caller data is exactly `hproj`, `hqc`, `baseAction`,
`hbaseLevel`, `hequiv`, `tower_nonconstant` and the production input itself.

## 2. Not closed, with the precise obstruction

### `hproj` (Part D): blocked by an unpinned existential, not by the old comment

The re-audit was carried out with the newer theorems
(`sourceComponent_inclusion_eq_id`, `isIso_toCoverModelOverTargetPrime`,
`descendedToAmbient_eq`, `descendedComponentIsoCoverModel(_toBase)`,
`transferData_coverNormalization`, `CoverModelPresentation.factorization`,
`Va3CompactLevelGenericIsomorphism.targetGenericToBaseChange_hom_eq`).  They do
identify the *objects* in `hproj`, but they cannot identify the *isomorphism*
that `hproj` constrains.  The obstruction is exact and is not the one recorded
in the old comment in `StandardModularVa3BaseChangeCompatibility.lean`:

* the right-hand side of `hproj` begins with
  `M.va3SourceIntegralComponentI.genericIso.hom`.  By
  `StandardModularVa3GenericBoundaryComponent.sourceIntegralComponent`, that
  isomorphism is
  `genericFibreMapIso (Iso.refl _) ≫ ambientGenericIso ≫ (coverComponent inclusion)⁻¹`,
  and `ambientGenericIso` is built from
  `sourceAmbientIso`, hence from
  `coverGenericIso D = Classical.choose D.coverModel_isICM`;
* `IsIntegralCanonicalModel` is the *existential* `∃ e, ...`, and the predicate
  it carries constrains `e` only by `genericIso_over` (`e.hom ≫ xK` is the
  generic structure morphism) together with properties of the model itself
  (smooth, surjective, extension property).  Composing a witness `e` with any
  automorphism of the generic Shimura variety over `K` produces another
  witness;
* the left-hand side of `hproj` — the generic-fibre projection of the selected
  component followed by `sourceProjection` and the carrier's
  `coverNormalization` — does not mention that witness at all.

Hence `hproj` is precisely the statement that the *chosen* generic-fibre
identification of the Hodge-cover integral canonical model is the one induced
by Deligne functoriality, and it is not a consequence of the ICM property as
that property is currently formalized: it would have to hold for every witness
of the existential, which it does not.

The smallest mismatching composite is

```
(coverGenericIso D).inv ≫
    ICMGeometry.genericFibreProj D.coverModel.structureMorphism ≫
  D.coverNormalization
  = coverToBaseModelHom B five_le_p M.baseModel M.baseModel_isICM
```

— literally `CoverModelPresentation.factorization` for the carrier's cover
model, *with the chosen witness in place of the presentation's `genericIso`*.
For the presented model `𝓜₁` this equation is a field of the production input
(`coverPresentation.factorization`), and the witness constructed in
`CoverModelPresentation.coverNormalizationModel_isICM` does satisfy it; what is
lost is only the identification of `Classical.choose` with that constructed
witness.

**Next architectural bridge for `hproj`:** carry the generic-fibre
identification of the cover integral canonical model as *data* on
`CorrectedPreabelianTransferData` (a `coverGenericIso` field together with the
factorization equation), instead of recovering it by `Classical.choose` from the
existential `coverModel_isICM`.  With the identification available as data,
`transferData_coverNormalization` + `CoverModelPresentation.factorization` +
composition of `B.finiteMapFunctoriality` along
`targetToCoverFiniteMap`/`coverToAdjointFiniteMap` + `descendedToAmbient_eq`
close `hproj`.  This touches the completed transfer carrier, so it was not
started in this round.

### `hqc` (Part F): stopped, as instructed

Tracing the actual object: over the trivial reflex-generated Galois base the
descended component is the selected source component
(`sourceComponent_inclusion_eq_id`), which is the whole auxiliary source model,
which is the base change of the carrier's `coverModel` along the invertible
arithmetic base map; by `descendedComponentIsoCoverModel` it is the actual
Hodge-cover model `𝓜₁`.  So `hqc` is quasi-compactness of `𝓜₁ ⟶ Spec O_(v₂)`,
i.e. of the **prime-to-`p` (infinite-level) Hodge-cover model**, not of a finite
level.

What the repository supplies is quasi-compactness of the **finite-level
quotients** of the full prime-to-`p` carrier:
`HeckeICM.EquivariantIntegralCanonicalModelData.quotient_finiteType` and
`FullPrimeToPHeckeICM.quotient_finiteType`, available for
`StandardModularHeckePrimeToPModel.ModularPrimeToPICM` (whose second tower stage
is the corrected level, see `StandardModularVa3CorrectedFullCarrierBridge`).
`ActualModularProductionInput` does not carry any link between its
`coverPresentation.model` and that strong prime-to-`p` carrier, and no finite
level of the production input is involved in `hqc`'s object.

Therefore, as instructed, Part F stops here and reports the next architectural
bridge: **connect `ActualModularProductionInput` to the strong prime-to-`p`
carrier `ModularPrimeToPICM`** (either by making the production input carry a
`ModularPrimeToPICM` whose model is `coverPresentation.model`, or by producing
the production input from that carrier), after which `hqc` can be read off the
tower rather than assumed.  No separate general quasi-compactness theory was
started.

## 3. Build

`lake build` completes with no `sorry` and no errors; the new and edited
modules are

* `RequestProject/Foundations/FiniteAdeleLocallyCompact.lean` (new),
* `RequestProject/Vasiu/StandardModularAdelicLocalCompactness.lean` (new),
* `RequestProject/Vasiu/StandardModularActualProductionIndex.lean`,
* `RequestProject/Vasiu/StandardModularVa3DeckQuotientDerived.lean`,
* `RequestProject/Vasiu/StandardModularVa3RedundantWiringClauses.lean`,
* `RequestProject/Vasiu/StandardModularVa3FullProducer.lean`,
* `RequestProject/Vasiu/StandardModularVa3FullGenericEmbeddingObstruction.lean`,
* `RequestProject/Vasiu/StandardModularVa3CorrectedProducer.lean`.
