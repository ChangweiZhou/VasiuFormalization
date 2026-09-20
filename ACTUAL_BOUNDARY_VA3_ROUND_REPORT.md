# Va3 6.1.2 and 6.2.3 at the boundary carrying the actual generic objects

Round date: 2026-09-13 (after the generic-reconstruction round).

## The item this round addresses

`CURRENT_FRONTIER.md` recorded, as the next item after the reconstruction of
the actual generic Shimura schemes:

> The transfer carrier `heckeModularTransferData` still uses the index-blind
> boundary, because Va3 6.1.2's two cover clauses were proved there from
> invertibility of the cover-to-adjoint comparison, which is now refuted at the
> actual objects.  Proving Va3 6.1.2 for the actual pro-étale normalization, and
> revalidating `C` and `I` over `actualModularBoundary`, is the next step.

Both halves are addressed below.  Nothing that was previously proved was
weakened; the index-blind route remains available and is recovered as the
special case `ν₁ = 𝟙`.

## 1. Va3 6.1.2 without invertibility of the adjoint comparison

New module `RequestProject/Vasiu/StandardModularActualCoverNormalization.lean`.

The previous proof of Va3 6.1.2's two cover clauses
(`StandardModularGenericBoundary.isIso_coverNormalizationMorphism`,
`coverNormalizationMorphism_isVasiuProEtaleCover`, `coverNormalizationModel_isICM`)
ran through `coverGenericComparison_isIso`, i.e. through invertibility of Deligne
functoriality from the Hodge-cover index to the adjoint index.  At the actual
objects this is **false**
(`StandardModularActualGenericBoundary.actualModularBoundary_coverToAdjoint_not_isIso`).

The module replaces that input by the source's own data:

* `CoverModelPresentation` — an actual cover model `𝓜₁`, smooth over
  `Spec O_(v)` ([Va3, 3.2.3 2)]), with an actual **integral** morphism
  `ν₁ : 𝓜₁ ⟶ 𝓜` over `Spec O_(v)` (Va3 §2.4 pro-finiteness, *not* an
  isomorphism) and an identification of its generic fibre with the Hodge-cover
  generic object through which Va3's generic-to-model morphism factors.
* `CoverModelPresentation.toBase_isNormalization` — **`ν₁` is the relative
  normalization of `𝓜` in `Sh_{H₁}(G₁,X₁)`**.  Proof: a smooth model over the
  integrally closed base is its own relative normalization in its generic fibre
  (`smooth_genericFibreProj_isNormalization_id`), and relative normalization is
  transitive across the integral `ν₁`
  (`SchemeNormalization.IsNormalizationOfIn.comp_integral_id`).
* `exists_iso_coverNormalizationModel` — hence the normalization produced by
  `StandardModularCoverNormalization` is canonically isomorphic over `𝓜` to the
  presented cover model.
* `coverNormalizationMorphism_isVasiuProEtaleCover` — **[Va3, 6.1.2] clause (i)**
  from pro-étaleness of `ν₁`.
* `coverNormalizationModel_isICM` — **[Va3, 6.1.2] clause (ii)** from the
  integral-canonical-model property of `𝓜₁`.
* `actual_coverNormalizationMorphism_isVasiuProEtaleCover`,
  `actual_coverNormalizationModel_isICM` — the same two clauses stated at
  `actualModularBoundary`, where the earlier argument is unavailable.
* `identityPresentation` — anti-vacuity and strict generalization: at a boundary
  of the shape `boundaryOfGeneric` the base model itself with `ν₁ = 𝟙` is a
  presentation, so the earlier situation is the special case in which the
  normalization morphism is invertible.

## 2. The Va3 6.2.3 component presentation is now index-aware

`RequestProject/Vasiu/StandardModularVa3GenericBoundaryComponent.lean` was
refactored, not duplicated:

* `ModularGenericPresentation.W`, `wq`, `connectedW`, `k0` are now indexed by
  `boundary.Datum`.  A boundary may therefore attach genuinely different generic
  objects to the Hodge-cover, adjoint and toric-target data — which the actual
  objects do.  The existing proofs used the object only at the index they concern
  (`exists_iso_target` at the target datum, `exists_iso_cover` and
  `exists_iso_coverAtCoverPrime` at the cover datum), so the development goes
  through unchanged with index-aware data.
* The field `functoriality_isIso` (Deligne functoriality is invertible at *every*
  index) was **removed**: it is refuted at the actual boundary in the
  cover-to-adjoint direction.  It was used exactly once, and is now an explicit
  hypothesis `hfunct : IsIso D.targetToCoverGenericFunctoriality.hom` of
  `genericComparisonOverExtension_isIso`, `exactCoverComponent`,
  `exactComparison` and `va3ComponentComparison`.
* `StandardModularHeckeVa3Component` was updated accordingly: the fixed-boundary
  and `boundaryOfGeneric` presentations are the constant families, and the
  production endpoint supplies the functoriality isomorphism from
  `boundaryOfGeneric_functoriality_hom_isIso`.  All previously proved endpoints
  (`heckeVa3ComponentComparison`, `heckeVa3SourceIntegralComponent`,
  `heckeVa3SourceFaithfulFlatness`, `heckeVa3SourceDataProducerExactCI`) are
  unchanged in statement.

## 3. `C`, `I` and `SFF` over the actual boundary

New module `RequestProject/Vasiu/StandardModularActualVa3Component.lean`.

* `actualBoundaryPresentation` — **the boundary carrying the three actual generic
  objects carries a Va3 6.2.3 component presentation**, given only that each of
  the three actual objects is connected and satisfies Va3's `K₀` clause (three
  `GenericObjectPresentation`s).  This is the replacement of the index-blind
  presentation that the actual objects refute.
* `actualModularBoundary_functoriality_hom_isIso` — Deligne functoriality at the
  actual boundary is invertible exactly when the package's own comparison
  morphism in that direction is.
* `toricToCover_functoriality_hom_isIso` — at the toric-target-to-Hodge-cover
  index that invertibility is a **theorem**, by the class-set computation
  `ℚ^× \ 𝔸_f^× / H^{tor} = {1}` carried by the package.  So a transfer datum
  sitting at those two indices needs no extra hypothesis.
* `actual_va3ComponentComparison` (**field `C`**),
  `actual_sourceIntegralComponent` (**field `I`**),
  `actual_sourceIntegralComponent_faithfullyFlat` (**field `SFF`**) — Va3 6.2.3's
  three fields for a modular transfer datum over `actualModularBoundary`.

## Honest scope

* The cover clauses of §1 are proved *for a presented cover model*: the existence
  of an actual smooth `𝓜₁` finite over `𝓜` with the right generic fibre, and its
  pro-étaleness, remain inputs.  What is now proved, and was previously obtained
  from an artefact of index-blindness, is that Va3's relative normalization *is*
  that model, so the two clauses follow from properties of `𝓜₁` alone.
* The results of §3 are stated for a `CorrectedPreabelianTransferData` over
  `actualModularBoundary`; constructing such a carrier (i.e. moving the modular
  production off the index-blind boundary) is not done here and remains the next
  item, together with the remaining ten fields of `Va3Lemma623SourceData` and the
  construction of an actual `ModularPrimeToPICM`.
* Whole-project `lake build` succeeds; there is no `sorry`, and the new endpoints
  depend only on `propext`, `Classical.choice`, `Quot.sound`.
