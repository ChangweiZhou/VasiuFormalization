# Round report: the two remaining geometric inputs of Va3 6.2.3's field `N`

Checkpoint: 2026-09-14.  Previous frontier (revision 5.24) named, as the next
item, the two remaining hypotheses of
`VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass`:

1. "flat over a discrete valuation ring ⇒ dense generic fibre", whose affine core
   was proved (`RequestProject/Foundations/FlatGenericDensity.lean`) and whose
   globalisation was said to need "the affine-local transfer of the `Flat`
   morphism property";
2. "smooth over a discrete valuation ring ⇒ domain stalks", said to need regular
   local rings, "absent from pinned Mathlib".

Item 1 is now **closed**, and item 2 is reduced to exactly Va3's own regularity
hypothesis: the missing regular-local-ring theory has been built, and *regular
local ⇒ domain* is proved.

## New modules

### `RequestProject/Foundations/FlatGenericDensitySchemes.lean`

* `not_isNilpotent_map_of_flat` — a flat ring map sends a nonzerodivisor of the
  source to a non-nilpotent element of a nontrivial target.
* `dense_basicOpen_appTop_of_flat` — for a **flat morphism of schemes**
  `f : Y ⟶ Spec O` and a nonzerodivisor `ϖ` of `O`, the basic open of the
  pullback of `ϖ` is dense in `Y`.  The proof runs over the affine opens of `Y`,
  which form a basis; `AlgebraicGeometry.HasRingHomProperty.appLE` for the `Flat`
  morphism property transfers flatness to the corresponding ring maps.

### `RequestProject/Conditional/Va3FlatGenericFibreDensity.lean`

* `denseRange_genericFibreProj_of_flat` — **the generic fibre of a flat scheme
  over an arithmetic discrete valuation ring is dense** (Va3 3.2.1 2).  The
  range of `Y_K ⟶ Y` is the preimage of the open generic point `D(ϖ) ⊆ Spec O`
  (`IsOpenImmersion.range_pullbackFst` plus
  `PrimeSpectrum.localization_away_comap_range`), which is the basic open of the
  pullback of a uniformizer, and that is dense by the previous module.
* `normalFlatGenericClopenExtension_smoothTestClass_of_domainStalks` — field `N`
  for the smooth test class with the density input **discharged** (a smooth
  morphism is flat).
* `normalFlatGenericClopenExtension_smoothTestClass_of_regularStalks` — field `N`
  for the smooth test class assuming only that the local rings of a smooth test
  scheme are **regular**, i.e. Va3's own hypothesis.

### `RequestProject/Foundations/RegularLocalRing.lean`

The regular-local-ring theory pinned Mathlib lacks:

* `embDim` — the embedding dimension, `dim_k m/m²`, with the Nakayama dictionary
  (`embDim_le_card_of_span_eq_top`, `exists_span_eq_maximalIdeal`,
  `exists_span_insert_of_notMem_sq`: a generating set of `m` containing a
  prescribed element outside `m²`).
* `ringKrullDim_le_embDim` (Krull's height theorem) and
  `ringKrullDim_le_quotient_succ`.
* `IsRegularLocalRing` — noetherian local with `dim = embDim`, together with the
  non-vacuity instances: fields (dimension `0`) and discrete valuation rings
  (dimension `1`, the arithmetic bases of Va3 3.2.3).
* `IsRegularLocalRing.isDomain` — **a regular local ring is a domain**:
  prime avoidance (`Ideal.subset_union_prime`) gives `x ∈ m` outside `m²` and
  outside every minimal prime; `R/x` is regular of dimension one less
  (`embDim_quotient_succ_le` plus the two dimension bounds); by induction `(x)`
  is prime; a minimal prime inside `(x)` equals `x` times itself and dies by
  Nakayama, so `⊥` is prime.

All new declarations carry docstrings naming the informal source item, contain
no `sorry` or `admit`, and depend only on `propext`, `Classical.choice`,
`Quot.sound` (checked in-file with `#print axioms`).

## Accounting

Va3 6.2.3 fields at the corrected modular production index are unchanged in
number, but field `N` for the smooth test class now rests on a single
source-faithful hypothesis — regularity of the test schemes' local rings —
instead of two Mathlib-inaccessible geometric properties.

## Next item

"Smooth over a discrete valuation ring ⇒ **regular** local rings".  With
`IsRegularLocalRing` and `IsRegularLocalRing.isDomain` now available, this is the
only remaining step for an unconditional field `N` on the smooth test class.  It
needs the regularity of smooth algebras over a regular base (smooth fibres over a
field are regular, and regularity ascends along a flat local map with regular
fibres), neither of which pinned Mathlib provides.  The other open items
(`H` and the canonical Shimura Hecke action, the `𝓜`-coordinate equation in `K`,
an actual `ModularPrimeToPICM`, the adjoint integral canonical model) are
unchanged.
