# P2 status — relative groups and actual `PC` §4.3.10(b)

This file records the current P2 frontier.  It is the file referenced from
`docs/PROJECT_LAYOUT.md`; the two dated `docs/AE3_P2_*_PROGRESS_REPORT.md`
files remain as historical snapshots.

Everything asserted below is backed by Lean declarations that build without
`sorry`.

## What is now closed

### The quotient-indexed descended affine group

Module: `RequestProject/Conditional/AE3RepresentedQuotientAffineGroup.lean`.
Gate: `RequestProject/Audit/AE3QuotientAffineGroupGate.lean`.

For the actual two-chart quotient-indexed diagram

```
D : AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram …
```

— left group over `R / I_left`, right group over `R / I_right`, overlap group
over `R / (I_left + I_right)`, and `E := D.coordinateEqualizer` the constructed
coordinate equalizer — the following now exist as actual algebraic structures,
not as supplied data:

* `descendedBialgebra : Bialgebra R E`, assembled by `Bialgebra.ofAlgHom` from
  the descended comultiplication and counit.  Coassociativity is the proved
  `descendedComul_coassoc_of_coordinate_flat`; the two counit identities are
  proved here (`descendedComul_counit_left`, `descendedComul_counit_right`).
* `descendedHopfAlgebra : HopfAlgebra R E`, whose antipode is the
  coordinatewise native antipode and whose two antipode identities are the ones
  proved in `AE3QuotientHopfLaws`.
* `descendedAffineGroup : AffineGroupHopf R`, finite type by the proved
  `coordinateEqualizer_finiteType`.
* `descendedAffineGroupOfFlat : AffineGroupHopf R`, in which the counit and
  antipode overlap equations and tensor effectivity are **discharged by
  theorems**: `counitOverlapCompatibility_proved`,
  `antipodeOverlapCompatibility_proved` (from the constructed restriction maps)
  and `tensorEffectivity_of_flat` (represented Milnor patching).  Its only
  hypothesis is `[Module.Flat R E]`.

Geometric criteria for that single hypothesis are supplied in the same module:
`descendedAffineGroupOfProjective`, `descendedAffineGroupOfSmooth`, and
`descendedAffineGroupOfRootBigCellPrincipalCover` — the last one takes an
actual root/big-cell principal-open cover of `E` and no algebraic hypothesis at
all.

This closes item 2 ("construct the quotient-indexed global affine-group
effectivity theorem") of the remaining P2 gate listed in
`docs/AE3_P2_QUOTIENT_AMALGAM_DESCENT_PROGRESS_REPORT.md`, and it discharges
the "equalizer Hopf descent" boundary that
`docs/AE3_P2_ROOT_FLATNESS_EFFECTIVITY_PROGRESS_REPORT.md` names as the exact
standard descent input, for the quotient-indexed path.

### Chart restriction and chart base change

The descended group really restricts to the given component groups:

* `chartCoordinateBaseChangeEquiv` — the canonical comparison
  `(R/I_s) ⊗[R] E ≃ₐ[R/I_s] B_s` is an isomorphism of algebras over the chart
  base.  This is unconditional (represented Milnor patching).
* `nativeTensorComparison_lTensor_descendedComul` — the group law base-changes
  to the chart group law.
* `chartCounit_nativeCoordinateComparison` — the identity section base-changes
  to the chart identity section.
* `chartAntipode_nativeCoordinateComparison` — inversion base-changes to chart
  inversion.
* `tensorEvaluation_descendedAffineGroupOfFlat_comul`,
  `chartBaseMap_descendedAffineGroupOfFlat_counit`,
  `chartEvaluation_descendedAffineGroupOfFlat_antipode` — the same three
  compatibilities stated for the operations of the constructed affine group.

### Uniqueness of the descent

* `chartBaseMap_jointlyInjective` — the two chart quotients are jointly
  injective on `R` (the exhaustive intersection equation).
* `descendedCounit_unique`, `descendedAntipode_unique` — unconditional.
* `descendedComul_unique` — under `[Module.Flat R E]`.

So the Hopf structure descending the two charts is the only one.

### Flatness of the coordinate equalizer, away from the overlap

Modules: `RequestProject/Verified/TwoIdealFlatPatching.lean` (general
commutative algebra) and
`RequestProject/Conditional/AE3QuotientEqualizerFlatness.lean` (its use for the
quotient-indexed diagram).  Gate:
`RequestProject/Audit/AE3EqualizerFlatnessGate.lean`.

The two chart ideals of an exhaustive two-chart diagram satisfy
`I_left ⊓ I_right = ⊥`, i.e. `Spec R = V(I_left) ∪ V(I_right)` is a closed
cover, and `chartCoordinateBaseChangeEquiv` identifies `(R / I_s) ⊗[R] E` with
the chart coordinate algebra `B_s`.  On that basis the following are proved
without any geometric input:

* `Module.Flat.of_quotient_flat_localizedModule` and
  `Module.Flat.of_inf_eq_bot_localizedModule` — the localization half of
  Milnor patching for flat modules: a module whose `R / I`-base change is flat
  is flat at every prime missing the complementary ideal.
* `Module.Flat.of_inf_eq_bot_of_quotient_flat`,
  `Module.flat_iff_quotient_flat_and_overlap` — flatness over `R` is
  *equivalent* to flatness of the two chart base changes over their quotient
  bases together with local flatness at the maximal ideals containing
  `I_left + I_right`.
* `Module.Flat.of_iInf_eq_bot_of_quotient_flat` — the same reduction for an
  arbitrary family of ideals with `⨅ i, I i = ⊥`, i.e. the `n`-chart closed
  cover; specialised to a `ComponentIdealFamily` by
  `flat_of_component_flat_of_multiOverlapFlat`.
* `Module.Flat.ideal_rTensor_injective_of_quotient_flat` — the ideal-wise Tor
  obstruction vanishes automatically: `I ⊗[R] M → M` is injective as soon as
  the complementary chart base change is flat.
* For the diagram itself: `coordinateEqualizer_flat_iff`,
  `coordinateEqualizer_flat_of_chartFlat_of_overlapFlat`,
  `coordinateEqualizer_flat_of_chartFlat_of_sup_eq_top` (disjoint charts need
  no overlap input at all), and `descendedAffineGroupOfChartFlat`, the
  descended affine group built from purely algebraic flatness data.

Milnor patching for flat modules is now proved outright, so the overlap
condition disappears:

* `Module.Flat.rTensor_quotientIdeal_subtype_injective` — for an ideal `S` of
  a chart base `R / I` the map `S ⊗[R] M → (R / I) ⊗[R] M` is injective as
  soon as the chart base change of `M` is flat;
* `Module.Flat.rTensor_subtype_injective_of_inf_of_quotient_flat` — the chart
  descent step for the ideal criterion: testing flatness of `M` against an
  ideal `a` reduces to testing it against `a ⊓ I`;
* `Module.Flat.of_inf_eq_bot_of_chart_flat` and `Module.flat_iff_chart_flat` —
  **Milnor patching for flat modules**: for `I ⊓ J = ⊥`, `M` is flat over `R`
  *if and only if* both chart base changes are flat over their own quotient
  bases.  No overlap hypothesis whatsoever;
* `Module.Flat.of_finset_iInf_eq_bot_of_chart_flat` — the same for a finite
  family of ideals with `⨅ i ∈ s, I i = ⊥`, specialised to a finite
  `ComponentIdealFamily` by `flat_of_component_flat`;
* for the diagram itself, `coordinateEqualizer_flat_of_chartFlat`,
  `coordinateEqualizer_flat_iff_chartFlat` and
  `descendedAffineGroupOfChartFlatOnly`: flatness of the constructed
  coordinate equalizer over the global base is *equivalent* to flatness of the
  two chart coordinate algebras over their own quotient bases, and the
  descended affine group is built from that data alone.

So `[Module.Flat R E]` is no longer a geometric hypothesis at all: it is
exactly chart flatness, i.e. flatness of the two contracted chart coordinate
algebras over their own quotient bases.

### Milnor patching of modules

Module: `RequestProject/Verified/TwoIdealModulePatching.lean`.

Chart data for the cover `Spec R = V(I) ∪ V(J)` — a module `MA` over `R / I`,
a module `MB` over `R / J`, and their common overlap base change presented by
surjections `f : MA → MC`, `g : MB → MC` with `ker f = J·MA`, `ker g = I·MB` —
glues to the fibre product `glued f g = MA ×_{MC} MB`, and

* `projLeft_surjective`, `projRight_surjective`, `ker_projLeft`,
  `ker_projRight` — the two projections are surjective with kernels `I·glued`
  and `J·glued`;
* `leftBaseChangeEquiv`, `rightBaseChangeEquiv` —
  `(R / I) ⊗[R] glued ≃ MA` and `(R / J) ⊗[R] glued ≃ MB`, unconditionally;
* `flat_glued` — for `I ⊓ J = ⊥` the glued module is flat over `R` as soon as
  the two chart modules are flat over their chart bases;
* `flat_glued_base` — non-vacuity: the two chart quotients of `R` themselves
  are such chart data.

### `n`-chart Milnor patching for modules and flat algebras

Modules: `RequestProject/Verified/FlatSMulIntersection.lean` and
`RequestProject/Verified/FamilyModulePatching.lean`; consumers in
`RequestProject/Conditional/AE3QuotientEqualizerFlatness.lean`.

The missing commutative-algebra input for the `n`-chart module descent is that
a flat module turns intersections of ideals into intersections of chart
submodules.  That is now proved outright:

* `Module.Flat.inf_smul_top` — for flat `M`,
  `(I ⊓ J) • (⊤ : Submodule R M) = I • ⊤ ⊓ J • ⊤` (the inclusion `≤` holds for
  any module and is strict in general);
* `Module.Flat.finsetInf_smul_top`, `Module.Flat.biInf_smul_top`,
  `Module.Flat.iInf_smul_top` — the finite versions;
* `Module.Flat.iInf_smul_top_eq_bot` — an exhaustive closed cover of `Spec R`
  stays exhaustive on a flat module: `⨅ i, I i = ⊥` gives `⨅ i, I i • ⊤ = ⊥`;
* `Module.Flat.smul_top_distributive` — the distributivity law of `n`-fold
  patching transports from the ideals to the chart submodules `I i • ⊤`.

The flatness hypothesis is necessary:
`RequestProject/Concrete/FlatSMulIntersectionSharpness.lean` takes the same
square-zero extension `ℚ ⊕ ℚ²` and the module `R ⧸ (x + y)`, and proves
`smul_top_inf_ne_inf_smul_top` — the two lines `(x)` and `(y)` meet only in
zero but their chart submodules meet in the nonzero class of `x` — hence
`not_flat_quotient`.

On that basis `FamilyModulePatching` runs the module analogue of the base-ring
patching theorem, for an arbitrary family of chart submodules `N i ≤ M`:

* `Compatible N`, `fromBase N : M →ₗ Compatible N`, `ker_fromBase`,
  `fromBase_injective`;
* `exists_representative_of_compatible` — every family of chartwise classes
  agreeing on the pairwise overlaps is represented on every finite set of
  charts, under the distributivity law;
* `fromBase_surjective_of_distributive`, `baseEquivCompatible` — for a finite
  index type, `M` is the equalizer of the chart quotients;
* `flatBaseEquivCompatibleSMul` — the geometric form: over a finite exhaustive
  closed cover whose ideals satisfy the distributivity law, a **flat** module
  is the equalizer of its chart base changes
  `M ⧸ (I i • ⊤) ≃ (R / I i) ⊗[R] M`.  Both hypotheses are conditions on the
  base ring only;
* `flatBaseEquivCompatibleSMulOfTwoCharts` — for two charts the distributivity
  law is automatic, so this is unconditional.

The same transfer works one level up.  `Ideal.smul_top_eq_map` identifies the
extended ideal `I i · A` of an `R`-algebra `A` with the chart submodule
`I i • ⊤`, so for a **flat** algebra the two hypotheses again come for free
from the base ring (`RequestProject/Verified/FamilyAlgebraPatching.lean`):

* `chartIdeal`, `chartIdeal_restrictScalars`, `iInf_chartIdeal_eq_bot`,
  `chartIdeal_distributive`;
* `flatAlgebraEquivCompatible` — a flat `R`-algebra over a finite exhaustive
  closed cover satisfying the distributivity law is the equalizer of its chart
  algebras `A ⧸ I i · A`, as a ring;
* `flatAlgebraEquivCompatibleOfTwoCharts` — unconditional for two charts;
* `eq_of_forall_sub_mem_chartIdeal`.

For the diagram itself,
`QuotientBaseGeometry.ComponentIdealFamily.moduleEquivCompatibleFamily`,
`coordinateEqualizer_equivCompatibleCharts` and
`coordinateEqualizer_ringEquivCompatibleChartAlgebras` record that chart
flatness alone makes the constructed coordinate equalizer the equalizer of its
own chart base changes, as a module and as a ring.

### The distributivity hypothesis of `n`-fold patching is necessary

Module: `RequestProject/Concrete/FamilyPatchingObstruction.lean`.

`FamilyIdealQuotientEqualizer.exists_representative_of_compatible` patches
compatible chartwise classes over a finite family of ideals under the
distributivity law `(⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)`.  That
hypothesis cannot be dropped:
`FamilyIdealQuotientEqualizer.not_forall_fromBase_surjective_of_iInf_eq_bot`
exhibits three ideals of the square-zero extension `ℚ ⊕ ℚ²` with
`⨅ i, I i = ⊥` — an exhaustive closed cover — and a family of chartwise
classes agreeing on all pairwise overlaps that is represented by no element of
the base ring.  So, unlike the two-chart case, `n`-fold closed-cover patching
of the base ring is *false* without an extra hypothesis.

### …but it holds for pairwise disjoint charts

Modules: `RequestProject/Verified/FamilyIdealDistributivity.lean` and
`RequestProject/Concrete/DisjointChartPatching.lean`.

The first criterion for the distributivity law valid for arbitrarily many
charts:

* `FamilyIdealQuotientEqualizer.distributive_of_pairwise_isCoprime` — a family
  of pairwise **comaximal** ideals satisfies
  `(⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)`.  Geometrically the closed
  charts `V(I i)` are pairwise disjoint, so the cover is by clopen pieces;
* `FamilyIdealQuotientEqualizer.baseEquivCompatibleOfPairwiseCoprime`,
  `FamilyModulePatching.flatBaseEquivCompatibleSMulOfPairwiseCoprime` and
  `FamilyAlgebraPatching.flatAlgebraEquivCompatibleOfPairwiseCoprime` — over a
  finite exhaustive cover by pairwise comaximal ideals the base ring, a flat
  module and a flat algebra are each the equalizer of their chart pieces, with
  no distributivity hypothesis left;
* `AE3RepresentedComponentPiClosure.QuotientIndexedFamilyDiagram.familyDescendedAffineGroupOfAmbientComulOfComaximal`
  — the represented `n`-chart descended affine group over such a cover: beyond
  the ambient datum, only flatness of the chart coordinate algebras over their
  own quotient bases remains;
* `compatible_eq_top_of_pairwise_isCoprime`,
  `compatibleEquivPiOfPairwiseCoprime` and `baseEquivPiOfPairwiseCoprime` — for
  disjoint charts the pairwise overlap rings are zero, so the equalizer is the
  full product and the patching statement is the Chinese remainder
  decomposition `R ≃ ∏ i, R ⧸ I i`.

The criterion is not vacuous and genuinely covers cases the two-chart criterion
does not: `DisjointChartPatching` verifies it for the three ideals `(2)`, `(3)`,
`(5)` of `ZMod 30` (`chartIdeals_isCoprime`, `chartIdeals_iInf_eq_bot`,
`chartIdeals_distributive`, `fromBase_chartIdeals_bijective`,
`zmod30EquivCompatible`).

### …and for idempotent (clopen but overlapping) charts, and for chains

Modules: `RequestProject/Verified/FamilyIdealIdempotentDistributivity.lean` and
`RequestProject/Concrete/IdempotentChartPatching.lean`.

The distributivity law of `n`-fold patching now has a general engine and two
further criteria:

* `FamilyIdealQuotientEqualizer.distributive_of_binary` — the law follows from
  its *binary* form `(J ⊓ K) ⊔ I a = (J ⊔ I a) ⊓ (K ⊔ I a)` on any class of
  ideals that contains `⊤` and the chart ideals and is closed under
  intersection;
* `FamilyIdealQuotientEqualizer.distributive_of_sup_inf_le` — hence the law
  holds whenever the ideal lattice of `R` is distributive;
* `FamilyIdealQuotientEqualizer.distributive_of_isIdempotentElem` — **charts
  cut out by idempotents**.  Supporting ideal arithmetic:
  `Ideal.span_singleton_inf_of_isIdempotentElem` (`(e) ⊓ (f) = (e f)`),
  `Ideal.span_singleton_sup_of_isIdempotentElem` (`(e) ⊔ (f) = (e + f - e f)`)
  and `Ideal.span_singleton_sup_inf_of_isIdempotentElem`;
* `FamilyIdealQuotientEqualizer.distributive_of_chain` — a totally ordered
  family of chart ideals;
* the patching consequences `baseEquivCompatibleOfIdempotent`,
  `FamilyModulePatching.flatBaseEquivCompatibleSMulOfIdempotent` and
  `FamilyAlgebraPatching.flatAlgebraEquivCompatibleOfIdempotent`, and, on the
  represented side,
  `AE3RepresentedComponentPiClosure.QuotientIndexedFamilyDiagram.familyDescendedAffineGroupOfAmbientComulOfIdempotent`
  and `…OfAmbientComulOfChain` (pinned by the focused gate).

The idempotent criterion is strictly more general than the comaximal one:
`IdempotentChartPatching` takes the three coordinate idempotents of
`Fin 3 → ℚ`, proves the cover exhaustive (`chartIdeals_iInf_eq_bot`) and
**not** pairwise comaximal (`chartIdeals_not_isCoprime` — the closed charts
genuinely overlap), and still obtains patching
(`fromBase_chartIdeals_bijective`, `piRatEquivCompatible`).

Both three-chart covers also carry a fully concrete descended Hopf algebra of
the `n`-chart descent with no hypotheses left open —
`IdempotentChartPatching.piRatHopfAlgebra` (three overlapping charts) and
`DisjointChartPatching.zmod30HopfAlgebra` (three disjoint charts) — so the
non-vacuity witness for that descent is no longer only the one-chart instance
`intHopfAlgebra`.

### …and locally, and for products

Modules: `RequestProject/Verified/FamilyIdealLocalDistributivity.lean` and
`RequestProject/Concrete/ProductChartPatching.lean`.

The general engine `distributive_of_sup_inf_le` reduces the distributivity law
to distributivity of the ideal *lattice* of the base.  Two further criteria for
the base, of a different nature from the Dedekind one:

* `Ideal.sup_inf_le_of_localization_maximal` — **distributivity of the ideal
  lattice is a local property**: it may be checked on the localizations at the
  maximal ideals.  Both sides of the inequality localize correctly because
  localization commutes with finite intersections of ideals
  (`IsLocalization.map_inf`) as well as with joins;
* `Ideal.sup_inf_le_of_preValuationRing_localization` — hence an
  **arithmetical** base, one whose localization at every maximal ideal has
  totally ordered ideals (for a domain: a Prüfer domain, e.g. a non-Noetherian
  one that is not Dedekind), has a distributive ideal lattice.  The lattice
  input is `sup_inf_le_of_le_total`: comparability of the two outer elements
  already gives the distributivity inequality;
* `Ideal.sup_inf_le_prod` — the ideal lattice of a **product** of two rings
  with distributive ideal lattices is distributive, via the order isomorphism
  `Ideal.idealProdEquiv`; the supporting arithmetic `prod_inf_prod` and
  `prod_sup_prod` is proved alongside;
* the chart consequences
  `FamilyIdealQuotientEqualizer.distributive_of_localization_maximal`,
  `…distributive_of_preValuationRing_localization` and
  `…distributive_of_prod`;
* `FamilyIdealQuotientEqualizer.sup_inf_le_of_distributive_forall` and
  `…distributive_forall_iff_sup_inf_le` — **sharpness of the lattice route**:
  conversely, if every *three*-chart family over `R` satisfies the
  distributivity law then the ideal lattice of `R` is distributive.  So the
  law holds for every chart family over `R` if and only if `Ideal R` is a
  distributive lattice, and criteria that go through
  `distributive_of_sup_inf_le` lose nothing.

The product criterion genuinely leaves the Dedekind one, since a nontrivial
product is never a domain.  `ProductChartPatching` exhibits a witness over
`R = ℤ × ℤ` with the three charts `⊥ × (9)`, `(4) × ⊥`, `(6) × (25)`: the
cover is exhaustive (`prodChartIdeals_iInf_eq_bot`), the base is not a domain
(`not_isDomain_prod`), and the charts are not pairwise comaximal
(`prodChartIdeals_not_isCoprime`), not a chain (`prodChartIdeals_not_chain`)
and not idempotent-generated (`prodChartIdeals_not_isIdempotentElem`), so no
earlier criterion applies.  The product criterion does, and yields the
completely concrete three-chart instance of the `n`-chart global closed
embedding `prodAmbientHopfIdeal_eq_bot`.

### An algebraic route to chart flatness

Module: `RequestProject/Verified/QuotientBaseFlatness.lean`; consumer in
`RequestProject/Conditional/AE3RepresentedFamilyAmbientDescent.lean`.

The flatness obligation of the descent is *chart* flatness: flatness of each
chart coordinate algebra over its own quotient base `R ⧸ I i` (item 4 below).
Until now the only routes to it were geometric.  There is now an algebraic
one:

* `Module.baseChangeEquivOfSurjective` — for a surjective `algebraMap R → S`
  and an `S`-module `M`, the base change `S ⊗[R] M` is `M` itself;
* `Module.Flat.of_surjective_algebraMap` and `Module.Flat.of_quotient_base` —
  hence an `R ⧸ I`-module that is flat over the *global* base `R` is flat over
  `R ⧸ I`;
* `QuotientIndexedFamilyDiagram.chartAlgebra_flat_of_flat` and
  `…familyDescendedAffineGroupOfAmbientComulOfGlobalFlat` — the represented
  `n`-chart descended affine group built from global flatness of the chart
  coordinate algebras.

For a chart cut out by an idempotent the two notions coincide, because such a
chart base is a direct summand of `R`:
`Module.Projective.quotient_span_singleton_of_isIdempotentElem`,
`Module.Flat.quotient_span_singleton_of_isIdempotentElem` and
`Module.flat_iff_flat_quotient_of_isIdempotentElem`.

### The `n`-chart coordinate equalizer and its descended Hopf algebra

Modules: `RequestProject/Verified/FamilyFlatJointInjectivity.lean`,
`RequestProject/Verified/FamilyChartEqualizer.lean`,
`RequestProject/Verified/FamilyChartHopfDescent.lean`,
`RequestProject/Verified/FamilyChartHopfLaws.lean`,
`RequestProject/Verified/FamilyChartCoassoc.lean`,
`RequestProject/Verified/FamilyChartHopfAlgebra.lean`; the uniqueness half of
`n`-chart tensor descent also lives in
`RequestProject/Conditional/AE3FamilyTensorEqualizerDescent.lean`.

The two-chart represented construction has been generalised to an arbitrary
finite family of charts.  For a family of ideals `I : ι → Ideal R`, chart
algebras `B i` carrying Hopf structures over their own bases `R ⧸ I i`, and
overlap algebras `Q i j` with restriction maps `rl i j : B i →ₐ[R] Q i j`,
`rr i j : B j →ₐ[R] Q i j`, write `E := Equalizer B Q rl rr` for the algebra of
families compatible on all pairwise overlaps.  Then:

* `chartFamilyMap_injective` — the chart base changes of a **flat** module over
  a finite exhaustive closed cover `⨅ i, I i = ⊥` are jointly injective; this
  is the `n`-chart replacement of `flatComponentPair_injective`;
* `evaluate`, `ext_of_forall_evaluate`, `algebraMap_injective`,
  `chartBaseChangeEquiv`, and the ambient section with the `n`-chart Milnor
  lifting criterion `ambientMap_surjective_of_kernel_lifting` and the chart
  kernel computation `ker_evaluate_eq_smul`;
* `descendedCounit`, `descendedAntipode`, `descendedComul` together with their
  chart characterisations and uniqueness statements
  (`mk_descendedCounit`, `tensorEvaluation_descendedComul`,
  `descendedCounit_unique`, `descendedComul_unique`), and
  `comulEffectivity_of_inRange_of_flat`;
* the Hopf identities of the descended operations: `hopfComul_rTensor_counit`,
  `hopfComul_lTensor_counit`, `mul_hopfAntipode_rTensor_hopfComul`,
  `mul_hopfAntipode_lTensor_hopfComul`;
* coassociativity: the native chart cubes `B i ⊗ (B i ⊗ B i)` with their
  evaluation `rightTripleEvaluation`, the comparison
  `nativeRightTripleComparisonAdd` and its functorial bijectivity, the joint
  injectivity `rightTripleEvaluations_jointlyInjective_of_family_flat`, and
  finally `hopfComul_coassoc` / `hopfComul_coassoc_of_coordinate_flat`;
* `chartComparison_bijective` — Milnor patching in the form needed above: a
  chart evaluation which is surjective with kernel exactly `I i • E` makes the
  chart comparison `(R ⧸ I i) ⊗[R] E → B i` bijective;
* `nativeTensorComparisonAdd`, `nativeTensorComparisonAdd_bijective` and
  `comulEffectivity_of_inRange_of_milnor` — tensor effectivity reduced to its
  range half: for a flat equalizer with bijective chart comparisons the
  uniqueness half of tensor descent is automatic;
* `familyBialgebra : Bialgebra R E`, `familyHopfAlgebra : HopfAlgebra R E`,
  `familyHopfAlgebraOfMilnor` and `familyHopfAlgebraOfMilnorRange` — the
  assembled structures.  Their inputs are the overlap compatibilities of the
  chart counits and chart antipodes, an exhaustive finite closed cover with the
  distributivity law, flatness of `E`, Milnor patching for the chart
  evaluations, and the range half of tensor effectivity.

So the `n`-chart coordinate equalizer and its Hopf structure are now
constructed, and every Hopf identity for them is proved rather than assumed.

That hypothesis bundle is not vacuous:
`RequestProject/Concrete/FamilyChartHopfNonVacuity.lean` verifies every one of
its hypotheses for the *tautological* diagram of a finite exhaustive closed
cover — chart algebras `R ⧸ I i` with their trivial Hopf structures, overlap
algebras `R ⧸ (I i ⊔ I j)`, restrictions the canonical factor maps.  For that
diagram `tautEquiv` identifies the coordinate equalizer with `R`,
`tautEqualizer_flat`, `evaluate_tautEqualizer_surjective`,
`ker_evaluate_tautEqualizer` and `taut_comulInRange` discharge the remaining
hypotheses, and `tautHopfAlgebra` is the resulting descended Hopf algebra.
`intHopfAlgebra` is a completely concrete instance over `ℤ` with no open
hypotheses at all.

## The componentwise closed embedding, `n` charts

`RequestProject/Verified/FamilyChartClosedEmbedding.lean` upgrades the
componentwise picture to a *global* one: given an ambient coordinate Hopf
algebra `A` over `R` together with chart quotient maps `p i : A →ₐ[R] B i`
compatible on all pairwise overlaps, the ambient map
`ambientMap : A →ₐ[R] E` into the `n`-chart coordinate equalizer intertwines the
descended Hopf operations, and if it is surjective its kernel exhibits the
descended group as a closed subgroup of the ambient group.  Concretely:

* `ambientAffineGroup` — the affine group of the ambient coordinate algebra;
* the three compatibility predicates `AmbientCounitCompatibility`,
  `AmbientAntipodeCompatibility` and `AmbientComulCompatibility`, expressing
  chartwise that the quotient maps respect counit, antipode and
  comultiplication;
* the intertwining theorems `hopfCounit_ambientMap`,
  `hopfAntipode_ambientMap`, `hopfComul_ambientMap`, proved from those
  compatibilities through the chart evaluations and the joint injectivity
  `eq_of_forall_mk_eq` coming from an exhaustive closed cover `⨅ i, I i = ⊥`;
* `VasiuICM.HopfIdeal.kerOfSurjectiveAlgHom`
  (`RequestProject/Verified/HopfIdealKernel.lean`) — the kernel of a
  *surjective algebra* map `A →ₐ[R] C` onto a plain algebra that respects
  counit, comultiplication and antipode is a `HopfIdeal R A`; it recovers the
  earlier `HopfIdeal.kerOfSurjective` (`kerOfSurjectiveAlgHom_eq_kerOfSurjective`);
* `ambientHopfIdeal` — the resulting Hopf ideal cut out by a surjective ambient
  map, with `ambientHopfIdeal_toIdeal` identifying the underlying ideal as
  `ker ambientMap`;
* `ambientQuotientEquiv` — **the global closed embedding**: `A ⧸ ambientHopfIdeal`
  is isomorphic to the `n`-chart coordinate equalizer, and
  `hopfCounit_ambientQuotientEquiv`, `hopfAntipode_ambientQuotientEquiv`,
  `hopfComul_ambientQuotientEquiv` say the isomorphism matches the quotient Hopf
  structure with the descended one;
* `descendedClosedSubgroup` and `descendedClosedSubgroupCoordEquiv` — the
  descended group presented as a closed subgroup of `ambientAffineGroup`, with
  its coordinate algebra identified with the coordinate equalizer;
* `milnorAmbientHopfIdeal`, `milnorAmbientQuotientEquiv`,
  `milnorDescendedClosedSubgroup`, `milnorDescendedClosedSubgroupCoordEquiv` —
  the same conclusions with surjectivity supplied by an ambient Milnor datum
  instead of assumed.

`RequestProject/Conditional/AE3RepresentedFamilyClosedEmbedding.lean` runs this
for the *represented* quotient-indexed diagram
(`familyAmbientHopfIdeal`, `familyAmbientQuotientEquiv`,
`familyDescendedClosedSubgroup`, `familyDescendedClosedSubgroupCoordEquiv`), so
the quotient-indexed diagram now has the closed-embedding analogue that the
common-base `FiniteAffineAmalgamDiagram` interface could not provide.

The hypothesis bundle is again not vacuous:
`RequestProject/Concrete/FamilyChartClosedEmbeddingNonVacuity.lean` discharges
all three ambient compatibilities, surjectivity and comultiplication
effectivity for the tautological diagram (`taut_ambientCounitCompatibility`,
`taut_ambientAntipodeCompatibility`, `taut_ambientComulCompatibility`,
`ambientMap_taut_surjective`, `taut_comulEffectivity`), computes
`tautAmbientHopfIdeal_eq_bot`, and instantiates it concretely for one chart
over `ℤ` (`TautologicalChartDiagram.intAmbientHopfIdeal_eq_bot`) and for three
pairwise disjoint charts of `ZMod 30`
(`DisjointChartPatching.zmod30AmbientHopfIdeal_eq_bot`).

All of these declarations are covered by the focused regression gate
`RequestProject/Audit/AE3FamilyRepresentedDescentGate.lean`, which additionally
checks structurally that `ambientHopfIdeal` really routes through
`kerOfSurjectiveAlgHom` and the three intertwining theorems, and that the
Milnor route derives its surjectivity from the ambient datum.  Their axioms are
only `propext`, `Classical.choice`, `Quot.sound`.

## The base-change ambient Milnor datum

`RequestProject/Verified/BaseChangeAmbientMilnor.lean` removes one of the
standing *inputs* of the `n`-chart descent.  `AmbientMilnorData` — overlap
compatibility of the chart quotient maps, the Milnor lifting condition, chart
`i` being an algebra over `R ⧸ I i`, and the kernel-splitting condition — used
to be supplied as data.  It is now **constructed** for the chart diagram that
every ambient algebra carries tautologically, namely its own base changes:

```
B i = A ⧸ I i · A,        Q i j = A ⧸ (I i · A ⊔ I j · A)
```

with the canonical factor maps.  For a *flat* `R`-algebra `A`,
`baseChangeAmbientMilnorData` is an ambient Milnor datum for that diagram, on
the single hypothesis that the base chart ideals satisfy the distributivity
law of `n`-fold patching.  The Milnor lifting condition `lift` is exactly where
that law is used, through
`FamilyAlgebraPatching.chartIdeal_distributive`.

Consequences recorded in the same file:

* `baseChangeAmbientMap_surjective` and `baseChangeAmbientMap_injective`, hence
  `baseChangeEqualizerEquiv : A ≃ₐ[R] Equalizer …` — a flat algebra *is* the
  coordinate equalizer of its own base changes over an exhaustive closed cover;
* `dedekindBaseChangeAmbientMilnorData` — over a Dedekind base the
  distributivity hypothesis is automatic, so every flat algebra over a Dedekind
  domain is an ambient Milnor algebra for an arbitrary finite family of chart
  ideals.

Through the `AmbientMilnorData` API this also gives, for the base-change
diagram, surjectivity of the chart evaluations, the chart kernels `I i • E`,
and finite type / noetherianity of the equalizer.

## The Hopf side of the base-change chart diagram

The Hopf side that `BaseChangeAmbientMilnor` left as *input* — chart Hopf
structures on the base changes, and hence the three ambient compatibilities of
the closed embedding — is now supplied, in two new files.

`RequestProject/Verified/HopfStructureTransport.lean` transports coalgebra,
bialgebra and Hopf structures along an algebra equivalence `e : C ≃ₐ[S] D`:
`transportCoalgebra`, `transportBialgebra`, `transportHopfAlgebra`, with
comultiplication `(e⁻¹ ⊗ e⁻¹) ∘ comul ∘ e`, counit `counit ∘ e` and antipode
`e⁻¹ ∘ antipode ∘ e`, together with the defining equations of the three
transported operations.

`RequestProject/Verified/BaseChangeChartHopf.lean` applies this to the
base-change chart diagram of a Hopf algebra `A` over `R`.  Each chart
`A ⧸ I i · A` is canonically the base change `(R ⧸ I i) ⊗[R] A`
(`chartTensorEquiv`), so it inherits a Hopf structure `chartHopfAlgebra` over
its own chart base `R ⧸ I i`, and the three operations are computed on chart
classes by the ambient ones (`chart_counit_mk`, `chart_antipode_mk`).  On the
overlaps, `overlapCounit` and `overlapAntipode` are constructed and shown to be
compatible with both restrictions (`overlapCounit_left/right`,
`overlapAntipode_left/right`).  The three ambient compatibilities are then
proved outright:

* `ambientCounitCompatibility`,
* `ambientAntipodeCompatibility`,
* `ambientComulCompatibility`.

Consequences, for a *flat* Hopf algebra `A` over `R` and a finite exhaustive
closed cover satisfying the distributivity law:

* `equalizerFlat`, `baseChangeComulInRange` and `baseChangeComulEffectivity` —
  the descended comultiplication exists and is unique, with no range condition
  left to assume;
* `baseChangeAmbientHopfIdeal` — the Hopf ideal produced by the `n`-chart
  closed-embedding theorem, now with **every** input discharged;
* `baseChangeAmbientHopfIdeal_eq_bot` — that Hopf ideal is `⊥`: a flat Hopf
  algebra is cut out of itself by the zero Hopf ideal, i.e. it *is* the
  coordinate equalizer of its own base changes as a Hopf algebra;
* `hopfCounit_baseChangeEqualizerEquiv`, `hopfAntipode_baseChangeEqualizerEquiv`
  and `hopfComul_baseChangeEqualizerEquiv` — the three descended operations
  agree with the ambient ones under `baseChangeEqualizerEquiv`.

For a *finite-type* flat Hopf algebra the same package gives the geometric
statement: `baseChangeDescendedClosedSubgroup` is the closed subgroup of
`Spec A` descended from the base-change chart diagram, and
`baseChangeDescendedClosedSubgroup_eq_whole` says it is the **whole** ambient
group — glueing a finite-type flat affine group from its own base changes along
an exhaustive closed cover recovers the group itself, not a proper closed
subgroup.  `baseChangeDescendedCoordEquiv` identifies its coordinate algebra
with `A`.

Over a Dedekind base the distributivity hypothesis is automatic, giving
`dedekindBaseChangeAmbientHopfIdeal_eq_bot`: *every* flat Hopf algebra over a
Dedekind domain is the Hopf-algebra coordinate equalizer of its own base
changes, along an arbitrary finite family of chart ideals with trivial
intersection.  `RequestProject/Concrete/BaseChangeHopfChartPatching.lean`
instantiates this at a Hopf algebra which is *not* the base ring: the
coordinate ring `ℤ[x, x⁻¹] = MonoidAlgebra ℤ (Multiplicative ℤ)` of the
multiplicative group over `ℤ`, with the three-chart cover `⊥`, `(4)`, `(6)` of
`DedekindChartPatching` — a cover covered by no earlier patching criterion.
The result is `gmAmbientHopfIdeal_eq_bot`.

All of these declarations are covered by the focused regression gate
`RequestProject/Audit/BaseChangeHopfDescentGate.lean`, which additionally
checks structurally that the chart Hopf structures are really transported along
the base-change isomorphism, that effectivity really goes through the Milnor
route and the ambient comultiplication, that the cut-out Hopf ideal really
routes through `milnorAmbientHopfIdeal` fed by the three ambient
compatibilities, and that the concrete instance really instantiates the general
Dedekind statement.  Their axioms are only `propext`, `Classical.choice`,
`Quot.sound`.

## Descent of flatness along a finite flat cover

`RequestProject/Verified/FlatCoverDescent.lean` adds a local-to-global route to
the chart-flatness obligation.  Mathlib knows faithfully flat descent of
flatness for a *single* algebra; a finite family of flat algebras that is only
*jointly* faithfully flat suffices:

* `Module.Flat.of_flat_tensorProduct_of_faithfullyFlat` — for a faithfully flat
  `R`-*module* `S` (no algebra structure needed), flatness of `S ⊗[R] M` over
  `R` already forces flatness of `M`;
* `Module.Flat.pi_of_fintype` — a finite product of flat modules is flat;
* `Module.FaithfullyFlat.pi_of_maximal_cover` — a finite family of flat
  `R`-algebras in which every maximal ideal of `R` stays proper in at least one
  member has faithfully flat product (the algebraic form of "the family covers
  `Spec R`");
* `Module.Flat.of_flat_cover` and `Module.flat_iff_flat_cover` — hence `M` is
  flat over `R` **iff** every base change `S i ⊗[R] M` is flat over `S i`;
* `Module.FaithfullyFlat.of_faithfullyFlat_cover` and
  `Module.faithfullyFlat_iff_faithfullyFlat_cover` — the same descent for
  *faithful* flatness;
* `Module.FaithfullyFlat.pi_localizationAway_of_span_eq_top`,
  `Module.Flat.of_flat_localizationAway_cover` and
  `Module.Flat.of_flat_two_localizationAway` — the Zariski instance: finitely
  many elements generating the unit ideal form such a cover.

`RequestProject/Concrete/ZariskiFlatCoverSharpness.lean` records that this is a
genuine gain over the one-algebra statement:
`Module.not_faithfullyFlat_localizationAway` shows a localization away from a
non-unit is never faithfully flat, so neither `ℤ[1/2]` nor `ℤ[1/3]` is
faithfully flat over `ℤ` (`not_faithfullyFlat_two`, `not_faithfullyFlat_three`)
while their product is (`faithfullyFlat_pi_two_three`).

The route is wired into the flatness obligation of the descent in
`RequestProject/Conditional/AE3ContractedQuotientFlatness.lean`:
`PiContractedQuotientFlatness.flat_of_flatCover` and
`…flat_of_localizationAway_cover` for the actual contracted quotient, together
with the closure packages `flatClosureDataOfH0PrimeFlatOfFlatCover`,
`flatClosureDataOfH0PrimeFlatOfLocalizationAwayCover`,
`hasHopfClosureOfH0PrimeFlatOfFlatCover` (global and chartwise) and
`toComponentClosureDataOfFlatCover`.  The focused gate
`RequestProject/Audit/FlatCoverDescentGate.lean` checks that the new criterion
really goes through the general descent theorem and not through the earlier
smoothness, freeness or torsion-freeness criteria, and prints the axioms (only
`propext`, `Classical.choice`, `Quot.sound`).

## The distributivity law of `n`-fold patching is *exactly* arithmeticity

The law

```
(⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)
```

was already known to hold for every chart family over `R` iff the ideal lattice
of `R` is distributive (`distributive_forall_iff_sup_inf_le`), with the
sufficient *arithmetical* criterion
`Ideal.sup_inf_le_of_preValuationRing_localization`.
`RequestProject/Verified/ArithmeticalIdealLattice.lean` proves the converse, so
the criterion becomes a characterization:

* `Ideal.span_le_total_of_sup_inf_le` — over a **local** ring a distributive
  ideal lattice makes any two principal ideals comparable: distributivity of
  `(a) ⊓ ((b) ⊔ (a+b))` writes `a = u + (a+b)t` with `u ∈ (a) ⊓ (b)`, and one
  of `t`, `1 - t` is a unit;
* `Ideal.le_total_of_sup_inf_le` and `Ideal.preValuationRing_of_sup_inf_le` —
  hence *all* ideals of such a local ring are totally ordered;
* `Ideal.sup_inf_le_localization` — distributivity of the ideal lattice passes
  to every localization, because every ideal of a localization is extended and
  extension commutes with `⊔` and `⊓`;
* `Ideal.sup_inf_le_iff_preValuationRing_localization` — **the ideal lattice of
  `R` is distributive iff every localization at a prime is a
  `PreValuationRing`**;
* `FamilyIdealQuotientEqualizer.distributive_forall_iff_preValuationRing_localization`
  — so the patching law holds for every chart family over `R` iff `R` is
  arithmetical, and
  `…exists_not_distributive_of_not_preValuationRing` produces a violating
  three-chart family over any non-arithmetical base.

`RequestProject/Concrete/PolynomialChartPatchingObstruction.lean` makes the
failure concrete over a base that is a Noetherian **domain**, unlike the
square-zero counterexample of `FamilyPatchingObstruction`: over `ℤ[X]` with the
charts `(X)`, `(2)`, `(X + 2)`, the element `2` lies in
`((X) ⊔ (X+2)) ⊓ ((2) ⊔ (X+2))` but not in `((X) ⊓ (2)) ⊔ (X+2)`, since
evaluation at `X = -2` kills `(X+2)` and sends `(X) ⊓ (2) ⊆ (2X)` into `4ℤ`
(`zxTwoMemSup`, `zxInfDvd`, `zxTwoNotMemInfSup`, `zxNotSupInfLe`,
`zxChartNotDistributive`); by the characterization, `ℤ[X]` is therefore not
arithmetical (`zxNotPreValuationRingLocalization`).  So the Dedekind and
arithmetical criteria are not idle hypotheses: the simplest polynomial
extension of a Dedekind base already violates the law.

The class of admissible bases is moreover stable under the operations the
descent performs on them:
`Ideal.sup_inf_le_of_surjective` descends distributivity along any surjective
ring homomorphism, hence `Ideal.sup_inf_le_quotient` gives it for every quotient
`R ⧸ I` and `FamilyIdealQuotientEqualizer.distributive_of_quotient_base` says
that the *chart bases* of a cover inherit the patching law from the global base,
so `n`-fold patching may be iterated chartwise.  Through the characterization
this also reads as stability of arithmeticity:
`Ideal.preValuationRing_localization_quotient`.

The focused gate `RequestProject/Audit/ArithmeticalIdealLatticeGate.lean` pins
all of this, checks that the characterization really combines the new
implication with the earlier sufficient criterion and that the `ℤ[X]` witness
really derives non-arithmeticity from the characterization, and prints the
axioms (only `propext`, `Classical.choice`, `Quot.sound`).

## What remains open in P2

1. **Reductivity**, and its faithfully-flat / strict-henselian descent
   (`CorrectedAE3Global.StrictHenselianDescentBoundary.reductive_of_faithfullyFlat_strictHenselian`).
2. **Global comparison** of the integral `R₀`-closure after base change with the
   constructed group over `R`.
3. **Componentwise closed embedding.**  The quotient-indexed analogue asked
   for here is now *constructed and proved* (see the section above): for `n`
   charts, for an ambient Milnor datum, and for the represented
   quotient-indexed diagram, with a non-vacuous hypothesis bundle and concrete
   instances.  What is still open is the *input* side for the actual corrected
   source branch: the three ambient compatibilities
   (`AmbientCounitCompatibility`, `AmbientAntipodeCompatibility`,
   `AmbientComulCompatibility`) and the surjectivity of the ambient coordinate
   map — equivalently an ambient Milnor datum — must still be supplied from
   `CorrectedAE3Global.GlobalAmalgamationData` rather than assumed.
4. **Flatness of the contracted chart coordinate algebras** over their own
   quotient bases.  This is what the flatness obligation of the descent has
   been reduced to; the routes currently available for it are the geometric
   ones of `PiContractedQuotientFlatness` (smoothness, or freeness of every
   maximal localization) and — as of this round — the algebraic one of
   `QuotientBaseFlatness` (flatness over the global base `R`, which for a
   clopen chart is even equivalent to chart flatness).  As of this round there
   is also a **torsion-freeness** route:
   `PiContractedQuotientFlatness.flat_of_torsion_eq_bot` over an arithmetical
   (Prüfer) domain base and
   `…flat_of_torsion_eq_bot_of_isDedekindDomain` over a Dedekind one, wired
   into the closure packages as
   `flatClosureDataOfH0PrimeFlatOfTorsionFree`,
   `hasHopfClosureOfH0PrimeFlatOfTorsionFree` (global and chartwise) and
   `toComponentClosureDataOfTorsionFree`; it needs neither smoothness nor any
   freeness input.  As of this round there is in addition a **flat-cover**
   route (see the section above): `PiContractedQuotientFlatness.flat_of_flatCover`
   and `…flat_of_localizationAway_cover` discharge the obligation from flatness
   after base change to a finite family of flat algebras that only jointly
   covers the chart base — in particular on a finite principal open cover —
   wired into the closure packages as
   `flatClosureDataOfH0PrimeFlatOfFlatCover`,
   `flatClosureDataOfH0PrimeFlatOfLocalizationAwayCover`,
   `hasHopfClosureOfH0PrimeFlatOfFlatCover` (global and chartwise) and
   `toComponentClosureDataOfFlatCover`.  Establishing any of these for the
 contracted chart coordinate algebras themselves is still open.

The three derivation routes are now independently exposed in
`RequestProject/Vasiu/R2FlatnessRegression.lean`: smoothness, Dedekind
torsion-freeness, and a finite flat cover.  The regression keeps their
hypotheses explicit and does not provide those hypotheses for the corrected
AE.3 source branch.
5. **More than two charts**: the general `n`-chart coordinate equalizer, its
   descended Hopf structure and the Hopf identities are constructed and proved
   (see the section above), and so is the *represented* `n`-chart diagram
   (`AE3RepresentedQuotientFamilyDiagram`, with the overlap compatibilities in
   `AE3RepresentedFamilyHopfCompatibility`, the pairwise Milnor data in
   `AE3RepresentedFamilyRestrictionKernels`, the descended Hopf algebra in
   `AE3RepresentedFamilyHopfAlgebra`, the flatness reduction in
   `AE3RepresentedFamilyFlatness` and the ambient route in
   `AE3RepresentedFamilyAmbientDescent`).  What is still open on that route is
   the input side: the ideal distributivity law of `n`-fold patching (automatic
   for two charts, and — as of the last rounds — for pairwise disjoint charts,
   idempotent charts, chains, and any distributive ideal lattice; as of this
   round also for *any* chart family over a Dedekind domain
   (`Ideal.sup_inf_le_of_isDedekindDomain`,
   `FamilyIdealQuotientEqualizer.distributive_of_isDedekindDomain`, with the
   three-chart instance `DedekindChartPatching.zAmbientHopfIdeal_eq_bot` over
   `ℤ` — charts `⊥`, `(4)`, `(6)`, which are neither pairwise comaximal nor a
   chain nor idempotent-generated, so no earlier criterion covers them), and —
   as of this round — for any base whose localizations at the maximal ideals
   have distributive ideal lattices (`Ideal.sup_inf_le_of_localization_maximal`,
   in particular for an arithmetical/Prüfer base,
   `Ideal.sup_inf_le_of_preValuationRing_localization`) and for any product of
   two such bases (`Ideal.sup_inf_le_prod`, with the three-chart instance
   `ProductChartPatching.prodAmbientHopfIdeal_eq_bot` over `ℤ × ℤ`, a base that
   is not a domain); and — as of this round — now *characterized*: the law
   holds for every chart family over `R` exactly when `R` is arithmetical
   (`FamilyIdealQuotientEqualizer.distributive_forall_iff_preValuationRing_localization`),
   and it genuinely fails over the Noetherian domain `ℤ[X]`
   (`PolynomialChartPatchingObstruction.zxChartNotDistributive`), so it is not
   a gap to be closed but a real restriction on the admissible bases), the
   comultiplication range condition unless an ambient
   comultiplication is supplied, chart flatness (item 4 above), and the
   construction of an ambient Milnor datum from a corrected source branch
   (for the *base-change* chart diagram of a flat algebra that datum is now
   constructed unconditionally from the distributivity law, and — as of this
   round — so are its chart Hopf structures and all three ambient
   compatibilities, see the section above; but the corrected source branch
   supplies a different diagram, whose chart Hopf structures are still inputs).
6. Construction of `H0PrimeRootBigCell.Certificate` and of the contracted
   quotient covers from every corrected source branch, as already recorded in
   the two progress reports.

P2 is therefore **not** complete.  No declaration in the work described above
is an `IsReductiveClosure` predicate and no reductivity conclusion is claimed.
