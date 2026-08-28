# Public AE.3 §4.3.6 fraction-field deconflation (round O2)

**Date:** 2026-08-14.
**Scope:** remove the `Frac(R)`-based architecture from the *public*
source-facing §4.3.6 package and reindex its generic objects over the correct
π-localized base `R[1/π]`, while keeping `R₀[1/π]`, `Frac(R₀)` and `R[1/π]`
formally distinct and preserving the legitimate §4.3.7 domain/fraction-field
library.
**Out of scope (O3):** constructing `H'` as the base change of `H₀'`, the
`GL(M₀)`/`GL(M)` constructors, reductivity under base change, the component
closures `H_i'`, nilradical overlap thickening, the amalgamated global closure,
tori/root recovery, `AUT^{ss}`, `HodgeCover`.

---

## 0. The source distinction being enforced

Vasiu uses two *different* generic constructions, and the earlier public
package conflated them.

| source place | base | generic object | correct formal home |
| --- | --- | --- | --- |
| §4.3.6(3) | `R₀` noetherian integral local `O`-algebra | `H₀'` over `R₀[1/π]` | `PiLocalizationBase.R0PiLocalization` |
| §4.3.6(3) | `R = R₀^{sh}`, noetherian **reduced** local `O`-algebra | `H'` over `R[1/π]`, the pullback of `H₀'` | `PiLocalizationBase.RPiLocalization` |
| §4.3.7(3) | an integral domain `A` | `F = Frac(A)`, Zariski closure of `G_F` | `Open/FlatSchematicClosureTarget.lean`, `Concrete/GenericFibreLocalization.lean` |

`R` is only *reduced*: it generally has several minimal primes — that is
precisely what the chart ideals `I_i ⊂ R` of §4.3.6(3) describe — so `Frac(R)`
does not exist, and assuming `IsDomain R` collapses the source's own
codimension-zero condition on the `I_i`
(`QuotientBaseGeometry.IsCodimensionZeroComponentIdeal.eq_bot_or_eq_top`).
`Frac(R₀)` *does* exist and is a legitimate auxiliary object, but it is **not**
`R₀[1/π]` and **not** `R[1/π]`; none of the three is identified with another
anywhere in the project, definitionally or by hypothesis.

---

## 1. Occurrence census and A/B/C classification

Searched terms: `Frac(`, `IsFractionRing`, `FractionRing`, `GenericFibre`,
`genericFibre`, `toGenericFibre`, `GenericFibreSubgroupData`,
`FlatSchematicClosureTarget`, `SchematicClosure`, `IsDomain`, over the public
(non-`Scratch`) dependency cone.

Classification key:

* **A** — legitimate §4.3.7-style domain/fraction-field mathematics (kept);
* **B** — illegitimate §4.3.6 `Frac(R)` conflation (removed/retyped this round);
* **C** — unrelated occurrence (untouched).

### 1.1 Category B — removed or retyped

| file | declaration / field | old form | new form |
| --- | --- | --- | --- |
| `Conditional/VasiuAE3ActualSourceData.lean` | `GenericIdealRadicalityHypothesis` | indexed by `{K} [Field K] [Algebra R K] [IsFractionRing R K]` and a Hopf ideal of `(ambient.genericFibre K).Coord` | indexed by `{O} [CommRing O] (π : O)` and a Hopf ideal of `(ambient.baseChange (RPiLocalization O π R)).Coord` |
| " | `GenericIdealRadicalityHypothesis.genericFibreSubgroup_isReduced` | over `ambient.genericFibre K` | over `ambient.baseChange (RPiLocalization O π R)` |
| " | `VasiuAE3ActualSourceData.domainR` | `IsDomain R` | **removed**; replaced by `reducedR : IsReduced R` |
| " | `VasiuAE3ActualSourceData.K`, `fieldK`, `algebraRK`, `fractionRingRK` | `K : Type u`, `Field K`, `Algebra R K`, `IsFractionRing R K` | **removed** |
| " | — | — | **added:** `O`, `commRingO`, `π`, `algebraOR₀`, `algebraOR`, `pi_mem_nonZeroDivisors`, `strictHenselization_algebraMap` |
| " | `VasiuAE3ActualSourceData.genericIdeal` | `HopfIdeal K (AmbientGroup.genericFibre K).Coord` | `HopfIdeal (RPiLocalization O π R) (AmbientGroup.baseChange (RPiLocalization O π R)).Coord` |
| " | `VasiuAE3ActualSourceData.closureInput` | `GenericFibreSubgroupData` | `PiGenericFibreSubgroupData` |
| " | `VasiuAE3ActualSourceData.map_schematicClosureIdeal` | stated with `toGenericFibre K` | stated with `toBaseChange (RPiLocalization O π R)` |
| " | `VasiuAE3ActualSourceData.genericFibreSubgroup_isReduced` | quotient of `(AmbientGroup.genericFibre K).Coord` | quotient of `(AmbientGroup.baseChange (RPiLocalization O π R)).Coord` |
| `Conditional/AffineAmalgamatedGroup.lean` | `AmalgamatedEmbeddingClosureData` binders `domainR`, `K`, `fieldK`, `algebraRK`, `fractionRingRK` | `IsDomain D.R` + fraction field | **removed**; replaced by `reducedR : IsReduced D.R`, `O`, `commRingO`, `π`, `algebraOR`, `pi_mem_nonZeroDivisors` |
| " | `AmalgamatedEmbeddingClosureData.genericIdeal`, `genericFibre_eq_original` | over `ambient.genericFibre K` | over `ambient.baseChange (RPiLocalization O π D.R)` |
| " | `AmalgamatedEmbeddingClosureData.closureInput` | `GenericFibreSubgroupData` | `PiGenericFibreSubgroupData` |
| " | `AmalgamatedEmbeddingClosureData.contractedClosure`, `flatClosure` | `ContractedClosureData`, `FlatClosureGroupData` | `PiContractedClosureData`, `PiFlatClosureGroupData` |
| `Audit/TrivialAE3Model.lean` | the two anti-vacuity instances | supplied `K := Base`, `IsFractionRing` witnesses | supply `O := Base`, `π := 1`, `pi_mem_nonZeroDivisors`, `strictHenselization_algebraMap`, and a radicality witness through `Algebra.TensorProduct.rid` |

Theorem *names* were preserved throughout: only bases changed.
`amalgamatedGroup_eq_schematicClosure` and the closure API of the amalgamated
datum keep their statements modulo the new generic base.

### 1.2 Category A — legitimate §4.3.7 mathematics, preserved unchanged

| file | declarations |
| --- | --- |
| `Open/FlatSchematicClosureTarget.lean` | `GenericFibreSubgroupData` (+ its whole API: `genericGroup`, `toGeneric`, `contractedIdeal`, `map_contractedIdeal_le/_eq`, `eq_contractedIdeal_of_flat`, `closureQuotient…`), `ContractedClosureData`, `FlatClosureGroupData`, `ReductiveClosureTarget`, the trivial anti-vacuity instances |
| `Concrete/GenericFibreLocalization.lean` | `incl`, `isLocalizedModule_mk`, `exists_smul_eq_one_tmul`, `one_tmul_eq_zero_iff`, `map_comap_eq`, `comap_map_eq_of_saturated`, `saturated_of_flat_quotient` |
| `Concrete/AffineGroupBaseChange.lean` | `AffineGroupHopf.genericFibre`, `AffineGroupHopf.toGenericFibre` (the fraction-field abbreviations over an integral base) |
| `Conditional/AE3PiLocalizationBase.lean` | `IsDomain R₀`-based results on `R₀`/`R₀[1/π]` (integrality propagation) |

None of these was deleted, weakened or renamed. They are now *quarantined* from
the §4.3.6 public modules by the regression guard of §4 below.

### 1.3 Category C — unrelated occurrences (untouched)

`RequestProject/Kummer.lean`, `RequestProject/Main.lean`,
`RequestProject/Bridge.lean`, `RequestProject/Framework.lean`
(`ContainsGenericFibre` of the Kummer layer),
`RequestProject/Open/SectionedQuadraticTargets.lean`, the `Verified/*` valuation
and Kummer files (`StageFractionField`, `GenericKummer`,
`AdjacentGenericFibre`, …), and the descriptive audit strings in
`Audit/SourceTypeCensus.lean` / `Audit/GateReport.lean`.  All of these concern
either the Kummer/valuation development or documentation prose, not the AE.3
§4.3.6 carrier.  (The two stale sentences in `Audit/SourceTypeCensus.lean` that
described the AE.3 package's generic fibre as living "over the fraction field"
were corrected; that is documentation, not a type change.)

---

## 2. New and retyped Lean infrastructure

### 2.1 `RequestProject/Concrete/PiLocalizedFibre.lean` (new)

The π-localized counterpart of `GenericFibreLocalization`, stated for an
arbitrary submonoid `S ≤ R` with `[IsLocalization S K]` and **no** `IsDomain` /
`IsFractionRing` hypothesis: `incl`, `isLocalizedModule_mk`,
`exists_smul_eq_one_tmul`, `one_tmul_eq_zero_iff`, `map_comap_eq`,
`exists_smul_eq_one_tmul_mem`, `comap_map_eq_of_saturated`,
`saturated_of_flat_quotient` (the last needs `S ≤ nonZeroDivisors R`).

### 2.2 `RequestProject/Conditional/AE3PiSchematicClosure.lean` (new)

`PiGenericFibreSubgroupData` — the §4.3.6(3) input datum: `O`, `π : O`, a
reduced noetherian `O`-algebra `R` with
`pi_mem_nonZeroDivisors : algebraMap O R π ∈ nonZeroDivisors R`, an ambient
`AffineGroupHopf R` and a Hopf ideal of the *constructed* base change
`ambient ×_R R[1/π]`.  Derived: `piBase`, `piPowers`, `isLocalization_piBase`,
`piPowers_le_nonZeroDivisors`, `algebraMap_piBase_injective`, `piGenericGroup`,
`toPiGeneric`, `counit_toPiGeneric`, `antipode_toPiGeneric`, `contractedIdeal`,
`mem_contractedIdeal`, `closureQuotient`, `map_contractedIdeal_le/_eq`,
`counit_eq_zero_of_mem_contractedIdeal`, `antipode_mem_contractedIdeal`,
`smul_mem_contractedIdeal_iff`, `eq_contractedIdeal_of_flat`,
`closureQuotientMap(_injective)`; layers `PiContractedClosureData`,
`PiFlatClosureGroupData`; anti-vacuity instances `trivialPiGenericFibreData`
and companions.

Injectivity of `R → R[1/π]`, which the fraction-field layer obtained from
`IsFractionRing.injective`, is here obtained from regularity of the uniformizer.

### 2.3 `RequestProject/Conditional/AE3PiLocalizationBase.lean` (extended)

`PiLocalizationBase.pi_mem_nonZeroDivisors_of_flat`: if `O` is a domain,
`π ≠ 0` and `B` is a flat `O`-algebra, then `algebraMap O B π ∈ nonZeroDivisors B`.
This is the source justification of the new `pi_mem_nonZeroDivisors` field —
`R` and `R₀` are flat `O`-algebras in §4.3.6(3) — supplied as a theorem so the
field is not an unmotivated hypothesis.

### 2.4 File split (mechanical)

`AE3QuotientBase.lean` was split: the quotient-base geometry and its
anti-collapse example moved to new
`RequestProject/Conditional/QuotientBaseGeometry.lean`; `AE3QuotientBase.lean`
retains only the package wrappers.  This was required to break the import cycle
created by the public package now depending on the π-localization spine.  No
declaration was renamed.

---

## 3. Current roles of the bases

| base | Lean | who lives there now | who will live there (later rounds) |
| --- | --- | --- | --- |
| `R₀[1/π]` | `PiLocalizationBase.R0PiLocalization O π R₀` | `M₀[1/π]` (module layer, O1); the target base of `H₀'` | `H₀'` and `GL(M₀)_{R₀[1/π]}` (O3) |
| `Frac(R₀)` | `FractionRing R₀` / any `IsFractionRing R₀ F` | nothing in the §4.3.6 package; available for §4.3.7-style arguments on the integral layer | general generic-field arguments only |
| `R[1/π]` | `PiLocalizationBase.RPiLocalization O π R` | `M[1/π]`; `VasiuAE3ActualSourceData.genericIdeal`; `AmalgamatedEmbeddingClosureData.genericIdeal`; the whole `PiGenericFibreSubgroupData` closure layer | `H'` as the base change of `H₀'` (O3) |
| `(R/I_i)[1/π]` | `PiLocalizationBase.componentPiLocalization` | component modules `M ⊗_R R/I_i` and their π-localizations | component groups `H_i'` and their closures (O4) |
| `(R/(I_i+I_j))[1/π]` | `PiLocalizationBase.overlapPiLocalization` | overlap modules | overlap comparison of the `H_i'` (O4) |

`Frac(R)` occurs nowhere: it does not exist for the reduced `R`.

The component/overlap **group** placeholders of `VasiuAE3ActualSourceData`
(`LocalCoordinateAlgebra`, `LocalReductiveClosureGroup`,
`OverlapCoordinateAlgebra`, …) are still `R`-based and remain classified
`STRUCTURALLY_REAL_BUT_WRONG_BASE`; O2 only guarantees that they do **not** route
through any fraction field.  Their migration to `(R/I_i)[1/π]` and
`(R/(I_i+I_j))[1/π]` is the O4 component-closure round, as the prompt's scope
boundary requires.

---

## 4. Regression guards

A new guard block was appended to `RequestProject/Audit/GateTests.lean`
("Public §4.3.6 fraction-field deconflation guard (O2)").  It runs at
elaboration time and fails the build if:

1. `domainR`, `K`, `fieldK`, `algebraRK` or `fractionRingRK` reappears as a
   field of `VasiuAE3ActualSourceData` or of
   `FiniteAffineAmalgamDiagram.AmalgamatedEmbeddingClosureData`;
2. either carrier loses `O`, `π`, `reducedR` or `pi_mem_nonZeroDivisors`;
3. `VasiuAE3ActualSourceData` loses `domainR₀` (the deconflation must not delete
   the legitimate integral layer);
4. either public `genericIdeal` field stops being indexed over a π-localization
   constant (`RPiLocalization` / `R0PiLocalization` / `PiLocalization` /
   `Localization.Away`);
5. any non-internal declaration of the public modules
   `VasiuAE3ActualSourceData`, `AE3PiSchematicClosure`, `AffineAmalgamatedGroup`,
   `PiLocalizedFibre` mentions `IsFractionRing` or `FractionRing` in its type —
   this is what would silently identify `R[1/π]` or `R₀[1/π]` with `Frac(R₀)` —
   or is stated through `AffineGroupHopf.genericFibre`,
   `AffineGroupHopf.toGenericFibre` or the §4.3.7 datum
   `GenericFibreSubgroupData` (this clause also covers the component/overlap
   projections of the package, so component groups cannot be routed through a
   fraction field);
6. any declaration of `AE3PiSchematicClosure` acquires `IsDomain`;
7. either closure library disappears: the guard demands the presence of both the
   §4.3.7 declarations (`GenericFibreSubgroupData`,
   `GenericFibreSubgroupData.map_contractedIdeal_eq`, `ContractedClosureData`,
   `FlatClosureGroupData`, `GenericFibreLocalization.map_comap_eq`) and the
   §4.3.6 ones (`PiGenericFibreSubgroupData`, its `map_contractedIdeal_eq` and
   `algebraMap_piBase_injective`, `PiContractedClosureData`,
   `PiFlatClosureGroupData`, `PiLocalizedFibre.map_comap_eq`,
   `pi_mem_nonZeroDivisors_of_flat`).

The pre-existing π-localization guard (which already forbids identifying
`R₀[1/π]` with `Frac(R₀)` inside `AE3PiLocalizationBase`) and the module-layer
guard remain in force.  Legitimate fraction-field infrastructure is *not*
globally banned: the guard is scoped to the source-facing §4.3.6 module list.

### Fixtures exercised (all reverted)

| fixture | injected | result |
| --- | --- | --- |
| A | a declaration mentioning `IsFractionRing` added to `VasiuAE3ActualSourceData.lean` | guard fired (clause 5); reverted |
| B | `[IsDomain A]` on a declaration of `AE3PiSchematicClosure.lean` | guard fired (clause 6); reverted |
| C | `algebraMap_piBase_injective` renamed away | guard fired (clause 7); reverted |

---

## 5. What remains for O3

The source sentence still *not* formalized is §4.3.6(3)'s

> `H'` is the pull back to `R[1/π]` of a reductive subgroup `H₀'` of
> `GL(M₀)_{R₀[1/π]}`.

At O2, `genericIdeal` is an honest **external** source datum over the correct
base `R[1/π]`; nothing in the package asserts the pullback relation, and no
`Prop` was invented to stand in for it.  The O3 dependency cone is:

1. an affine-group constructor for `GL(M)` of a finite free module (absent from
   the project and from pinned Mathlib) — the hard blocker;
2. `GL(M₀)_{R₀[1/π]}` as its base change along `R₀ → R₀[1/π]`;
3. `H₀'` as a closed subgroup (Hopf ideal) of that group;
4. `H' := H₀' ×_{R₀[1/π]} R[1/π]` via `AffineGroupHopf.baseChange` along the
   canonical `PiLocalizationBase.r0ToRPiLocalization` — for which the O2 field
   `strictHenselization_algebraMap` (the structure map is an `O`-algebra map) is
   exactly the hypothesis that makes the canonical map applicable;
5. replacing the external `genericIdeal` by the ideal obtained from `H₀'` under
   that base change, with the current field retained as a comparison datum.

Reductivity of `H₀'` (and its stability under base change) remains external
mathematics: the project defines no reductive group scheme, and O2 introduced
nothing pretending otherwise.

---

## 6. Verification performed

* Targeted builds of every changed public file:
  `RequestProject.Concrete.PiLocalizedFibre`,
  `RequestProject.Conditional.QuotientBaseGeometry`,
  `RequestProject.Conditional.AE3QuotientBase`,
  `RequestProject.Conditional.AE3PiLocalizationBase`,
  `RequestProject.Conditional.AE3PiSchematicClosure`,
  `RequestProject.Conditional.AffineAmalgamatedGroup`,
  `RequestProject.Conditional.VasiuAE3ActualSourceData`,
  `RequestProject.Audit.TrivialAE3Model`,
  `RequestProject.Audit.SourceTypeCensus`,
  `RequestProject.Audit.GateTests`.
* `RequestProject.Audit.GateTests`: all guard blocks log, including the new one;
  "semantic gate regression suite: 30 expectations met".
* `scripts/run_semantic_gates.sh`: 0 violations.
* One incremental `lake build` (no `lake clean`).
* Scan of new/edited code for `sorry`, `admit`, `axiom`, `unsafe`,
  `implemented_by`: none.
