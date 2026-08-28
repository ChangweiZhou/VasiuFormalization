> **Superseded execution queue.** This file is retained as historical evidence
> from 2026-08-22. The active order is the Revision-5 roadmap and
> `CURRENT_FRONTIER.md`; “complete” entries below are local conditional edges,
> not Target-M completion.

# Weighted roadmap traversal

Date: 2026-08-22

This is an execution queue, not a completion claim.  Scores are recomputed
after each completed edge.  The score is
`downstream-unlocks × source-criticality × readiness / estimated-local-cost`.
Readiness is zero when an edge requires a still-untyped source theorem rather
than a construction available in the tree.

## Current frontier

| edge | unlocks | readiness | score band | disposition |
| --- | --- | ---: | ---: | --- |
| quotient equalizer to affine group | global corrected AE.3 carrier | complete | complete | constructed and rechecked |
| split torus/base-change comparisons | torus part of reductivity base change | complete | complete | constructed from Aristotle and rechecked |
| split reductive weight naturality | base-changed root datum | complete | complete | `baseChange_torusConjugationMap`, `baseChange_rootWeightMap`, and `baseChange_root_weight` compile and are guarded |
| generation after base change | general reductivity base change | medium | Hopf-ideal boundary | under faithful flatness, generation is reduced to `HopfIdeal.BaseChangeDescent` extension/contraction for arbitrary Hopf ideals of `S ⊗[k] O(G)` |
| `H0Prime` root/big-cell certificate | closure flatness and component Hopf closures | high | packaged boundary | `Certificate.toRootBigCellPrincipalCover`, `H0PrimeSmooth`, and `H0PrimeFlat` compile; remaining work is supplying branch-specific root/translate data |
| SGA3 big-cell to full-overlap packaging | actual overlap equality and quotient descent input | complete | complete | `FullBigCellEvidence.ofSGA3` compiles through the root-cover quotient endpoint |
| reduced big-cell plus nilpotent thickening into global IND | corrected AE.3 global input | complete | complete | represented global input now has reduced-evidence constructors and equality theorems guarded by the focused overlap gate |
| full big-cell evidence from corrected branches | actual overlap equality and quotient descent input | medium | active geometric edge | quotient-amalgamation transport is now transparent; full nonreduced consumers still need normalized overlap roots, common torus, and subgroup identifications |
| contracted quotient covers | Hopf closure on global/chart quotients | medium | packaged | `rootCover_chartSmooth` exposes the chart smoothness supplied by each root-built cover and feeds the descended-group constructor |
| reductive/strict-henselian descent | corrected AE.3 endpoint | low | blocked | needs preceding closure, comparison, and descent theorems |
| represented global ambient effectivity | quotient-indexed global closed embedding | complete | complete | `ambientChartCompatibility` and `ambientKernelMapCondition` are proved; `ambientGlobalEffectivity` takes no input |
| componentwise closed embedding in `GL(M)` | Va3 4.3.6 final step | complete | complete | `ofReducedAmbient` constructs it for every SGA3 amalgam identification, so it is no longer an `INDAmalgamatedReductivityData` field |
| quotient-indexed AE.3 chain into `TargetMSpine` | every AE.3 result, for Target M | complete | complete | `TargetMAE3QuotientIndexedBridge` supplies the edge that did not previously exist |
| AE.3 descended group vs Hodge integral model | R2A | high | **the R2A boundary** | the one remaining object: a source-specific comparison isomorphism over `ℤ_(p)` |

## Traversal rule

1. Take the highest-scoring ready edge.
2. Compile the affected dependency cone and run the semantic gates when the
   public proof surface changes.
3. Re-rank.  If an edge exposes an honest external boundary, do not disguise it
   as a hypothesis-shaped completion; move to the next ready edge while keeping
   the boundary explicit.

## Evidence for the present ordering

The quotient-indexed affine-group construction is now available through
`AE3RepresentedRootCoverQuotientDescent`.  The reductivity branch has actual
base-changed torus and root embeddings, surjectivity proofs, and comparison
maps already available in `SplitReductiveBaseChange`.  The weight side is now
checked through the full chain: antipode compatibility, binary multiplication,
three-factor multiplication, factorwise split-torus/additive comparisons,
duplicate torus collapse, and the final root-weight equality.  The generation
clause still quantifies over arbitrary closed subgroup schemes after base
change, but it has been reduced to Hopf-ideal extension/contraction after
faithfully flat scalar extension.

The traversal also added and checked
`AffineGroupHopf.Hom.baseChange_antipode_tmul`: on an actual tensor generator,
the base-changed coordinate morphism applied after inversion is
`s ⊗ S(φ(b))`.  This removes the antipode step from the pending
three-factor comparison; the remaining work is solely its tensor-product
transport and reassociation.

The next two algebraic subedges are now explicit and checked:
`baseChange_multiplyMaps_tmul` proves the inner binary multiplication formula,
and `tripleTensorBaseChangeAlgEquiv` gives the correctly parenthesized target
comparison for `T × 𝔾ₐ × T`.  The traversal now proceeds to the corresponding
nested three-factor coordinate-map equality.

That nested equality is now proved as `baseChange_multiplyThreeMaps`, by
upgrading the binary formula to an equality of scalar-extended coordinate maps
and composing it with the outer comultiplication comparison.  The next
specialization step transports this equality through the split-torus and
additive-group comparison equivalences to obtain the base-changed conjugation
map.

`AffineGroupHopf.Hom.baseChange_comp_antipode` now upgrades inversion to a
full scalar-extended coordinate-map equality (rather than just its canonical
generators).  Thus the remaining conjugation work is the explicit transport
through the torus and additive comparison equivalences, with no unresolved
Hopf-antipode step.

The output-side factor has a verified generator normal form in the source
definition, and the final composition of factor equalities into
`torusConjugationMap` is now proved as
`AffineGroupHopf.SplitReductiveDatum.baseChange_torusConjugationMap`.
`AffineGroupHopf.SplitReductiveDatum.baseChange_root_weight` discharges the
base-changed root-weight condition, so the split reductive base-change frontier
has moved to generation.

For generation, `AffineGroupHopf.toBaseChange_injective_of_faithfullyFlat`
derives coordinate injectivity from
`Module.FaithfullyFlat.tensorProduct_mk_injective`.  The theorem
`AffineGroupHopf.SplitReductiveDatum.baseChange_generated_of_closedSubgroupDescent`
shows that closed-subgroup extension/contraction is enough to transport the
original generation clause, and
`isReductive_baseChange_of_hopfIdealDescent_faithfullyFlat` sharpens the
remaining boundary to `HopfIdeal.BaseChangeDescent`.

The source-facing root-certificate edge is now packaged and checked through
`AE3RepresentedComponentRootClosure`: each chart receives an actual
`RootBigCellPrincipalCover`, and hence an actual contracted Hopf-closure
witness.  `rootCover_chartSmooth` now isolates the reusable smooth-chart
bridge used by quotient descent, and the resulting descended-group constructor
builds through that named edge.  The global corrected-AE.3 input no longer has
to wait for full nonreduced big-cell evidence when the source proceeds by
reduction first: `toINDTwoComponentDataOfReduced` and
`toINDTwoComponentDataOfReducedIdentifications` assemble the canonical common
ambient, represented reduced equality, and the named nilpotent-thickening
theorem; their equality theorems are guarded by
`AE3ContractedQuotientOverlapGate`.

The next geometric edge is full-overlap evidence where it is genuinely needed.
Its missing inputs
remain concrete normalized overlap roots, a common torus factor, principal
open covers, and subgroup identifications; they are not represented by
arbitrary smoothness, flatness, or overlap-equality predicates.
The quotient-amalgamation layer now exposes its full-overlap equality as a
transparent theorem rather than an opaque constant, so downstream restriction
maps reduce to the actual represented SGA3 equality.

## Represented global ambient effectivity (closed)

The reduced two-chart represented global closed embedding is unconditional.

`ambientChartCompatibility` follows from `coordinate_ext_apply` applied to the
two overlap composites packaged as `RingHom`s with an explicit `toFun`, together
with the already checked polynomial-level agreement.  The earlier obstruction
was a kernel deterministic timeout unfolding `restrictRightAlgHom` through
`AlgHom.comp`, not an elaboration failure; do not restate pointwise identities
against a named `AlgHom.comp` composite.

`ambientKernelMapCondition` follows from three new general results:
`ker_includeRight` (base change along a surjective base map is a quotient),
`ker_quotientScalarExtensionHom_le`, and `ker_componentToOverlapLeft`.  Together
they show a left coordinate dying on the overlap comes from `I_right`, which is
invisible on the right chart.

Consequently `QuotientIndexedCoverDescentTheorems.ofActualLocalReductive`
requires only a localized smooth cover, actual local reductivity of the two
component charts, connected component fibres, and the SGA3 amalgam
identification.  The next ready edges are therefore the source-side ones:
reduced big-cell evidence, nilpotent-thickening recovery, and the SGA3 amalgam
identification itself.

## Scoring correction (2026-08-23)

The score formula weights an edge by `downstream-unlocks`.  That factor was
being computed against the AE.3 subgraph rather than against `TargetMSpine`,
which made every local AE.3 edge look ready and high-value while the edge with
the largest true unlock — connecting the chain to the spine at all — did not
appear in the table.

An import audit settled it: `AE3RepresentedGlobalClosedEmbedding`,
`AE3QuotientIndexedGlobalAmalgamation` and `AE3RootCoverQuotientIndexedGlobal`
were imported by nothing outside themselves.  Their true
`downstream-unlocks` toward Target M was zero, so every edge scored inside that
subgraph was scored wrongly.

`RequestProject/Vasiu/TargetMAE3QuotientIndexedBridge.lean` fixes this.  From
now on, an edge's `downstream-unlocks` is counted only along import paths that
actually reach `RequestProject/Vasiu/`; an edge in a subgraph with no such path
scores zero until the connecting edge is built.
