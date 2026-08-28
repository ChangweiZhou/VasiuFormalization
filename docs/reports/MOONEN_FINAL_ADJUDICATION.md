> **STATUS ROLLBACK.**  The headline verdicts in this document are withdrawn.
> `PROJECT_STATUS.md` is authoritative.  Every Moonen-facing endpoint in this
> repository is classified **blueprint**: it specifies what must be supplied to
> prove the corresponding claim and is quantified over abstract semantic
> signatures whose meaning the caller chooses.  Read "proved", "resolved",
> "closed" or "final" below as "blueprint" unless `PROJECT_STATUS.md` says
> otherwise.  Target M (actual Shimura-theoretic instantiation) is open.

# Final Moonen adjudication

## Scope

This report distinguishes the original Va2 publication, Vasiu's corrected
later corpus, and the theorem represented by the Lean files.  The archive does
not contain Moonen's original text, so no purported verbatim quotation is used.

## Problem 5.9.4 — Vasiu Lemma 3.1.6

**Classification: proved relative to exact finite-flat quotient, quotient
reductivity, properness, fibrewise-closedness, and closure-minimality theorems.**

Problem 5.9.4 concerns the derived-centre reductivity chain:

```text
reductive closure of the derived group
+ reductive closure of the connected central torus
→ reductive closure of the full group.
```

The public entry `RequestProject.MoonenDerivedCentreCore` imports
`RequestProject.Conditional.DerivedCentreReductivity` and
`RequestProject.Verified.SplitTorusCharacterKernel`.  The verified character-
lattice result proves finiteness of the relevant character cokernel from the
full-rank condition.  `DerivedCentreGeometry.vasiu_lemma_3_1_6` then uses these
exact interfaces, in order:

1. finite-flatness of the identified diagonalizable character kernel;
2. existence of the finite central quotient;
3. reductivity of that quotient;
4. properness of the canonical map to the full closure;
5. fibrewise closed immersion;
6. the proper/fibrewise-closed criterion giving a finite closed immersion;
7. closure minimality and the common generic image, giving an isomorphism;
8. transport of reductivity across that isomorphism.

The exact source boundary is audited in
`DERIVED_CENTRE_REDUCTIVITY_SOURCE_AUDIT.md`.  The character-lattice heart is
internal; the listed SGA 3 quotient/properness/closure results are not
instantiated by a concrete group-scheme library in this archive.  Therefore the
result is a precise conditional proof, not an unconditional internal
formalization of all SGA 3 geometry.

## Claim 5.9.2 — corrected AE.3 source

**Classification: proved for the formalized corrected actual-source package,
relative to the named SGA 3 and affine-descent theorems.**

The endpoints `vasiu_corrected_AE3_reductive_closure` and
`moonen_claim_5_9_2_from_actual_corrected_source` use actual overlap groups,
the corrected semisimple and nilpotent-alignment chains, the constructed affine
equalizer diagram, and exact effectivity, smoothness, reductivity, density, and
closure-minimality interfaces.  This does not certify the original uncorrected
Va2 assertion as published.

## Claim 5.9.5 — fixed semantics and load-bearing Dynkin construction

**Classification: a fixed-semantic nonempty finite-product classical adjoint construction, relative to exact Deligne, adjoint/reflex, representation, integral-model, PEL, central-extension, and iterated quasi-product interfaces indexed by the constructed candidates.**

`HodgeCoverTheory` fixes Hodge data, adjoint and derived groups, reflex fields,
integral models, unramifiedness, hyperspecial compatibility, perfect
alternating forms, good lattices, good embeddings, and central extensions
before any output is constructed.  `GoodHodgeCoverData T A` contains proofs in
those fixed predicates and contains no fields selecting their meanings.

For products, `T.goodLattice_prod`, `T.goodEmbedding_prod`, and transport along
the quasi-product equivalence preserve those same predicates.  The earlier
custom predicate and `productGoodLattice` characterization have been removed.
The direct-sum form theorem `directSumPerfectAlternating` and the injectivity
theorem `segreEmbedding_injective` remain internal Lean results.

`ClassicalSourceRepresentationPackage` contains source representation objects
but no final cover group, cover datum, symplectic embedding, or adjoint
equivalence.  The two candidates are constructed in Lean:

- the common candidate has definitionally the central/derived product group and
  `classicalCase1ProductActionAux` embedding;
- the nontrivial-involution `A_l` candidate has definitionally the
  `Res_{F/Q} G_m × T(K_S)` group and scalar-plus-PEL action.

The exact predicates `IsCommonClassicalCase` and `IsANontrivialCase` are proved
exhaustive and disjoint.  `selectClassicalCase U.dynkinType` computes the branch
from the Dynkin type; no arbitrary case evidence selects it.  In the `A_l`
branch, the proof of the actual output `centralExtension_spec` consumes the
torus-isogeny surjectivity, finite kernel, actual PEL centralizer reductivity,
and the commutative diagram for the definitionally constructed map.  The PEL
carrier is definitionally the original carrier, so no self-equivalence is used
as no-doubling evidence.  Thus the PEL refinement and two-torus argument are
load-bearing.

This classification is still a reduction to the separately named candidate-
indexed standard theorems.  It is not a claim that Deligne's universal isogeny,
PEL reductivity, reflex-field calculations, or integral-model theorems were
proved from first principles here.

## Residual preabelian passage

**Classification: source descent and final conjunction assembled internally;
the decisive GST §8.2.4 geometry remains a reduction to four exact external
interfaces.**

The source, intermediate, and target data and the source/target normalizations
are distinct.  `source_normalization_is_integralCanonicalModel` concerns only
the source.  The former omnibus target-transfer interface has been replaced by:

1. `TargetNormalizationProEtaleOpenClosedTheorem`;
2. `TargetSmoothOfProEtaleAndSourceSmooth`;
3. `TargetExtensionPropertyOfFiniteDerivedIsogeny`;
4. `TargetICMOfExtensionSmoothReflexHyperspecial`.

The Lean theorem
`preabelian_integralCanonicalModel_from_goodCover_p_ge_5` invokes these in
sequence and proves the target conjunction.  The general Moonen-facing endpoint
constructs `GoodHodgeCoverData T D.adjointDatum` using
`goodHodgeCover_classicalAdjoint`, which recursively folds the simple classical
construction over an actual nonempty finite factorization.  The former scope is
preserved explicitly as
`preabelian_integralCanonicalModel_corrected_simpleClassical_p_ge_5`; no
arbitrary lower-level cover field enters either theorem.
The constructed cover's actual `centralExtensionMap` and
`centralExtension_spec` are used by the target normalization and extension-
property steps.

The older proposition-level theorem
`VasiuICM.Conditional.gst_section_8_2_4_residual_DnH` is a weaker logical
assembly: it concludes only pro-étale/open-closedness and target ICM from one
combined `targetFromIntermediate` implication.  The new typed theorem replaces
and strictly refines that assembly by indexing four transfer steps by actual
source, target, and constructed-cover data.  The four interfaces still encode
source theorems; consequently GST §8.2.4 target geometry is not classified as
an internal proof.

No result for `p = 2` is claimed.

## Headline dependency traces

### Problem 5.9.4

| Item | Dependency |
|---|---|
| Actual constructed source object | Character map, product of centre/derived closures, finite central quotient, canonical map to the full closure |
| Exact external theorems | Diagonalizable finite-flat kernel; finite central quotient and reductivity; properness; fibrewise closedness; finite-closed criterion; closure minimality |
| Final use | Quotient reductivity is transported across the proved canonical-map isomorphism to the full closure |

### Claim 5.9.2

| Item | Dependency |
|---|---|
| Actual constructed source object | Corrected overlap groups and finite affine equalizer/amalgam diagram |
| Exact external theorems | AUTss/maximal-torus and SGA 3 recovery; affine-group effectivity; smooth/reductive descent; closure density/minimality |
| Final use | The descended group is identified with the schematic closure and supplies the corrected Claim 5.9.2 conclusion |

### Claim 5.9.5

| Item | Dependency |
|---|---|
| Actual constructed source object | Common central/derived product candidate or nontrivial `A_l` two-torus/PEL candidate; direct-sum product carrier/form/lattice/embedding |
| Exact external theorems | Candidate-indexed Hodge/adjoint/reflex, Deligne universal isogeny, representation faithfulness/goodness, integral-model, PEL reductivity, and central-extension theorems |
| Final use | The case-specific central-extension proof and candidate-indexed properties fill fixed fields of `GoodHodgeCoverData T A` |

### Residual preabelian passage

| Item | Dependency |
|---|---|
| Actual constructed source object | Fixed-semantic classical good cover, source finite-level tower, distinct source and target normalizations |
| Exact external theorems | Density/purity and inverse-limit source descent; four typed GST target-transfer interfaces |
| Final use | Source ICM and smooth/extension facts feed the target normalization, smoothness, extension-property, and final ICM steps in sequence |

## Historical conclusion

- **Original Va2 proof as published:** not certified by this project.
- **Vasiu's corrected corpus:** represented by actual source packages and exact
  named interfaces.
- **Formalized corrected endpoints:** compile without `sorry`/`admit`; their
  source and standard-theorem boundaries remain explicit parameters.


## Final type-faithfulness audit (2026-08-03)

The Claim 5.9.5 cone now uses group-valued adjoint and derived operations.
Adjoint identifications are group isomorphisms; derived isogenies are group
homomorphisms satisfying the fixed `IsIsogeny` predicate; and reflex-field
compatibility is equality in one fixed reflex-field-object type.  The corrected
PEL carrier is definitionally the original carrier.  The nontrivial `A_l`
central-extension theorem has no arbitrary map: it applies to
`aNontrivialCentralMap` and requires its actual two-torus/PEL diagram.

Final classifications:
- Problem 5.9.4: **conditional proof relative to named SGA 3
  quotient/properness/closure theorems**.
- Claim 5.9.2: **proved for the formalized corrected AE.3 source package,
  relative to named standard interfaces**.
- Claim 5.9.5: **proved for the formalized nonempty finite-product classical adjoint
  package, relative to named Deligne, PEL, reflex-field, integral-model,
  central-extension, and iterated quasi-product interfaces**.
- Residual preabelian passage: **assembled from the general finite-product classical good Hodge
  cover and four typed GST target interfaces; target geometry remains an exact
  source boundary**.
