# Vasiu-Moonen Formalization Roadmap

**Revision 5.1, reconciled 2026-08-28.** This revision incorporates the
read-only spine audit against `4c8c0d6` plus the newer working-tree
mathematics. Audit documents are evidence, not executable instructions.

## Objective And Scope

The immediate production milestone is one honest nondegenerate modular
invocation of `actualTargetMSpine`.

That milestone, M1, is a nonvacuity test on adjoint type `A1`. It validates
that the formal transfer machinery can be inhabited by nontrivial objects. It
does **not** prove Vasiu's theorem in its advertised difficult case
`D_n^H`, `n >= 4`, and must not be described as completion of that theorem.

The post-M1 program has a separate named target:

```text
M2-DH  instantiate and certify the transfer for D_n^H, n >= 4
```

M2-DH is not started. The current architecture still takes the base Hodge-type
ICM as input and therefore does not formalize Kisin's Hodge-type existence
theorem.

## Target Taxonomy

| target | meaning | state |
| --- | --- | --- |
| **K-IMP** | Conditional Va3 transfer implementation from typed source clauses | complete |
| **K-CERT** | Construction of the Va3 clauses on actual source objects | open |
| **M0-T** | Translation-complete actual Shimura/model semantics with only narrow external source theorems | open |
| **M1** | First honest nondegenerate modular `A1` invocation | open |
| **M2-DH** | Certified `D_n^H`, `n >= 4`, application | not started |

## Completion Discipline

A theorem counts only when `M1Production.lean` uses it to remove a named input
or fill a field of the final witness at the exact dependent indices.

The following do not count as M1 progress:

- an import without a consuming declaration;
- a wrapper around an unchanged assumption;
- a proposition named after a cited theorem without its source mathematics;
- a toy or constant model;
- a generated report or administrative build artifact;
- a conclusion stored verbatim as a field and projected at the endpoint.

The retired global audit/report subsystem remains retired. Current status is
maintained in `TASK_STATE.md`, `CURRENT_FRONTIER.md`, this roadmap, and the
source ledger. Focused builds are evidence for the named module only.

## Current Verified Surface

The modular branch currently provides:

1. literal represented `GL2`, Deligne morphism, adjoint quotient, reflex field,
   toric target, derived subgroup, CM subgroup, and standard special pair;
2. actual p-adic, away-from-p, and finite-adelic level carriers;
3. compact-open proofs for cover, adjoint, and target in all three locations;
4. all cover/target/adjoint level compatibilities;
5. fixed integral `GL2`, `GL2 x G_m`, and represented `PGL2` models;
6. explicit weighted-root-generation proofs for integral `GL2`, integral
   `GL2 x G_m`, integral represented `PGL2`, and rational represented `PGL2`;
7. scheme-level fppf descent of smoothness;
8. a focused-built `M1Production` root;
9. `modularHonestM1Witness`, which fills twelve modular anti-vacuity clauses
   at the exact objects in `ActualTargetMSpineInput`.

The rational adjoint reductivity source input `R` and all three integral
reductivity caller inputs have been removed from the modular constructors.

## Confirmed Defects

### Weighted root generation is not reductivity

`SplitReductiveDatum` records flatness, a split torus, symmetric nonzero
weights, additive root subgroups, weight equations, and generation. It lacks
coroots, rank-one relations, and Chevalley commutator relations. A solvable
`G_m semidirect (G_a x G_a)` with weights `+1,-1` satisfies this shape.

Required repair:

1. preserve the existing notion under
   `WeightedRootGenerationDatum` / `HasWeightedRootGeneration`;
2. stop calling it reductivity in production statements;
3. define a source-faithful reductive-group-scheme notion, or a complete split
   root datum sufficient for the SGA 3 theorem;
4. formalize the solvable semidirect-product negative regression;
5. migrate production consumers before legacy consumers.

The explicit fixed-model proofs remain useful algebra, but they do not by
themselves repair the public predicate.

### Generic Shimura schemes are caller selected

`ModelGeometryBoundary.genericShimuraVariety` can ignore its group, datum, and
finite-adelic-level arguments. A constant point-valued assignment is not
excluded by the result type.

For M1, use a narrow actual-object-indexed external canonical-model theorem
that supplies:

- the scheme over the actual reflex field;
- a complexification isomorphism to the actual Shimura quotient;
- Hecke equivariance at the actual level;
- reciprocity on actual special pairs;
- uniqueness up to unique isomorphism.

Constructing Deligne's general canonical-model theory is out of scope for M1.
The interface and its modular specialization are required; a general internal
construction is a later project.

### Good embedding is currently stipulated

`StandardModularGoodEmbeddingAtP` selects the intended context by `HEq` and
conjoins the desired numerical/reductivity conditions. This is not a formal
translation of all hypotheses of Va3 5.1, which define a good embedding.

The modular path must either formalize those hypotheses or retain a narrow
external theorem at the fully constructed embedding and lattice. It must not
derive `VasiuCorollary586` merely by unfolding a definition chosen to match
its conclusion.

### The Va3 antecedent is the theorem

No modular producer exists for `Va3Lemma623SourceData`. The seventeen fields
must be tracked individually. In dependency order:

1. `E` - finite Galois arithmetic base and faithful action;
2. `C` - generic connected-component comparison;
3. `I` - selected integral source component;
4. `A` - source extension datum;
5. `K` - base-change compatibility;
6. `Q` - effective Galois component descent;
7. `H` - target component stabilizer;
8. `R` - compact-open categorical quotient and pro-etale realization;
9. `P` - finite-adelic map compatibility;
10. `hrestrict` - restriction of the fixed healthy-regular test class;
11. `N` - normal-flat generic clopen extension;
12. `SFF` - faithful flatness of the selected source component;
13. `T` - extension-property descent through the pro-etale cover;
14. `G` - compact-level generic open-and-closed embedding;
15. `hp2` - derived immediately from `5 <= p`;
16. `V` - Va3 Remark 3.2.15 integral open-and-closed continuation;
17. `F` - pro-finite integrality of the compact quotient.

`Q`, `SFF`, `T`, `G`, `V`, and `F` are Vasiu's own argument. They are not
permanent external imports. In particular, the endpoint currently projects
its open-immersion clause from `V`; documentation must say so plainly.

## Stage 0 - Production Truthfulness

1. Keep `M1Production.lean` focused-buildable at every mathematical
   checkpoint.
2. Keep status files synchronized with the actual declarations.
3. Describe `CorrectedPreabelianTransferData.actual_content` only as weak
   structural consequences; use `HonestM1Witness` for anti-vacuity.
4. Never claim that a source-data conclusion has been derived while it remains
   a field.

Current status: the root builds, and the twelve proved clauses are indexed.

## Stage 1 - Rational Adjoint Quotient

Prove `GL2Adjoint.adjointQuotient.IsFppfSurjective` by showing its coordinate
map is faithfully flat and finitely presented. The quotient, central kernel,
dominance, and rational/integral root generation are already constructed.

Preferred proof shape:

1. isolate finite presentation of the coordinate inclusion;
2. exhibit `GL2 -> PGL2` as the scalar-`G_m` torsor, locally trivial on an
   explicit finite affine cover;
3. derive faithful flatness and package
   `StandardAdjointQuotientFppfTheorem`;
4. remove `T` from the modular constructors.

## Stage 2 - Source-Faithful Modular Semantics

1. Replace the stipulated good-embedding proposition by the exact Va3
   criterion or a fully indexed external theorem.
2. Obtain the generic Shimura scheme from the actual modular group, datum, and
   finite-adelic level.
3. Fix the healthy-regular test class on this path.
4. Strengthen Weil restriction to a natural equivalence when the nonidentity
   case becomes a production dependency.

The current CM and point-set tower modules are supporting mathematics, not a
scheme-level canonical model.

## Stage 3 - Base/Cover Geometry And Tower

Construct:

1. the base integral canonical model;
2. the cover normalization and pro-etale map;
3. the cover ICM proof;
4. a finite-level tower with actual compact-open indices, finite-etale
   surjective transitions, quotient compatibility, inverse-limit
   identification, and at least one nonisomorphism transition.

Constant towers remain valid probes but cannot satisfy M1.

## Stage 4 - Va3 Source Certification

Construct the seventeen fields in the order listed above. The first active
construction chain is `E -> C -> I -> A -> K -> Q`. Reuse the existing
normalization, component, descent, and ICM-transport lemmas, but do not add a
new package unless it removes one source field.

For the six load-bearing source clauses:

- derive `SFF` from the selected component and finite-etale/Galois geometry;
- prove pro-etale EP descent `T` from the actual inverse-limit tower;
- prove `G` from the compact-level Shimura map;
- prove `V` as Va3 Remark 3.2.15, not as an endpoint assumption;
- derive `F` from finiteness of every tower level;
- make effective descent `Q` consume Mumford's affine-orbit quotient theorem
  at the actual component.

Exit: `Va3Lemma623SourceData` has a modular producer and no field is justified
only by naming the source paragraph.

## Stage 5 - M1 Closure

Use the source producer with `M1Production.modularTransferData`, prove tower
nonconstancy and transfer nontriviality, construct
`modularHonestM1Witness`, and invoke `actualTargetMSpine`.

Only after focused downstream verification may M1 be marked complete. M1
completion does not authorize `.codex-runs/TARGET_M_COMPLETE` unless the user's
definition of Target M is explicitly limited to M1 and every required
dependency is verified.

## Stage 6 - Post-M1 `D_n^H`

Create a separate production root for `D_n^H`, `n >= 4`. It must construct the
actual datum, Hodge cover, levels, canonical models, and Va3 source package for
that family. The modular `A1` witness may serve as a regression, not as the
proof.

## Independent Libraries

- Preserve AE.3 equalizer, Hopf, Milnor, flatness, and amalgamation
  mathematics. Resume endpoint migration only for a named source-field need.
- Preserve R3 torsor, smoothness, cotangent, Lie, and base-change mathematics.
  Migrate the group-only UVE carrier when a production dependency reaches it.
- Quarantine under-typed p-divisible and Hom-Witt carriers until they acquire
  a source-faithful production consumer.
- Treat the current adelic-level and fppf-smoothness-descent developments as
  reusable candidates for upstreaming, independently of Target M.

## Immediate Mathematical Action

Prototype the two obligations of
`GL2Adjoint.adjointQuotient.IsFppfSurjective` in `/private/tmp`. Inspect the
existing invariant-coordinate presentation before adding any production API.
Merge only after the entire theorem passes in the probe.

## Development Discipline

- Probe in `/private/tmp` first.
- Use focused source checks and named builds only when a downstream `.olean`
  genuinely needs refresh.
- Do not run or recreate the retired global audit/report subsystem.
- Do not use a long production compile for proof search.
- Prefer explicit rewriting to broad automation on large categorical terms.
- Update `TASK_STATE.md` with progress, the exact frontier, failed approaches,
  and the exact next action before each continuation cycle ends.
