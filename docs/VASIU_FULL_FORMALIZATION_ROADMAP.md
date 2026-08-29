# Vasiu-Moonen Formalization Roadmap

**Revision 5.3, updated 2026-08-29.** This revision incorporates the
read-only spine audits through `15b7da4` and a fresh production-import-graph
rescan, then records completion of the rational fppf quotient and modular
integral-carrier containment edges. Audit documents are evidence, not
executable instructions.

The implementation order is deliberately dependency driven. Finish the
already advanced adjoint-quotient fppf theorem before beginning a broad
semantic migration; then repair only the modular production carriers needed
to construct the Va3 source package. Repository-wide renaming, release
packaging, and independent-library repair follow the mathematical milestone.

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
5. fixed integral `GL2`, `GL2 x G_m`, and represented `PGL2` models, each
   carrying an actual coordinate identification, flatness proof, and rational
   generic-fibre equivalence;
6. explicit weighted-root-generation proofs for integral `GL2`, integral
   `GL2 x G_m`, integral represented `PGL2`, and rational represented `PGL2`;
7. scheme-level fppf descent of smoothness;
8. an explicit two-chart Laurent presentation of the represented quotient
   `GL2 -> PGL2`, finite-cover descent of faithful flatness, and the resulting
   `StandardAdjointQuotientFppfTheorem`;
9. a focused-built `M1Production` root;
10. `modularHonestM1Witness`, which fills twelve modular anti-vacuity clauses
   at the exact objects in `ActualTargetMSpineInput`.

The rational adjoint fppf input, rational adjoint reductivity source input `R`,
and all three integral reductivity caller inputs have been removed from the
modular constructors. `IntegralModelAtP` now records the actual flat integral
group and generic-fibre isomorphism; the modular path contains no
`modelReductive` field and no production use of the legacy
`AffineGroupHopf.IsReductive` predicate. The represented `PGL2/Z_(p)` model is
consumed through `FixedStandardIntegralModelAtP.representedPGL2`.

The exact frontier is now Stage 3: the represented modular closure has been
constructed and identified with fixed `GL2/Z_(p)`, but its genuine SGA 3
reductivity and the source-faithful connection to the good-embedding boundary
remain open. Every field-valued fibre is now explicitly identified with
standard represented `GL2` over that field, and its actual determinant kernel
`SL2/K`, opposite roots, coroot, and Weyl/coroot identity are transported into
the exact closure fibre; both weight-`±2` coroot-conjugation identities are
also proved there, as is the opposite-root Gauss decomposition on
`D(1 + uv)`; arbitrary determinant-one points on the upper-left-entry unit
locus now also have an explicit `U⁻ T U⁺` factorization at the exact closure-
fibre indices. This rank-one data and the proved flatness,
smoothness, and connectedness of the closure do not themselves prove
reductivity and must not be reported as doing so.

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

This defect must be contained on the M1 production path before a global
migration. In particular:

1. finish the fppf quotient theorem without changing the reductivity API;
2. prevent new modular source constructors from depending on the legacy
   predicate;
3. identify the exact standard `GL2`, `PGL2`, `G_m`, and product models and
   import a narrowly stated SGA 3 reductivity theorem at those objects;
4. rename and migrate the remaining weighted-root-generation API only after
   the M1 carrier no longer depends on it.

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

### Good-embedding source semantics remain external

The former `StandardModularGoodEmbeddingAtP` and
`StandardModularReductiveClosureAtP` predicates selected the intended context
by `HEq` and were true by construction. They have been removed. The modular
constructor now takes a `GoodEmbeddingBoundary`, Va3 Corollary 5.8.6 in its
universal implication form, and the reductive-Zariski-closure premise at the
exact constructed embedding and lattice. It combines that premise with the
proved perfect form and rank-two prime bound to derive good embedding.

`StandardModularZariskiClosure` now supplies the missing represented object:
the actual generic image ideal, its contracted integral closure, the proof
that both ideals are zero, and the bialgebra identification of the closure
with fixed `GL2/Z_(p)`. This still is not full formalization of Va3 5.1 or SGA
3 reductivity. The next repair must prove genuine reductivity at that exact
object and give the external boundary a source-faithful meaning; it must not
reintroduce a tag made true by reflexivity.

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

The production import graph confirms that `M1Production` reaches substantial
normalization, overlap-recovery, compact-quotient, and ICM-transport
mathematics. The defect is therefore not absence of infrastructure: it is the
absence of a theorem that assembles these results at the exact modular
indices. A toy inhabitant of `Va3Lemma623SourceData` may be useful only as an
uncommitted consistency probe; it is not a milestone and must never enter the
production path.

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

**Status: complete.**

Prove `GL2Adjoint.adjointQuotient.IsFppfSurjective` by showing its coordinate
map is faithfully flat and finitely presented. The quotient, central kernel,
dominance, and rational/integral root generation are already constructed.

Preferred proof shape:

1. isolate finite presentation of the coordinate inclusion;
2. promote the passing lower-left-entry Laurent-chart equivalence;
3. obtain the upper-right-entry chart either from the column-swap symmetry or
   by the analogous explicit normalization;
4. use the two-chart cover and
   `Module.FaithfullyFlat.of_faithfullyFlat_cover` to descend faithful
   flatness;
5. combine faithful flatness with finite presentation and package
   `StandardAdjointQuotientFppfTheorem`;
6. remove the adjoint fppf theorem input from the modular constructors.

Implemented in `GL2AdjointFppfCharts`, `GL2AdjointFppfChartV`, and
`GL2AdjointFppfSurjective`. Both principal charts are Laurent extensions,
their arbitrary base changes are faithfully flat, and
`Module.FaithfullyFlat.of_faithfullyFlat_cover` gives global faithful
flatness. Together with finite presentation this constructs the canonical
theorem now consumed internally by the modular constructors.

## Stage 2 - Production Model And Reductivity Containment

**Status: complete for the modular production-path containment objective.**

Repair the modular carrier before attempting a repository-wide terminology
migration:

1. make the fixed standard integral models, rather than a caller-selected
   `IntegralModelAtP`, the carrier used by the modular transfer constructor;
2. add the exact represented integral `PGL2` model to that fixed-model API;
3. record model identifications as actual isomorphisms at the required base;
4. remove false reductivity claims from the carrier and retain genuine
   reductivity of the actual Zariski closure as a source-faithful Stage 3
   obligation;
5. remove the legacy `modelReductive` dependency from
   `CorrectedGoodHodgeCoverSourceData` and the modular
   `CorrectedPreabelianTransferData` path.

Exit: no new M1 source field depends on the weighted-root-generation predicate
under the name `IsReductive`.

Implemented: `IntegralModelAtP` carries flatness directly;
`FixedStandardIntegralModelIdentification` records exact integral coordinate
equivalences; `FixedStandardIntegralModelAtP` packages the generic fibre; and
the exact represented `PGL2/Z_(p)` object is connected to
`standardAdjointIntegralModel`. The AE.3 attachment conclusions formerly named
"reductive" now state the flatness that their proofs actually establish.

## Stage 3 - Source-Faithful Modular Semantics

**Status: in progress.** The `HEq`-fitted modular predicates are removed,
Corollary 5.8.6 is consumed as a genuine implication, and the represented
rank-two closure is identified with fixed `GL2/Z_(p)`, and both opposite roots
factor through the actual determinant-one subgroup in every exact closure
fibre. The represented coroot and Weyl/coroot identity are also proved there
at all commutative algebra-valued points, together with both weight-`±2`
coroot-conjugation identities and the opposite-root Gauss decomposition on
`D(1 + uv)`, plus arbitrary-point `U⁻ T U⁺` factorization on the upper-left-
entry unit locus. Genuine reductivity of that exact object, its
connection to the
boundary premise, and the generic canonical model remain external.

1. Replace the stipulated good-embedding proposition by an actual
   Shimura-pair embedding, symplectic representation, standard lattice,
   perfect form, integral closure identification, and the exact Va3 5.1/5.8.6
   criterion, or by a fully indexed external theorem at those constructed
   objects.
2. Obtain the generic Shimura scheme from the actual modular group, datum,
   reflex field, prime, and finite-adelic level. Its interface must include the
   generic-fibre comparison, Hecke equivariance, special-pair reciprocity, and
   uniqueness up to unique isomorphism.
3. Fix one healthy-regular test class on this path and prove its restriction
   compatibility instead of allowing each boundary to select a class.
4. Strengthen Weil restriction to a natural equivalence when the nonidentity
   case becomes a production dependency.

The current CM and point-set tower modules are supporting mathematics, not a
scheme-level canonical model.

For M1, a narrowly indexed external theorem for the classical modular
canonical model is acceptable. A general internal construction of Deligne's
canonical-model theory or Kisin's Hodge-type existence theorem is not required.

## Stage 4 - Base/Cover Geometry And Tower

Construct:

1. the base integral canonical model;
2. the cover normalization and pro-etale map;
3. the cover ICM proof;
4. a finite-level tower with actual compact-open indices, finite-etale
   surjective transitions, quotient compatibility, inverse-limit
   identification, and at least one nonisomorphism transition.

Reuse `HeckeICM.EquivariantIntegralCanonicalModelData` and its
`finiteEtaleTowerBelow` construction together with the stronger
`FiniteEtaleTower` API. Do not add a compatibility adapter around the weak
`FiniteLevelTower` if the production field can be migrated directly.

Constant towers remain valid probes but cannot satisfy M1.

## Stage 5 - Modular Va3 Source Construction

Create one focused production module, provisionally
`RequestProject/Vasiu/ModularVa3SourceData.lean`, only after the upstream
objects are stable. Construct the seventeen fields in the order listed above.
The first active construction chain is `E -> C -> I -> A -> K -> Q`. Reuse the
existing normalization, component, descent, compact-quotient, Hecke, and
ICM-transport lemmas, but do not add a package unless it removes one source
field.

For the modular reflex field `Q`, the arithmetic Galois cover may legitimately
be the identity when the exact source field and prime make it so. This counts
only when all actions, quotients, and component comparisons are proved at the
actual dependent indices; it is not permission to use an arbitrary constant
model.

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

## Stage 6 - Global Comparison And Oracle Removal

1. identify the component-induced integral model with the target
   normalization/closure at the exact compact level;
2. prove the strict-henselian connected-component comparison of Va3 6.2.3;
3. derive Va3 Remark 3.2.15 from the actual generic open-and-closed immersion
   and normalization geometry;
4. remove conclusion-shaped fields from the public transfer input;
5. retain `targetMSpine` only as orchestration of already proved source
   mathematics.

Exit: the public M1 theorem no longer accepts `Va3Lemma623SourceData` or an
equivalent package containing its own endpoint conclusion.

## Stage 7 - M1 Closure

Use the source producer with `M1Production.modularTransferData`, prove tower
nonconstancy and transfer nontriviality, construct
`modularHonestM1Witness`, and invoke `actualTargetMSpine`.

Only after focused downstream verification may M1 be marked complete. M1
completion does not authorize `.codex-runs/TARGET_M_COMPLETE` unless the user's
definition of Target M is explicitly limited to M1 and every required
dependency is verified.

## Stage 8 - Release And Reproducibility

After M1 closes:

1. provide a curated production import root that excludes blueprint and
   quarantined libraries;
2. add license, release tag, exact toolchain instructions, and focused CI;
3. generate narrow axiom reports for the public M1 theorem;
4. archive superseded audit prose and update the module inventory;
5. run the permitted milestone-level downstream regression.

Release hygiene is required before external dissemination, but it is not a
prerequisite for proving the current mathematical edge and must not recreate
the retired global audit/report subsystem.

## Stage 9 - Post-M1 `D_n^H`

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

Formalize genuine reductivity of standard represented `GL2/K` over every
field-valued fibre of `Z_(p)`. The determinant kernel `SL2/K`, both opposite
roots, the coroot `t ↦ diag(t,t⁻¹)`, and the Weyl/coroot identity are now
proved and transported through
`StandardModularZariskiClosure.closureFibreSpecialLinear`; both weight-`±2`
coroot-conjugation identities and the opposite-root Gauss decomposition on
`D(1 + uv)` are proved there as well, and every arbitrary point on the
upper-left-entry unit locus has the explicit `U⁻ T U⁺` factorization. Next
upgrade this pointwise theorem to the coordinate-localization isomorphism and
schematically open dense big cell, then package a complete source-faithful
split rank-one reductivity criterion and apply it to the exact represented
closure, and discharge the modular
`reductiveZariskiClosureAtP` premise through a source-faithful boundary
connection. Reuse the now-proved
`goodEmbeddingAtP_of_reductiveZariskiClosure` implication; do not change its
conclusion back into an `HEq` tag. Once this exact closure theorem is closed,
move to the group/datum/level-indexed generic Shimura scheme.

## Development Discipline

- Probe in `/private/tmp` first.
- Use focused source checks and named builds only when a downstream `.olean`
  genuinely needs refresh.
- Do not run or recreate the retired global audit/report subsystem.
- Do not use a long production compile for proof search.
- Prefer explicit rewriting to broad automation on large categorical terms.
- Update `TASK_STATE.md` with progress, the exact frontier, failed approaches,
  and the exact next action before each continuation cycle ends.
