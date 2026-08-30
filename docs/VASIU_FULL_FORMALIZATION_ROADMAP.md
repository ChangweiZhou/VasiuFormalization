# Vasiu-Moonen Formalization Roadmap

**Revision 5.4, updated 2026-08-30.** This revision incorporates the read-only
re-scan at `dceb86d`, separates the live mathematical path from K-CERT risk
discovery, and replaces broad stage descriptions with signature-gated exits.
Audit documents are evidence, not executable instructions.

The implementation order is dependency driven. The critical path removes
live modular production assumptions in order; a bounded risk-discovery lane
tests the genuinely uncertain Va3 component geometry without counting a toy
result as theorem progress. Repository-wide renaming, release packaging, and
independent-library repair follow the mathematical milestone.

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

`M1` is never permission to create `.codex-runs/TARGET_M_COMPLETE`. That
marker is reserved for `M2-DH`, including its required dependency chain and
focused verification. M1 completion is recorded as its own project milestone.

## Target Taxonomy

| target | meaning | state |
| --- | --- | --- |
| **K-IMP** | Conditional Va3 transfer implementation from typed source clauses | complete |
| **K-CERT** | Construction of the Va3 clauses on actual source objects | open |
| **M0-T** | Translation-complete actual Shimura/model semantics with only narrow external source theorems | open |
| **M1** | First honest nondegenerate modular `A1` invocation | open |
| **M2-DH** | Certified `D_n^H`, `n >= 4`, application | not started |

Two progress counts must always be displayed together:

```text
HonestM1Witness anti-vacuity clauses: 12 / 14
Va3Lemma623SourceData fields proved at modular indices: 0 / 17
```

The first ratio is not a completion percentage. One remaining witness input
contains the whole seventeen-field source theorem, so reporting `12 / 14`
without `0 / 17` is materially misleading.

## Completion Discipline

A theorem counts only when `M1Production.lean` uses it to remove a named input
or fill a field of the final witness at the exact dependent indices.

Every active gate has a signature exit. A gate is open while its named premise
remains a caller parameter, is moved into another aggregate structure, or can
still be changed by an arbitrary boundary choice. Helper theorems and source
mathematics are necessary progress, but they do not close the gate until the
production signature consumes them.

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

## External Theorem Policy

M1 may use a narrowly stated classical source theorem without formalizing its
published proof only when that theorem already exists in a trusted imported
library or is proved in project code, and its conclusion is indexed by the
actual modular group, datum, reflex field, level, prime, and represented
scheme. An arbitrary scheme-valued function, caller-selected proposition, or
structure parameter whose field is the desired conclusion does not discharge
the theorem.

For the modular canonical model, an acceptable imported theorem must produce
the actual model together with generic-fibre or complex-quotient
identification, Hecke equivariance, special-pair reciprocity, and uniqueness
up to unique isomorphism. The modular production caller may consume that fixed
theorem; it may not choose the model or its characterizing predicate.

## Parallel K-CERT Risk Discovery

K-CERT contains the largest uncertainty, so one bounded feasibility spike is
required before committing to its full implementation. This lane measures
risk and never advances a production gate by itself.

The spike must exercise a characteristic load-bearing pattern, not merely a
generic `Scheme.pullback` toy. The repository already proves actual fppf
pullback and smoothness descent, so repeating that pattern would not measure
the hard part of `SFF`. The preferred first spike is the selected-component
surjectivity pattern underlying
`Va3SelectedSourceComponentFaithfulFlatness`: state the exact hypotheses on a
smooth source model, represented connected components, component cover, and
Hecke transitivity that force the chosen component to meet the special fibre,
then prove the resulting structure morphism surjective or identify the exact
missing source theorem. A representative affine Mumford quotient matching
the fields of `Q` is the fallback spike.

The spike is limited to two focused probe cycles. Its output is a passing
lemma, or a precise missing theorem/API statement with elaboration evidence.
It must not create `Va3Lemma623SourceData`, add a source assumption, or be
reported as one of the seventeen fields. Exact modular `SFF` remains
dependency-blocked until `E`, `C`, and `I` exist.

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
    at the exact objects in `ActualTargetMSpineInput`, while its remaining
    source input still contains all seventeen unproved
    `Va3Lemma623SourceData` fields.
11. an actual represented period coordinate, integral period lattice, and
    homothety quotient, with integral-action invariance; the homothety class
    is now descended through the exact rational Hodge quotient and transported
    to the represented full-level complex quotient by
    `StandardModularPeriodLatticeQuotient`; the period coordinate is now an
    exact equivalence with the non-real complex numbers, via an explicit
    represented conjugating matrix and exact reconstruction of all four
    matrix entries; and the exact algebraic implication that a vanishing
    lattice discriminant collapses the simple half-period branch values is
    consumed by `M1Production`.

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

Current status: the root builds, twelve of fourteen anti-vacuity clauses are
indexed, and zero of seventeen modular source fields are proved. These counts
must remain adjacent in status reporting.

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

Stage 3 is split into four gates. Rank-one lemmas are progress toward Gate 3A;
they are not themselves evidence that Gates 3A or 3B have closed.

### Gate 3A - Genuine Reductivity Of The Exact Closure

**Status: complete.** The `HEq`-fitted predicates are removed, and the
represented rank-two closure is identified with fixed `GL2/Z_(p)`.  The
specialized represented group-scheme predicate
`SourceFaithfulSplitRankOne.IsReductiveGroupSchemeOfTypeA1` requires
smoothness, connected fibres, and a complete split `A1` datum after every
field base change.  That datum contains the actual determinant-one subgroup,
closed torus and opposite-root embeddings, root/coroot and Weyl relations,
the prime principal cell, injective localization, and represented
`U^- T U^+` factorization.  It is not the legacy weighted-root-generation
predicate and its conclusion is not stored as a field.

`StandardModularReductivity.exactClosure_isReductiveGroupSchemeOfTypeA1`
proves this predicate for the exact extension-contraction closure.  The proof
uses the independently proved smoothness and connected-fibre theorems and
constructs the complete split root datum at every field-valued fibre.

Exit: a focused theorem proves genuine reductivity of the exact represented
integral closure. Flatness, smoothness, connected fibres, and pointwise
factorization do not satisfy this exit separately or jointly.

### Gate 3B - Good-Embedding Caller Elimination

**Status: complete.**

Consume Gate 3A through the actual Va3 5.8.3/Corollary 5.8.6 route at
`ModularCurveGoodLattice.context p hp`. Keep the proved standard lattice,
perfect form, integral closure identification, and numerical prime bound at
their exact indices.

`StandardModularGoodEmbedding` now constructs an actual represented closure
model whose generic embedding is proved equal to the context embedding.
`sourceFaithfulBoundary` fixes the reductive-closure clause to this represented
type-`A1` meaning while retaining the still-open good-embedding conclusion,
and Corollary 5.8.6 consumes the exact closure theorem.  The modular producer
signatures no longer take a reductivity proof.

Exit: `reductiveZariskiClosureAtP` has disappeared from
`M1Production.modularTransferData`, `modularHonestM1Witness`, and every modular
producer signature, and has not moved into `GoodEmbeddingBoundary` or another
aggregate input. Corollary 5.8.6 consumes the proved closure theorem.

### Gate 3C - Actual Modular Generic Canonical Model

**Status: in progress.** `StandardModularJLine` constructs the rational affine
`j`-line, identifies its complex points with `C`, proves compatibility with
the rational Galois action, and identifies those points with variable-change
classes of actual complex elliptic Weierstrass models.  The missing theorem is
the analytic/adelic `j`-uniformization at the exact full finite-adelic level,
together with Hecke compatibility, CM reciprocity, and the uniqueness needed
for the canonical-model interface.

Obtain the generic Shimura scheme from the actual modular group, datum, reflex
field, prime, and finite-adelic level. Its interface must include the
generic-fibre or complex-quotient comparison, Hecke equivariance, special-pair
reciprocity, and uniqueness up to unique isomorphism. The current CM and
point-set tower modules are supporting mathematics, not this scheme-level
canonical model.

The normalized full-level quotient now has its exact stabilizer theorem:
`StandardModularRationalHodgeStabilizer` identifies its rational relation with
the action of the actual represented `GL₂(ℤ)` points.  The remaining analytic
step now has an actual `PeriodPair` with periods `1` and the non-real period,
its integral period lattice, and a denominator-scaled change-of-lattice
equivalence under every represented integral matrix, consumed by
`M1Production`.  The represented Hodge domain is now exactly equivalent to
the subtype of non-real complex numbers by
`M1Production.modularHodgePeriodEquiv`.  The first actual short Weierstrass
equation attached to the represented period pair is now constructed in
`StandardModularPeriodWeierstrass`; its discriminant is exactly
`g₂ ^ 3 - 27 * g₃ ^ 2`, and its `℘`-parametrization is proved on-curve away
from the lattice.  The off-lattice repeated-root obstruction is now proved for
all three represented half-period values at the exact period pair.  In
addition, if the displayed discriminant vanishes, the exact algebraic theorem
`weierstrassP_halfPeriod_values_eq_of_delta_eq_zero` forces the first branch
value to equal the second and third.  The global converse branch-value
separation/nonvanishing theorem remains open, followed by comparison of the actual
period-lattice homothety quotient with complex elliptic Weierstrass moduli,
before descending the classical `j`-coordinate and its inverse.

For M1, the fixed theorem may be a narrowly indexed trusted classical modular
canonical-model theorem under the external theorem policy above. A general
internal construction of Deligne's canonical-model theory is not required.

Exit: changing `ModelGeometryBoundary.genericShimuraVariety` cannot change the
generic scheme used by the modular M1 path.

### Gate 3D - Arbitrary Boundary Removal

Fix the modular healthy-regular test class and its restriction compatibility.
Replace caller-selected `GoodEmbeddingBoundary` and `ModelGeometryBoundary`
values on the modular path with the exact theorems and objects from Gates
3A-3C. Likewise consume fixed formal statements of Va3 Theorem 6.5.1.1(b),
Corollary 5.8.6, and the standard `SL2 -> PGL2` central isogeny rather than
leaving them as arbitrary production parameters. Strengthen Weil restriction
to a natural equivalence only when the nonidentity case becomes a dependency.

Exit: the modular production signature has no arbitrary `E` or `B` boundary
argument and no caller-selected replacement carrying the same choices. Any
remaining source theorem is fixed, fully indexed, and satisfies the external
theorem policy.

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

Exit: the base model, cover model, normalization, pro-etale cover, ICM proofs,
and tower are produced internally from the fixed modular data. The corresponding
`baseModel`, `baseTower`, `coverModel`, normalization, pro-etale, and ICM
arguments have disappeared from the modular production caller. At least one
tower transition is proved nonisomorphic.

## Stage 5 - Modular Va3 Source Construction

Create one focused production module, provisionally
`RequestProject/Vasiu/ModularVa3SourceData.lean`, only after the upstream
objects are stable. Do not construct the aggregate source package first.
Proceed through the actual dependency graph:

1. construct `E -> C -> I -> A -> K`;
2. construct the effective descent and quotient chain `Q -> H -> R -> P`;
3. prove `hrestrict`, `N`, `SFF`, `T`, `G`, and `F` at those exact indices;
4. derive `hp2` immediately from `5 <= p`;
5. leave `V` to Stage 6, where its global comparison prerequisites are proved.

Wire each declaration into the focused producer as soon as its exact field is
available, but do not form `Va3Lemma623SourceData` until Stage 6 supplies `V`.
Reuse the existing normalization, component, descent, compact-quotient, Hecke,
and ICM-transport lemmas; a wrapper carrying an unchanged source clause is not
progress.

For the modular reflex field `Q`, the arithmetic Galois cover may legitimately
be the identity when the exact source field and prime make it so. This counts
only when all actions, quotients, and component comparisons are proved at the
actual dependent indices; it is not permission to use an arbitrary constant
model.

For the load-bearing source clauses:

- derive `SFF` from the selected component and finite-etale/Galois geometry;
- prove pro-etale EP descent `T` from the actual inverse-limit tower;
- prove `G` from the compact-level Shimura map;
- derive `F` from finiteness of every tower level;
- make effective descent `Q` consume Mumford's affine-orbit quotient theorem
  at the actual component.

Exit: exact modular declarations exist and are wired for every field except
`V`; none is justified only by naming a source paragraph. The status ledger
records each field independently rather than treating the aggregate as one
binary task.

## Stage 6 - Global Comparison And Oracle Removal

1. identify the component-induced integral model with the target
   normalization/closure at the exact compact level;
2. prove the strict-henselian connected-component comparison of Va3 6.2.3;
3. derive Va3 Remark 3.2.15 from the actual generic open-and-closed immersion
   and normalization geometry;
4. use that theorem as `V`, package the seventeen already proved declarations
   into the modular `Va3Lemma623SourceData` producer, and wire the producer
   directly into M1;
5. remove conclusion-shaped fields and the caller-supplied source package from
   the public transfer input;
6. retain `targetMSpine` only as orchestration of already proved source
   mathematics.

Exit: the public M1 theorem no longer accepts `Va3Lemma623SourceData` or an
equivalent package containing its own endpoint conclusion. The internal
producer has all seventeen fields proved at the exact modular indices.

## Stage 7 - M1 Closure

Use the internal source producer with `M1Production.modularTransferData`, prove
tower nonconstancy and transfer nontriviality, construct
`modularHonestM1Witness`, and invoke `actualTargetMSpine` without asking the
caller for the source package.

Only after focused downstream verification may M1 be marked complete. M1
completion never authorizes `.codex-runs/TARGET_M_COMPLETE`; that marker is
reserved for verified completion of M2-DH.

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

Gate 3A and Gate 3B are closed: the exact represented modular closure satisfies
the specialized complete split type-`A1` reductive-group-scheme predicate,
and `reductiveZariskiClosureAtP` has disappeared from the modular production
caller interface.

The exact next action is Gate 3C.  Construct the actual analytic/adelic
uniformization

```lean
ModularCurveShimura.ComplexShimuraPoints
    standardModularCoverFiniteAdelicLevel.subgroup
  ≃ CanonicalShimuraModel.RationalComplexPoints StandardModularJLine.jLine
```

or an equivalent factorization through complex elliptic moduli.  The full-level
strong-approximation reduction and the resulting identity-coordinate quotient
representative are now proved for the represented level.  The next focused
obligation is the actual comparison of that rational Hodge quotient with
complex elliptic moduli.  The represented Hodge domain now has the exact
non-real period coordinate `τ = (i - a) / c`; its rational Möbius covariance
is now proved for the actual represented rational conjugation action.  The
normalized rational relation is now reduced to the actual `GL₂(ℤ)` action,
and the actual period-lattice object and its denominator-scaled
change-of-lattice equality are proved.  The actual homothety quotient of these
represented period lattices and its exact integral-action invariance are now
proved, and its class is descended through the exact rational Hodge quotient
and transported to the represented full-level complex quotient.  The
  represented Hodge domain is also exactly equivalent to the non-real complex
  period coordinate by `M1Production.modularHodgePeriodEquiv`.  The comparison of
  that lattice quotient with complex elliptic Weierstrass moduli (after proving
  the nonzero discriminant of the actual represented period equation),
  classical `j`-descent, and inverse comparison remain to be proved.  The
  immediate discriminant sub-lemma is pairwise separation of the actual three
  half-period branch values; do not promote a collision implication to
  nonvanishing.
After that, prove compatibility with the actual Hecke action and standard CM
reciprocity and package the unique canonical model.  Do
not replace this theorem with an arbitrary cardinality equivalence or a
caller-selected scheme.

## Development Discipline

- Probe in `/private/tmp` first.
- Use focused source checks and named builds only when a downstream `.olean`
  genuinely needs refresh.
- Do not run or recreate the retired global audit/report subsystem.
- Do not use a long production compile for proof search.
- Prefer explicit rewriting to broad automation on large categorical terms.
- Update `TASK_STATE.md` with progress, the exact frontier, failed approaches,
  and the exact next action before each continuation cycle ends.
- After two consecutive cycles without a new passing theorem at the same
  frontier, stop repeating API probes. Implement the explicit missing
  prerequisite in a focused module, or run the bounded risk-discovery spike if
  the prerequisite's scope is still unknown.
- Consolidate repeated no-progress observations into one current
  `TASK_STATE.md` entry; do not append near-identical cycle reports.
