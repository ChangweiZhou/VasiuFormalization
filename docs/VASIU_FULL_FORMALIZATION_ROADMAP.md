# Vasiu-Moonen Formalization Roadmap

## Controlling Checkpoint: 2026-09-24

The repair plan is the four tiers of `docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md`
§4. **Tier A** (claims match code) is complete. **Tier B** (statements satisfiable by
real data) has its corrected target and predicates; the remaining Tier B work is the
input retype of `CorrectedPreabelianTransferData` with the Va3 6.2.3 component step, and
the fine-level pro-étale clause. **Tier C**: item 5 (flatness/surjectivity of the affine
limit) is proved; item 3 (constructing the modular carrier) is the critical path and is
not started. **Tier D**: extensible pairs and the statement of Va3 3.2.3.2 a) exist; the
healthy class and purity are not started. K-CERT, M1 and Target M remain open.
`CURRENT_FRONTIER.md` lists the next actions in order.

## Historical Checkpoint: 2026-09-21

Independent rescan of `92ce58c` confirms that **K-CERT, M1 and Target M remain
open**. Conditional source-package constructors are not existence proofs.
This checkpoint and `Immediate Mathematical Action` below supersede older
frontier claims while preserving their history.

Closed supporting edge: the actual adjoint principal congruence subgroups form
an identity-neighborhood basis for every prime. The principal-to-all-level
limit theorem now proves cofinality internally; `hcof` is no longer a parameter.
Normalization lifting now has a proved uniqueness reduction and an affine
existence theorem with the prescribed generic restriction. The latter derives
integrally-closedness in the generic localization without identifying it with
the whole fraction ring or assuming the chart ring is a domain.

Still open: global normalization lifting; the independent actual modular
levels and their finite-etale tower; flatness and surjectivity of the affine
limit; the full generic identification; and the actual full-source producer
and endpoint. `AffineLevelTowerRealization` reconstructs a limit from a
pre-existing model/action/quotient system and retains `hflat` and `hsurj`.
`FullPrimeToPSourceConclusion` neither proves continuity nor carries a limit
realization. These are not completed gates.

Do not add another tower or action abstraction: `FiniteEtaleTower`,
`PrincipalLevelTower` and `extendGenericActionOfHealthyRegular` already exist.
Construct their actual source inputs. See `TASK_STATE.md` for theorem names,
verification levels and the exact remaining lift statement.

## Historical Checkpoint: Revision 5.13

**Revision 5.13, checkpoint updated 2026-09-09.** The selective Aristotle
integration preserves the canonical-model contract repairs and excludes the
archive's level-blind fixed-boundary construction. M1 and Target M remain open.
The immediate task is the actual indexed generic-model/component comparison,
not reproving the now completed fixed-scheme K0 component geometry.

The preceding revision incorporated the
consolidated hostile audit of commit `c72b2c2` and the resulting repairs. Gate
3B now carries genuine unramifiedness at the exact dependent target, Gate 3C
routes the actual based alternating module through `GSp₂ ≅ GL₂`, and the
production path now uses the compact-open prime-to-`p` level `H_p K^p(3)` with
`Nat.Coprime 3 p` and a proved all-conjugates rational torsion-freeness
certificate. Every represented special Hodge point also produces a subgroup
fixed-point witness, with fixedness proved from the commutative centralizer.
The separate `ModularCurveSpecialPointHodgeFactorization` now proves the
exact Hodge lift at every special J, and `ModularCurveHodgeNonScalar` rules
out identity/scalar-image factorizations. The actual standard cocharacter's
minimal Laurent coefficient field is proved to be Q(i), with explicit Galois
subgroup identification. The actual rational CM subgroup now has an explicit
rank-two complex split-torus bialgebra isomorphism and a positive represented
special-pair producer. The generic arithmetic-to-geometric reciprocity
convention adapter and descent of the actual cocharacter to the exact CM
torus over Q(i) are proved. `StandardModularMarkedPeriodComparison` now connects
the additive uniformization to the fixed marked level-three classifier: it
proves the full three-torsion basis and constructs a rational algebra map
with curve and both section equations. Exact marked adelic descent is next. Reflex norm,
Artin specialization, and the actual CM Galois equation remain separate later
obligations. The donor Artin closure is 328 Lean-4.33 modules and is not yet
ported; its theorem presupposes an abelian extension rather than constructing
the modular-point field or proving its Galois action. None of these supporting results removes a
modular Va3 source field. The
project now also constructs a fixed nonzero affine level-three scheme, a
smooth universal Weierstrass family, and two distinct universal
three-division sections. After contract repair, the frontier is the intrinsic
moduli comparison and exact adelic uniformization of that fixed scheme; none
of the remaining canonical-model laws are inferred from the construction
alone. Audit documents are evidence, not executable instructions.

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
Va3 source inputs eliminated from final witness interface: 0 / 17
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
    is descended through the exact rational Hodge quotient and transported to
    the represented full-level complex quotient; the global rank-two lattice
    discriminant theorem is proved; the resulting period-lattice `j`-map is a
    bijection onto `C`; and the copied FLT uniformization closure supplies an
    actual additive equivalence from the represented complex torus to its
    affine elliptic curve;
11. genuine unramified-model data in the dependent transfer carrier, filled
    internally at the exact modular target and paired with the exact
    hyperspecial integral-points equality;
12. the represented based rank-two similitude identification for the actual
    carried module, basis, and perfect alternating form, consumed by the
    good-embedding generic map;
13. the production cover, adjoint, and toric-target levels at
    `H_p K^p(3)`, including compact-openness, exact level compatibilities,
    `Nat.Coprime 3 p`, and all-conjugates rational torsion-freeness at the
    canonical-model index.

The rational adjoint fppf input, rational adjoint reductivity source input `R`,
and all three integral reductivity caller inputs have been removed from the
modular constructors. `IntegralModelAtP` now records the actual flat integral
group and generic-fibre isomorphism; the modular path contains no
`modelReductive` field and no production use of the legacy
`AffineGroupHopf.IsReductive` predicate. The represented `PGL2/Z_(p)` model is
consumed through `FixedStandardIntegralModelAtP.representedPGL2`.

The exact frontier remains Stage 3, but Gates 3B and 3C and the production
level prerequisite are closed. The represented modular closure is identified with fixed
`GL2/Z_(p)`, and the universal rank-two enveloping-lattice calculation now
constructs its generic image as an actual kernel and its integral closure as
the contraction of that kernel. Every field-valued fibre is explicitly identified with
standard represented `GL2` over that field, and its actual determinant kernel
`SL2/K`, opposite roots, coroot, and Weyl/coroot identity are transported into
the exact closure fibre; both weight-`±2` coroot-conjugation identities are
also proved there, as is the opposite-root Gauss decomposition on
`D(1 + uv)`; arbitrary determinant-one points on the upper-left-entry unit
locus now also have an explicit `U⁻ T U⁺` factorization at the exact closure-
fibre indices. The dependent carrier now consumes the genuine unramified
certificate as well as the level equality, and the actual carried form and
basis are load-bearing in the generic map. Gate 3D/3E's indexed
canonical-model theorem remains the main mathematical dependency before the
modular Va3 source producer can begin.

## Confirmed Defects

### The universal derived-isogeny carrier was malformed

The former `AbelianTypeRealization.derived` field was an arbitrary closed
subgroup, not the derived subgroup of the represented group.  Requiring a
central isogeny from modular `SL2` to every such choice could make the M1
antecedent uninhabitable.  The modular path does not consume this universal
statement: it constructs the exact target-derived image and exact maps it
needs.  The malformed carrier, theorem parameter, and production argument are
therefore removed.  A future formalization of Va3 6.5.1.1(b) must first
construct the actual derived subgroup or characterize it universally.

### Flat integral models are not unramified certificates

`IntegralModelAtP` by itself supplies only an actual flat represented model and
an actual generic-fibre isomorphism. It does not imply smoothness, connected
reductive geometric fibres, unramifiedness, or hyperspeciality. This defect is
now repaired on the modular M1 path: the fixed `GL2`, represented `PGL2`, and
`GL2 x G_m` models have narrowly indexed geometric-reductivity and
unramifiedness theorems, and the dependent target carrier stores and consumes
that honest certificate together with the exact integral-points equality. The
logical warning remains binding for any future generic model.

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

Stage 3 is split into six gates.  The exact closure construction and complete
rank-one presentation are real prerequisites, but they do not independently
prove reductivity, unramifiedness, hyperspeciality, or good embedding.

### Gate 3A - Complete Split `A1` Presentation

**Status: complete as a presentation theorem, not as reductivity.**  The exact
extension-contraction closure is identified with fixed `GL2/Z_(p)`.  The
predicate `SourceFaithfulSplitRankOne.HasCompleteSplitA1Presentation` records
smoothness, connected fibres, and a complete split `A1` datum after every
field base change.  Its determinant-one subgroup, torus, opposite roots,
root/coroot and Weyl relations, principal cell, localization theorem, and
`U^- T U^+` factorization are all constructed at the represented object.

`StandardModularReductivity.exactClosure_hasCompleteSplitA1Presentation`
proves precisely this predicate.  The former reductivity name has been
removed because no independent SGA 3 bridge theorem is yet formalized.

Exit: the explicit presentation theorem passes at the exact closure.  This
gate is a prerequisite and does not remove a reductivity source premise.

### Gate 3B - Genuine Reductivity, Unramifiedness, And Hyperspeciality

**Status: complete at the exact dependent production objects.**

Prove a genuine, narrowly indexed theorem for each exact standard integral
model used by production:

1. `GL2/Z_(p)` for the cover and represented closure;
2. represented `PGL2/Z_(p)` for the adjoint;
3. `(GL2 x G_m)/Z_(p)` for the target.

Each theorem must provide smoothness and connected reductive geometric fibres,
the existing generic-fibre identification, unramifiedness at `p`, and equality
of the named subgroup of `G(Q_p)` with the integral points of the corresponding
`Z_p`-model.  The final clause is what certifies hyperspeciality.  Flatness,
the legacy weighted-root predicate, or the complete `A1` presentation without
an honest reductivity bridge does not close this gate.

The exact integral represented `GL2 -> PGL2` quotient is now fppf-surjective,
its represented `PGL2` model is smooth with connected reductive geometric
fibres, and the corresponding exact theorems are proved for the modular
`GL2` closure and `GL2 x G_m` target.  The unramified certificates combine
these smooth affine models, their honest geometric-fibre reductivity, and
their actual generic-fibre isomorphisms.  The cover and target named levels
are definitionally their model integral points.  For the independently
defined adjoint matrix-integrality subgroup,
`StandardModularPGL2Hyperspecial.standardModularAdjointPAdicLevel_is_exact_integral_points`
proves the nontrivial equality with the exact represented `PGL2(Z_p)` level by
closed-subgroup factorization through the integral schematic-image ideal.

The exact target theorem
`StandardModularUnramifiedHyperspecial.exactTarget_isUnramifiedAtP` is proved
and exposed in `M1Production`. `CorrectedPreabelianTransferData` now stores the
dependent field `targetIntegralModel_isUnramifiedAtP`, whose predicate requires
smoothness, connected reductive geometric fibres, and the actual generic-fibre
comparison. `ModularCurveLiteralSemantics.correctedPreabelianTransferData`
fills it internally from the fixed target theorem. It is not a caller argument.

Exit satisfied: production consumes genuine unramified-model and hyperspecial-level
certificates for all three groups at the dependent objects, and no field or
comment infers them merely from `IntegralModelAtP` or from equality with
integral points.

### Gate 3C - Fixed Good-Embedding Semantics

**Status: complete, including the based rank-two semantic hardening.**

Replace the arbitrary modular `GoodEmbeddingBoundary` by the fixed actual
closure and embedding propositions.  State Va3 Corollary 5.8.6 at those exact
propositions and at `ModularCurveGoodLattice.context p hp`; then consume the
Gate 3B reductivity theorem together with the proved perfect lattice and prime
bound.

In the same exact-object layer, replace `ModularCurveLiteralSemantics.MapsDatum`
uses of `HEq` as identity tags by typed compatibility with the actual Hodge
morphisms for the cover, adjoint, and target maps.  An `HEq` witness naming the
intended morphism is not Shimura-datum functoriality.

Exit: `reductiveZariskiClosureAtP`, arbitrary `E`, and caller-supplied
`corollary586` have all disappeared from `M1Production`, without moving into a
new aggregate input.  Gate 3B remains closed independently of this boundary
translation; Gate 3C is what removes the still-live caller parameters.

Closure evidence: `StandardModularGoodEmbedding.rankTwoBoundary` now consumes
`Va3RankTwoGoodEmbedding.IsGoodEmbedding` directly. Its `EnvelopingDatum`
carries each actual faithfully flat integral base, actual free rank-two
module, basis, perfect alternating form, localization at `p`, and generic-
fibre coordinate identification. For each such datum,
`RankTwoRealization.genericMap` is the actual scalar-extended represented
embedding, `genericImageIdeal` is its kernel, and `closureIdeal` is the
contraction of that kernel along the integral coordinate map. The standard
modular generic embedding is an isomorphism, so the kernel is bottom; faithful
flatness and integrality make the coordinate map injective, so its contraction
is bottom; hence the closure is full represented `GL2/R`, with proved
flatness and reductive geometric fibres.

The former represented-image definition built from the identity morphism and
its aggregate `RankTwoSection51RepresentedCertificate` have been removed;
they no longer stand in for the actual stabilizer image. The fixed Corollary
5.8.6 route remains indexed by the exact modular context, and
`M1Production.modularTransferData` and `modularHonestM1Witness` expose none of
the three retired caller inputs.
`ModularCurveToricTargetHodgeCompatibility` identifies the real base change of
the toric target and proves the actual cover and adjoint Hodge squares; the
literal `MapsDatum` relation now consumes those typed diagrams and contains no
`HEq` map tags.

Source-faithfulness closure is therefore the actual kernel-contraction theorem
above, not a chosen identity image. The empty invariant tensor family is used
explicitly: in symplectic rank two its enveloping condition is exactly the
perfect alternating form, while quantification over arbitrary generic
coordinate automorphisms is stronger than restricting to basis changes.

Hardening exit satisfied: `BasedRankTwoSimilitude.coordinateEquiv` is the
represented, basis-dependent identification `GSp(M, form) ≅ GL₂/R` for the
actual `D.M`, `D.basis`, and perfect alternating `D.form`.
`Va3RankTwoGoodEmbedding.RankTwoRealization.genericMap` is routed through that
equivalence before the generic-fibre coordinate identification, so all three
carried fields are visibly load-bearing in the kernel-contraction calculation.

### Gate 3D - Canonical-Model Interface Hardening

**Status: interface open; exact fine-level prerequisite complete.**

Before promoting the `j`-line, replace the bare set equivalence in
`ComplexUniformization` by an exact modular interface indexed by `(G,X,K,E)`.
It must carry the actual rational scheme, algebraic complex uniformization,
Galois equivariance, Hecke correspondences across varying levels,
reciprocity for every relevant special pair, uniqueness up to unique
isomorphism, and one fixed source-faithful healthy-regular test class.  A
single `Q(i)` CM point is supporting evidence, not the reciprocity exit.

The interface must cover the cover, adjoint, and toric-target data and their
finite maps.  `ModelGeometryBoundary.genericShimuraVariety` may not choose a
different test class or ignore the supplied group, datum, and level.

Exit: the exact external theorem boundary is strong enough to rule out an
arbitrary same-cardinality scheme or a weakened smooth-only test class.

Current prerequisite evidence: `ModularCurveHeckeCorrespondence` constructs
the actual level projections and the finite-adelic right-translation
equivalence `Sh_K(C) ≃ Sh_{r⁻¹Kr}(C)`, with compatibility with the full
Shimura tower.  `ModularCurveHeckeSpecialPoints` proves that level projection
and right translation preserve and reflect the represented special locus.
These are the intrinsic quotient-side Hecke operations required by the
interface; they do not yet supply algebraic Hecke correspondences on a
rational scheme or reciprocity for every special pair.

The current tree constructs `K^p(N)` for indices carrying both `N >= 3` and
`Nat.Coprime N p`, assembles it with the fixed hyperspecial component, and uses
that exact level for the cover, adjoint, target, transfer, and
`StandardModularCanonicalModel.principalComplexIndex`. For `N = 3`,
`StandardModularPrimeToPLevelNeatness` proves the precise all-conjugates
arithmetic freeness statement: every rational finite-order element lying in
any finite-adelic conjugate of `H_p K^p(3)` is trivial. The theorem is exposed
at the canonical-model index by
`principalComplexIndex_level_isConjugateRationallyTorsionFree`. This is the
smallness certificate needed on the current path; it is not mislabeled as the
stronger eigenvalue-group definition of adelic neatness. For every represented
special Hodge point it constructs the special quadratic field, its represented
Hopf-ideal centralizer and real torus, the identification of the rational
commutant with the two-dimensional algebra spanned by `1` and the Hodge
matrix, and an equivalence between quadratic-field units and rational
centralizer points. The special-point chain further identifies the real
commutant with `C`, identifies its real torus points with `C^×`, constructs the
CM embedding into `C`, and compares the standard `Q(i)` point with the
existing shape torus. The counit and comultiplication laws for
`hodgeUniversalAmbientPullback` now pass as equalities of the actual
coordinate-algebra maps, and `hodgeUniversalHom J` consumes them in an
`AffineGroupHopf.Hom DeligneTorus.affineGroup DeligneTorus.ambientGroup` for
every represented Hodge domain `J`.  Thus the arbitrary-special-point
Deligne-torus-to-direct-real-`GL₂` morphism is no longer only a point-map
calculation. The modular centralizer fixed-point construction
packages every represented special Hodge point at
`principalComplexIndex`: the embedding is the
actual closed centralizer inclusion, its point maps are injective over every
commutative algebra, and rational torus points fix the Hodge point because
both scalar-extended points lie in the same commutative centralizer. This
proves a fixed-point lemma only. It does not establish a source-faithful
special pair, remove a reciprocity premise, or construct a canonical scheme.
The new
`HeckeCompatibleModelTower` takes its model, uniformization, and Hecke maps as
fields; it is an interface prerequisite and does not close this gate.

`StandardModularFineLevelThreeScheme` constructs a fixed rational affine
scheme from `Q[B,C]/(B^3-(B+C)^3)`, localized at
`C * a3 * (a1^3-27*a3)`.  Its universal Weierstrass family has invertible
discriminant, and its two universal sections induce an isomorphism
`(Z/3Z)^2_S -> E[3]` stable under arbitrary base change.  The normalization,
classifying-map, and rigidity theorems give a natural isomorphism
`moduliFunctorNatIso` between the project-defined marked level-three functor on
commutative `Q`-algebras and this scheme's functor of points; Zariski and
faithfully-flat descent are also proved.  This closes the affine marked-moduli
representation subproblem, but not its identification with the exact Shimura
moduli problem or any canonical-model law.

### Gate 3E - Actual Modular Generic Canonical Models

**Status: affine marked fine-moduli representation complete; exact Shimura
comparison and canonical-model theorem are the active frontier.**
`StandardModularJLine` constructs the rational affine
`j`-line, identifies its complex points with `C`, proves compatibility with
the rational Galois action, and identifies those points with variable-change
classes of actual complex elliptic Weierstrass models.  The full-level
analytic/adelic `j`-uniformization remains useful as a coarse canonical-model
test, but it is not the bottom object of the production finite-etale tower.

The fibrewise and group-scheme basis prerequisites are complete, as is the
natural functor-of-points representation of the project-defined
`MarkedLevelThree` quotient.  Next identify that exact marked functor with the
full-level-three elliptic-curve moduli problem used by the certified
prime-to-`p` index, and identify its complex points with the exact represented
adelic quotient at `principalComplexIndex`. The resulting fixed model must
carry algebraic Hecke equivariance, special-pair reciprocity, and uniqueness up
to unique isomorphism. The current CM and point-set tower modules are
supporting mathematics, not this scheme-level canonical model.

The normalized full-level quotient has its exact stabilizer theorem:
`StandardModularRationalHodgeStabilizer` identifies its rational relation with
the action of the actual represented `GL₂(ℤ)` points.  Its period coordinate,
integral lattice, and denominator-scaled change-of-lattice equivalence are
proved.  `StandardModularLatticeDiscriminant.lattice_delta_ne_zero` closes the
global rank-two discriminant theorem; `StandardModularPeriodJInvariant`,
`StandardModularLatticeJRigidity`, and `LatticeJSurjectivity` identify period
lattices up to homothety with complex elliptic Weierstrass moduli and prove the
`j`-coordinate bijective.  The standalone FLT closure is consumed by
`StandardModularPeriodUniformization.torusAddEquivCurve`, while
`StandardModularTauTorsionModularForm` reconciles the `(tau,1)` versus
`(1,tau)` ordering and transfers the torsion modular-form theorem.  The
remaining analytic task is therefore the marked level-three identification
with the exact represented adelic quotient, including the Weil-pairing and
component convention, not coarse discriminant or `j`-surjectivity.

The production-level prerequisite is complete. The chosen index is `N = 3`
for `p >= 5`; it carries `Nat.Coprime 3 p`, the direct `K^p(3)` subgroup, the
assembled `H_p K^p(3)` subgroup, compact-openness, cover/adjoint/target
compatibilities, direct and all-conjugates rational torsion-freeness, and exact
consumption by `M1Production.modularTransferData` and
`principalComplexIndex`. The cover's explicit scheme, universal family, and
affine marked-moduli representation are fixed as above. The next work is the
exact Shimura-moduli and complex-quotient comparison, followed by the adjoint
and toric-target generic models and their finite maps at these exact indices. The
coarse full-level `j`-line remains auxiliary because fine-level maps to it
ramify at the elliptic orbifold points. A stack-based full-level route is out
of scope unless the roadmap is explicitly revised again.

For M1, the fixed theorem may be a narrowly indexed trusted classical modular
canonical-model theorem under the external theorem policy above. A general
internal construction of Deligne's canonical-model theory is not required,
but reciprocity must range over every relevant special pair, not only the
standard `Q(i)` point.

Exit: changing `ModelGeometryBoundary.genericShimuraVariety` cannot change the
generic scheme used by the modular M1 path.

### Gate 3F - Arbitrary Boundary Removal

Fix the modular healthy-regular test class and its restriction compatibility.
Replace caller-selected `GoodEmbeddingBoundary` and `ModelGeometryBoundary`
values on the modular path with the exact theorems and objects from Gates
3A-3E. Consume Corollary 5.8.6 and the standard `SL2 -> PGL2` central isogeny
at their exact objects rather than leaving them as arbitrary production
parameters.  Va3 Theorem 6.5.1.1(b) is not a modular production input and must
not be reintroduced until actual derived subgroups are constructed.
Strengthen Weil restriction only when the nonidentity case becomes a
dependency.

Exit: the modular production signature has no arbitrary `E` or `B` boundary
argument and no caller-selected replacement carrying the same choices. Any
remaining source theorem is fixed, fully indexed, and satisfies the external
theorem policy.

## Stage 4 - Base/Cover Geometry And Tower

Construct:

1. the base integral canonical model at the certified level
   `H_p K^p(3)`, with `Nat.Coprime 3 p` and proved all-conjugates rational
   torsion-freeness;
2. the cover normalization and pro-etale map;
3. the cover ICM proof;
4. a finite-level tower with actual compact-open indices, finite-etale
   surjective transitions, quotient compatibility, inverse-limit
   identification, and at least one nonisomorphism transition.

Reuse `HeckeICM.EquivariantIntegralCanonicalModelData` and its
`finiteEtaleTowerBelow` construction together with the stronger
`FiniteEtaleTower` API. Do not add a compatibility adapter around the weak
`FiniteLevelTower` if the production field can be migrated directly.

The coarse full-level `j`-line is auxiliary.  Fine-level maps to it are not
finite etale at the elliptic orbifold points, so it cannot serve as the bottom
scheme of this production tower.  Production must migrate away from the weak
`FiniteLevelTower` carrier, whose index type and transition maps are not tied
to actual compact-open inclusions.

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

The 2026-09-21 repair closes principal-level cofinality, not the modular
producer. Do not repeat the cofinality reduction or create another level-only
tower type.

Next prove the existence premise `hex` of
`GenericDominance.normalizationLiftsHealthyRegular_of_extends` from actual
normal, flat healthy-regular test schemes. For `v : Y -> D.model` and its
compatible generic lift `u`, construct `w : Y -> D.normalization` over the
arithmetic base such that `w >> D.nu = v` and `genericFibreMap w _ = u`.

1. Refine the inverse images of affine ambient opens by affine test charts.
   Derive their integrally closed sections and identify their generic rings
   as localizations at non-zero-divisors. Do not assume the whole test scheme
   is integral or replace its generic ring by a fraction field.
2. Apply the proved `exists_specChartLift_localization` and transport through
   the actual `SchemeNormalization.affineNormalizationIso` comparison.
3. Prove agreement on overlaps using generic density and separatedness of
   the normalization morphism; glue the maps and prove both required
   equations. Then the proved uniqueness theorem supplies the full lifting
   clause. A new caller hypothesis asserting local lifts does not close it.

Subsequent independent obligations are the actual modular level producer and
faithfully flat affine-limit theorem, followed by generic identification, EP,
action/continuity and a full-source endpoint. Reuse the existing independent
tower and healthy-regular action APIs. Do not treat the reconstruction theorem
or the uninhabited full-source structure as supplying these objects.

## Historical Mathematical Action: 2026-09-09

The 2026-09-09 Aristotle integration adds componentwise geometric
connectedness over Va3's actual K0, the integral level-three model with
smoothness, surjectivity and generic-fibre comparison, the relative cover
normalization, and supporting SL2/CM arithmetic. See
`docs/ARISTOTLE_INTEGRATION_20260909.md` for scope and verification.

The current `modularTransferData` constructs five previously supplied cover
normalization arguments. It still takes B, the base model and its ICM proof,
baseTower, cover pro-etaleness and cover ICM. `modularHonestM1Witness` still
takes the full sourceData, tower_nonconstant and transfer_nontrivial.
Counts remain **12/14** and **0/17 eliminated from the final witness
interface**. An optional source producer supplies E, hrestrict and hp2 but
still takes fourteen fields. This is not an unconditional source package.

The component contract now distinguishes the reflex-generated E from K0.
The actual fixed level-three components are geometrically connected over K0.
The remaining E-level comparison, whole-component base-change isomorphism,
and identification with B's exact generic objects are not thereby proved.
The conditional C constructor still assumes original-base geometric
connectedness and an isomorphism of the generic comparison. Do not infer these
from the K0 result. The level-blind fixed-boundary shortcut in the archive
was excluded, so B has not been eliminated.

**Next action:** construct the source-exact comparison on the actual
indexed target and cover generic schemes using the proved K0 component
geometry. Do not assign one scheme at all levels to force functoriality to
be an isomorphism. Do not count the optional three-field source producer as
an inhabited C, a nontrivial transfer, or an honest M1 invocation.

Execute these dependencies in order:

1. Reuse the completed `StandardModularMarkedPeriodComparison` bridge.
   `periodThreeTorsionEquiv` constructs `(ZMod 3 × ZMod 3) ≃+ E_J(ℂ)[3]`
   from the stored ordered periods. `markedPeriodClassifyingMap` constructs
   `CoordinateRing →ₐ[ℚ] ℂ`; `markedPeriodClassifyingMap_spec` proves the
   variable-change curve equation and both ordered section equations. No CM
   assumption or classifying-map oracle is used. This closes the bounded
   point-construction ticket, not the canonical-model gate.
2. Reuse `StandardModularResidualPeriodMarking`: the map now accepts every
   residual basis in `GL₂(ZMod 3)`, with curve and both section equations.
   The column-vector action, composition, and integer-lift formula are proved.
   The actual Hodge change of periods transforms `(m,n)` to `(dm-bn,an-cm)`;
   `integral_thirdPeriodArgument` and `integral_thirdPeriodPoint` prove this
   scaling formula. `StandardModularPeriodCovariance` now proves the actual
   variable-change compatibility: `exists_integralPeriodVariableChange` uses
   one variable change for the curve and every affine three-torsion point,
   hence both ordered marked points. `StandardModularPeriodClassifierEquivariance`
   now proves `residualPeriodClassifyingMap_integral`: equality of the actual
   algebra maps at `(z.J,g)` and `(J,reduce(adj(z))*g)`, using marked uniqueness.
   `StandardModularPrincipalLevelEquality` now identifies the assembled
   subgroup with the full integral principal subgroup at every production
   level index, using coprimality at p. `StandardModularIntegralResidueThree`
   now constructs surjective scalar reduction on the actual integral
   completion product, proves kernel `(3)`, and identifies vanishing with
   `finiteAdeleIntegralMultiple 3`. `StandardModularIntegralMatrixResidueThree`
   now constructs reduction on the actual integral matrix and represented
   point subgroups, and proves its kernel is the exact assembled production
   level-three subgroup for p ≥ 5. The locally copied and adapted
   `External/FLT/IntegerMatrixLifting` now proves integer SL2 lifting and GL2
   lifting modulo three. These construct actual preimages in the integral
   represented subgroup: `integralPointModThree_surjective` is proved, and
   `integralPointLevelThreeQuotientEquiv` identifies the exact production
   integral quotient with GL2(ZMod 3), with its map on representatives.
   Reduction compatibility for integer transition matrices is now proved.
   `StandardModularPeriodFactorizationIndependence` proves independence of
   the actual marked classifying algebra maps from rational-times-integral
   factorization. It handles the adjugate determinant sign through the central
   involution and consumes an actual integral transition matrix from the
   rational/integral intersection theorem.
   `StandardModularAdelicPeriodComparison` now constructs the adelic marked
   map, proves rational-left and principal-level-right invariance, and
   descends it through the existing Shimura double quotient.
   `modularPrincipalThreePeriodClassifyingMap` specializes this map to the
   exact assembled production subgroup for p >= 5. The map retains the
   finite-adelic marking. `StandardModularPeriodMarkingRecovery` recovers
   residual matrices from independent three-torsion points and transports
   exact order three under variable change. `StandardModularMarkedPeriodSurjectivity`
   reconstructs a period model of each universal marked fibre and proves
   residual classifier surjectivity by marked uniqueness.
   `StandardModularAdelicPeriodSection` lifts this reconstruction to the
   exact production quotient, proving surjectivity and a right-inverse law.
   `StandardModularPeriodVariableChangeRigidity` now recovers the integral
   matrix while retaining the actual scalar and torsion-point formula.
   `StandardModularResidualMarkedRigidity` identifies the simultaneous
   integral transition from both marked sections, including determinant -1.
   `StandardModularAdelicPeriodEquivalence` proves injectivity using the
   exact principal reduction kernel and the remaining round trip.
   `modularPrincipalThreePeriodEquiv` is the resulting equivalence of the
   constructed maps at the exact production subgroup. The point-valued
   marked comparison is closed; the canonical-model gate is not.
   Next prove the remaining geometric/family and level compatibilities
   for these maps.
   The local Deuring normalization now works over arbitrary commutative
   Q-algebras in `StandardModularFineLevelThreeRingNormalization`, with the
   actual coordinate-ring map, curve equality, and two section equations.
   Its hypotheses are the displayed curve and division-polynomial equations
   and unit smoothness/abscissa factors. Normalization and tangent denominator
   units are derived, not additional assumptions. Next derive these chart
   hypotheses from intrinsic full-level-three elliptic families and prove
   compatibility on overlaps; the local result alone is not representability.
   Preserve the proved CM constructions, but do not make general CM arithmetic
   a prerequisite for this complex-point bridge. Before an Artin port, identify
   its exact finite extension, abelianity proof, stabilizer, and consumer.
   Reflex norm plus Artin map does not prove the actual CM Galois equation.
   The split standard-CM norm calculation is now proved in
   `ModularCurveCMReflexNormSplitCalculation`: the two conjugate evaluations
   of the actual descended cocharacter multiply to the existing universal
   CM-torus matrix, with equality on the full rational GL2 coordinate algebra.
   `ModularCurveCMRestrictionOfScalars` now proves the actual
   restriction-of-scalars identification: `(K tensor[Q] A)^units` is naturally
   isomorphic to the fixed rational CM torus's A-points. The quadratic-field
   identification, scalar extension, matrix-unit image, and naturality are
   proved for arbitrary commutative Q-algebras. `ModularCurveCMReflexNorm`
   now proves the equality with the two actual conjugate-cocharacter
   evaluations and existence/uniqueness of its rational represented morphism.
   Uniqueness uses the scalar-extended universal point and injectivity of
   Q -> C scalar extension. This closes the standard-CM reflex-norm
   characterization under the proved restriction-of-scalars identification.
   `ModularCurveCMReflexNormQuotient` now proves that diagonal K-units have
   exactly the existing principal rational-torus image, and constructs the
   surjective norm map modulo principal elements into the fixed reciprocity
   quotient. Next identify the tensor source with actual finite ideles,
   preserving topology and diagonal maps, then prove Artin well-definedness.
   `ModularCurveCMGaussianArithmetic` now proves the actual K is the fraction
   field of GaussianInt and GaussianInt is its full ring of integers, with
   the actual embeddings preserved. `ModularCurveCMGaussianCompletion` now
   proves the continuous completion embeddings, ramification valuation formula,
   preservation/reflection of integrality, and local tensor diagonal formula.
   Next prove local completion base change K tensor[Q] Q_p = product of K_w
   for Gaussian primes w above p. Finite-product density is now proved in
   `ModularCurveCMGaussianWeakApproximation` by integral approximation,
   Chinese remainder, and a common nonzero denominator, at the actual finite
   primes-over index. Next prove surjectivity by finite-dimensional closedness
   of the tensor image containing that diagonal, then the local dimension sum.
   Use the donor
   finite-adele theorem only after its missing pinned-version prerequisites
   are proved. The principal-element theorem does not identify the full
   Artin kernel. CM Galois reciprocity remains open; none of these source
   calculations alone closes the canonical-model gate.
   A correct unfilled arithmetic specification is allowed; a supplied
   certificate is not a construction. Consult `docs/FLT_REUSE_LEDGER.md`
   before intrinsic-family or connectedness work. Prove that the fixed object
   `StandardModularFineLevelThreeScheme.scheme`, with its universal elliptic
   curve and two sections, represents the exact full-level-three moduli
   problem at
   `StandardModularCanonicalModel.principalComplexIndex p hp (three ...)`.
   The fibrewise exact-order and basis prerequisite is complete: the fixed
   level homomorphism is injective and surjective onto the actual subgroup
   annihilated by three, and the period curve is now explicitly marked.
   Neither result identifies the intrinsic geometric kernel. Prove the exact universal-property
   characterization of this fixed scheme, then the algebraic complex
   uniformization by the exact represented adelic quotient, Hecke
   equivariance, reciprocity for every
   genuine represented special pair, and uniqueness up to unique
   isomorphism. A narrowly indexed trusted classical theorem may supply these
   characterization conclusions under the external-theorem policy, but it
   must identify this fixed object rather than select an arbitrary scheme.
3. Construct the corresponding adjoint and toric-target generic models and
   the finite maps between them at the exact fine levels already consumed by
   `M1Production`.
4. Replace the modular uses of
   `ModelGeometryBoundary.genericShimuraVariety` with those fixed objects and
   verify that changing the arbitrary boundary can no longer alter the M1
   generic schemes.
5. Continue to Stage 4: construct the base integral model, cover
   normalization, pro-etale map, cover ICM theorem, and nonconstant finite-etale
   tower at the same certified levels.

Stop rather than count progress if a cycle supplies these conclusions as new
caller-selected structure fields, substitutes direct rational
torsion-freeness for the proved all-conjugates condition, uses full `K(N)`
without `Nat.Coprime N p`, builds a canonical model at a level not consumed by
`modularTransferData`, or reports `12/14` without `0/17`. The malformed
universal Va3 6.5.1.1(b) input remains removed. Full-level period,
Weierstrass, and `j`-line results are auxiliary until the corrected production
level is installed.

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
