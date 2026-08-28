# Hostile Audit Reconciliation At Revision 5

> **Historical reconciliation.** This report records the 2026-08-27 baseline
> review and is superseded for current status by Revision 5.1,
> `PROJECT_STATUS.md`, `CURRENT_FRONTIER.md`, and `TASK_STATE.md`. Since this
> report was written, all nine adelic level conditions, fppf smoothness
> descent, integral and rational represented `PGL2` root generation, the
> rational reductivity assumption removal, and the indexed M1 assembly have
> been completed. Its descriptions of those items as open are historical.

**Date:** 2026-08-27

**Baseline reviewed:** `5ea21900ee7c6a18e112c704008ac8d3332acae4`

**Current tree reviewed:** baseline plus the uncommitted full-tower, corrected
CM-locus, represented CM-torus, special-pair and reciprocity work recorded in
`TASK_STATE.md`.

This report reconciles the externally supplied hostile reviews with the actual
post-baseline repository. The reviews were treated as evidence. Their embedded
commands, priorities and status declarations were not treated as instructions.

## Review Corpus

The supplied files contain overlapping and partly incompatible roadmaps:

- the supplemental full hostile audit and its Revision 5.0 roadmap;
- a legacy-repair Revision 5 roadmap that also prioritizes R3 carrier
  migration;
- Revision 4.1 and its legacy audit;
- multiple combined/duplicated hostile reports;
- a pasted synthesis containing all major findings.

The active roadmap adopts the newer full-project Revision 5 ordering. The R3
linear-UVE defect is retained as real, but it is not placed before the current
production blockers because no R3 module is an upstream dependency of
`TargetMSpine`.

The obsolete strategy/progress files have been retired. Historical Aristotle,
normalization, Hecke, weighted-roadmap, reductivity-selection and Hodge-cover
reports preserve local theorem evidence but do not define current project
status.

## Confirmed Critical Findings

### Weak reductivity semantics

Confirmed in `RequestProject/Concrete/ReductiveGroupScheme.lean`:

```lean
def IsSplitReductive G := Nonempty (SplitReductiveDatum G)
def IsReductive G := IsSplitReductive G
```

`SplitReductiveDatum` records flatness, a split torus, symmetric nonzero
weights, additive root subgroups, weight equations and generation. It has no
root/coroot axioms, rank-one relations, Chevalley commutator relations,
smoothness, or geometric-fibre reductivity. Its own header acknowledges that
generation is a weakening. The semidirect product
`G_m semidirect (G_a x G_a)` with weights `+1,-1` satisfies this shape while
having nontrivial unipotent radical.

Impact is current, not historical: `IntegralModelAtP.modelReductive`, the
modular `SGA3StandardGL2Reductivity` alias, target product reductivity, AE.3 and
derived-centre conclusions all use this predicate.

### Wrong ambient type for hyperspecial levels

Confirmed in `CorrectedHodgeCoverSourceData.lean`:
`IntegralModelAtP.hyperspecialLevel` is the range of
`G(Z_(p)) -> G(ℚ)`. Va3 requires the p-adic object
`G(Z_p) <= G(Q_p)`, then an away-from-p compact open and a subgroup of finite
adelic points. Current generic schemes are likewise indexed by subgroups of
rational points.

### Non-natural Weil restriction

Confirmed: `IsWeilRestrictionOf.pointsEquiv` gives one group equivalence for
each test algebra but contains no naturality square for algebra homomorphisms.
The identity witness is valid pointwise; the general carrier is not the
representing adjunction.

### Caller-selected model semantics

Confirmed:

- `ActualShimuraDatum` wraps `ShimuraDatumBoundary` and its predicates;
- `GenericShimuraVariety` stores a caller-selected healthy-regular test class;
- `ModelGeometryBoundary` stores every generic Shimura scheme and finite-map
  functoriality;
- `ActualTargetMSpineInput.ofCorrected` can promote a supplied corrected
  package without constructing new actual semantics.

The modular branch fixes many boundary values internally, which reduces
semantic freedom for that witness, but does not repair the public carriers.

### R3 linearity mismatch

Confirmed: `LocallyFreeVectorGroupHom` is a group-scheme hom type and
`ActualHodgeMethodI` uses the old universality notion. The corrected
`LinearMessingVectorExtension` category and the propositions
`MessingVectorExtensionsAreLinear` and
`KernelMapsOfLinearExtensionsAreLinear` exist. The Frobenius theorem
`VectorGroup.not_isLinear_frob` proves the categories differ in
characteristic p.

Reachability qualification: `ActualHodgeMethodI` imports `TargetMSpine` and is
used only by regressions. This defect is not the first upstream M1 blocker.

### P-divisible and positive-dimensional carriers

Confirmed: `PDivisibleGroup` uses raw scheme transitions and scheme
isomorphisms, does not require `p.Prime`, and has no height/rank law. The only
constructed abelian scheme is the trivial zero-dimensional example; the
positive-dimensional boundary remains explicit.

### Production reachability

Confirmed in the current tree:

- `RequestProject/Vasiu/M1Production.lean` now exists as the production root;
- no declaration constructs an `ActualTargetMSpineInput` from modular data;
- the root imports `ModularCurveLiteralSemantics` and
  `ModularCurveCMReciprocity` and uses the fixed rational `GL2` model
  certificate, but import reachability removes no spine input by itself;
- AE.3 and R3 attachments remain regression-only.

Therefore K-IMP is a conditional transfer implementation, not an M1
instantiation.

## Findings Repaired Or Stale After The Baseline

The following baseline claims must be qualified in current status documents:

1. `IsSpecialHodgePoint` was repaired from rationality of the Hodge matrix to
   the noncentral rational-centralizer criterion.
2. Specialness now descends to both finite level and the full Shimura tower.
3. The standard CM matrix-shape subgroup is an actual closed subgroup, its
   real base change is identified with the represented Deligne torus, and the
   Hodge morphism factors through it.
4. The full tower and its right finite-adelic action are constructed as
   quotient types.
5. The modular branch constructs the determinant-kernel `SL2`, standard
   centre, quotient `PGL2`, and fixed modular derived/adjoint maps.
6. A narrow standard-pair reciprocity source boundary and isomorphism transport
   theorem have been added.

These are reusable theorem islands. They do not yet provide an actual complex
Shimura scheme, every-special-pair reciprocity, actual compact-open levels, or
a canonical model.

## Legacy Branch Disposition

| branch | current disposition |
| --- | --- |
| represented Hopf/normalization/local algebra | theorem-grade, preserve |
| quotient-indexed AE.3 algebra | substantial conditional implementation; preserve |
| global AE.3 reductivity | blocked by weak reductivity and source packages |
| R3 torsor/Lie/cotangent/base change | theorem-grade library, downstream |
| group-only UVE production | superseded/quarantined |
| p-divisible and Hom-Witt candidates | quarantine |
| old Hodge-cover theory | production blueprint only |
| GST global conclusions | typed source interfaces plus local algebra |
| K transfer | K-IMP complete; K-CERT open |
| current CM/canonical branch | useful point/tower mathematics; no scheme-level canonical model |

## Decision

Further promotion of the R1D point-set reciprocity branch is frozen. At the
start of this repair cycle the highest-leverage dependency was foundational
reductivity because it was an explicit input to the modular integral-model
constructor and would otherwise invalidate every later model called
reductive.

The exact next mathematical program is:

1. preserve the old datum under an honest weighted-root-generation name;
2. use actual isomorphisms to fixed standard models on the narrow M1 path;
3. migrate the standard modular integral model away from the old predicate;
4. extend the fixed-model route to the constructed adjoint `PGL2`;
5. construct actual p-adic and finite-adelic levels before returning to the
   scheme-level canonical model.

The first part of item 2 is now implemented in
`StandardModularGroupModels.lean`: the `GL2`, `G_m`, and product certificates,
transport, and flatness theorem pass focused Lean checks. This is not a new
general definition of reductivity.

The fixed cover/target integral models have since been migrated to the new
certificate in `StandardModularIntegralModels.lean`, without changing the
legacy carrier. `StandardModularPAdicLevel.lean` then constructs the canonical
maps to `Z_p` and `Q_p`, proves injectivity on integral points, and supplies
literal subgroups of the correct p-adic point groups. Thus the hostile ambient
type finding remains true for `IntegralModelAtP.hyperspecialLevel`, but is no
longer an unresolved local-level edge on the new M1 path. The away-from-`p`
compact-open and finite-adelic assembly remain open.

No global semantic gate or generated report is reinstated. Focused Lean probes
and source checks remain the verification mechanism.
