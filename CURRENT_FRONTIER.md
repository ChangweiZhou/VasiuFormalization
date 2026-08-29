# Current Frontier

**Roadmap:** Revision 5.3, updated 2026-08-29.

## Target Status

```text
K-IMP   complete (conditional implementation)
K-CERT  open
M0-T    open
M1      open
```

M1 is a nonvacuity test on the modular adjoint type `A1`; it is not the full
`D_n^H` theorem. No modular `Va3Lemma623SourceData` has been constructed, so
there is still no invocation of `actualTargetMSpine` on an honest witness.

## Closed Edges

The following are no longer frontier items:

- all nine compact-open cover/adjoint/target levels at `p`, away from `p`, and
  in the finite adeles;
- all required level-map compatibilities;
- fppf descent of smoothness through the scheme-level statement;
- fixed integral `GL2`, `GL2 x G_m`, and represented `PGL2` models;
- direct flatness and generic-fibre-isomorphism carriers for those models,
  including `FixedStandardIntegralModelAtP.representedPGL2`;
- removal of `IntegralModelAtP.modelReductive` and every production use of the
  legacy `AffineGroupHopf.IsReductive` predicate from the modular Hodge-cover
  path;
- removal of the `HEq`-fitted modular reductive-closure and good-embedding
  predicates; the production constructor now applies Va3 Corollary 5.8.6 to
  the exact constructed context and derives good embedding from perfectness,
  the prime bound, and an explicit source closure premise;
- explicit weighted-root-generation proofs for integral `GL2`, integral
  `GL2 x G_m`, integral represented `PGL2`, and rational represented `PGL2`;
- explicit Laurent presentations of both principal charts of `GL2 -> PGL2`,
  finite-cover descent of faithful flatness, and the canonical represented
  adjoint-quotient fppf theorem;
- removal of the caller-supplied adjoint fppf theorem from the modular
  constructors and M1 root;
- the caller-supplied rational adjoint reductivity input `R`;
- elaboration and focused build of `M1Production`;
- indexing of the twelve proved modular anti-vacuity clauses into
  `M1Production.modularHonestM1Witness`.

## Highest-Leverage Edge

The closest remaining mathematical defect on the modular production path is
the source meaning of the reductive-closure premise:

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

The fitted definitions no longer exist. `correctedGoodHodgeCoverSourceData`
now takes the boundary, the universal Corollary 5.8.6 implication, and this
premise at the exact modular context; `goodEmbeddingAtP` is derived from them.
What remains is to construct the represented closure of the standard modular
embedding, identify it with fixed `GL2/Z_(p)`, and state/prove genuine SGA 3
reductivity there. Flatness of that fixed carrier is available, but it is not
reductivity.

## Remaining Dependency Chain

The critical chain is:

1. replace the stipulated modular good-embedding predicate by a
   source-faithful Va3 5.1/5.8 criterion or a narrowly indexed external source
   theorem;
2. obtain an actual generic Shimura scheme indexed by the represented group,
   datum, and finite-adelic level, rather than from an unconstrained boundary
   function;
3. construct the base/cover canonical models and a nonconstant finite-etale
   tower;
4. construct the `Va3Lemma623SourceData` chain
   `E, C, I, A, K, Q, H, R, P`;
5. prove the source clauses `N, SFF, T, G, V, F` and the healthy-regular
   restriction;
6. prove nontriviality of the resulting transfer and invoke
   `modularHonestM1Witness` and `actualTargetMSpine`.

The open-and-closed conclusion in `V` is currently a source field. The public
endpoint must remain explicitly conditional until Va3 Remark 3.2.15 is proved
at the constructed objects.

## Semantic Debt

- `AffineGroupHopf.IsReductive` is still the misleading public name for flat
  weighted root generation without coroot or rank-one relations.
- `ModelGeometryBoundary.genericShimuraVariety` remains caller supplied and can
  ignore its group/datum/level indices.
- `CorrectedPreabelianTransferData.actual_content` is not an anti-triviality
  certificate; `HonestM1Witness` is the relevant gate.
- The good-embedding conclusion is now derived through Corollary 5.8.6, but
  `GoodEmbeddingBoundary` still leaves the source-faithful meaning of
  reductive Zariski closure external.

## Verification Policy

Use `/private/tmp` probes and focused source checks. Build a named module only
when a downstream import needs its fresh `.olean`. The global audit/report
subsystem remains retired.
