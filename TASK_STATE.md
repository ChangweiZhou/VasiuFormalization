# Persistent Task State

**Updated:** 2026-08-28

**Authoritative roadmap:** Revision 5.1.

Read `CURRENT_FRONTIER.md` for the short dependency inventory. The archived
pre-Revision-5 history is in
`docs/archive/TASK_STATE_PRE_REV5_2026-08-27.md`.

## Target Status

```text
K-IMP   complete (conditional Va3 transfer implementation)
K-CERT  open
M0-T    open
M1      open
```

Target M is not complete. Do not create `.codex-runs/TARGET_M_COMPLETE`.
M1 is the first nondegenerate modular `A1` invocation test. It does not by
itself formalize Vasiu's `D_n^H`, `n >= 4`, result.

## Mathematical Progress In The Current Worktree

The stale adelic and smoothness blockers identified by the 2026-08-28 audit
are closed:

- all nine cover/adjoint/target levels at `Q_p`, away from `p`, and in the
  finite adeles are actual `IsCompactOpen` subgroups;
- the three target-to-cover/adjoint level compatibilities are constructed;
- faithfully flat descent of smoothness is proved through the scheme-level
  fppf statement and consumed by the transfer path;
- `M1Production.lean` source-checks and has a fresh focused `.olean` build.

The fixed modular reductivity path also advanced beyond the audit baseline:

- `GL2SplitReductive.lean` constructs the full weighted root-generation datum
  for `GL2` over an arbitrary domain;
- `GL2TimesGmSplitReductive.lean` constructs it for `GL2 x G_m`;
- `StandardModularPGL2SplitReductive.lean` constructs the rank-one torus,
  opposite roots, ratio-character descent, and closed-subgroup generation for
  the integral represented `PGL2/Z_(p)` model;
- `GL2AdjointSplitReductive.lean` proves the corresponding rational represented
  `PGL2` theorem directly;
- `ModularCurveLiteralSemantics` no longer accepts rational, cover-integral,
  target-integral, or adjoint-integral reductivity assumptions. The old
  `SGA3AdjointQuotientReductivity` input `R` has been removed from every modular
constructor.

The rational adjoint quotient fppf proof has also advanced materially in
`RequestProject/Vasiu/GL2AdjointFppf.lean` and the focused probe
`/private/tmp/AdjointUChartLocalizationProbe.lean`:

- `adjointQuotient_finitePresentation` proves the finite-presentation half;
- the invariant functions `chartU` and `chartV` satisfy
  `chartU - chartV = 1`, hence define a two-principal-open cover;
- the required adjoint-coordinate formulas recover a normalized `GL2` matrix
  and its explicit inverse on the `chartU` localization;
- the probe constructs mutually inverse `AU`-algebra maps
  `BU <-> LaurentPolynomial AU`, proves the reconstructed adjoint point is the
  localized represented `PGL2` point through the actual quotient projection,
  and derives `Module.FaithfullyFlat AU BU`;
- the `U`-chart Laurent equivalence is a passing probe and has not yet been
  promoted into the production module.

`M1Production.modularHonestM1Witness` now indexes the twelve proved modular
anti-vacuity clauses against the exact dependent objects in
`ActualTargetMSpineInput`. It leaves explicit only:

1. the full `Va3Lemma623SourceData` package;
2. nonconstancy of the supplied finite-level tower;
3. nontriviality of the constructed transfer map.

This is a connection to the endpoint, not an M1 completion claim.

## Audit Findings Still Open

The hostile audit's remaining substantive findings are confirmed:

1. No declaration constructs `Va3Lemma623SourceData` for the modular branch.
   Its seventeen fields are the current Va3 theorem content, not harmless
   plumbing.
2. `ModelGeometryBoundary.genericShimuraVariety` still receives a scheme from
   the caller. Its result type does not intrinsically relate the scheme to the
   group, datum, or finite-adelic level.
3. `StandardModularGoodEmbeddingAtP` is a specialized stipulated predicate,
   not a formal translation of all hypotheses of Va3 5.1. The `HEq` clause
   selects the intended embedding but does not prove Vasiu's definition.
4. `AffineGroupHopf.IsReductive` remains a misleading name for flat weighted
   root generation without coroot or rank-one relations. The fixed modular
   proofs are mathematically useful, but they do not repair the public notion.
5. `CorrectedPreabelianTransferData.actual_content` records weak structural
   consequences and must not be described as an anti-triviality theorem. The
   real anti-vacuity gate is `HonestM1Witness`.
6. `Va3Remark3215CompactLevelOpenClosed` contains the open-and-closed conclusion
   as a source clause. The endpoint must be described as conditional on this
   unformalized Va3 step until that field is constructed.

The audit's claims that the modular adelic levels, fppf smoothness descent,
integral `PGL2`, and M1 assembly root are absent are stale in the current tree.

## Exact Current Frontier

The nearest unresolved theorem still accepted by the modular constructor is
`GL2Adjoint.StandardAdjointQuotientFppfTheorem`:

```lean
GL2Adjoint.adjointQuotient.IsFppfSurjective
```

The finite-presentation half is proved. The exact frontier is the
faithful-flatness half of the explicit coordinate inclusion. One member of the
two-chart descent cover is now proved to be a Laurent extension in a passing
probe; the complementary `chartV` localization and the final finite-cover
descent remain. Rational and integral reductivity of the represented quotient
are already proved, so this is the sole unresolved rational adjoint-group
source input.

After that edge, the shortest dependency path is:

```text
source-faithful good-embedding criterion
-> actual group/datum/level-indexed generic Shimura scheme
-> base and cover canonical models plus a nonconstant finite-etale tower
-> construction of the 17 Va3Lemma623SourceData fields
-> nontrivial transfer
-> modularHonestM1Witness
-> actualTargetMSpine
```

Within the seventeen-field package, the earliest construction chain is
`E -> C -> I -> A -> K -> Q`; the source clauses `SFF`, `T`, `G`, `V`, and `F`
must then be proved rather than retained as permanent inputs.

## Exact Next Mathematical Action

Promote the passing `chartU` Laurent-equivalence block from
`/private/tmp/AdjointUChartLocalizationProbe.lean` into the focused production
module. Then prove the complementary `chartV` localization is a Laurent
extension, preferably by the column-swap symmetry or by the analogous explicit
normalization at the upper-right matrix entry. Use
`chartU_sub_chartV` and `Module.FaithfullyFlat.of_faithfullyFlat_cover` to
descend faithful flatness to `adjointQuotient.coordRingHom`, combine it with
`adjointQuotient_finitePresentation`, and construct
`StandardAdjointQuotientFppfTheorem`.

## Failed Approaches Worth Remembering

- `include p hp` does not force unused parameters onto nondependent
  definitions after specializing the integral `PGL2` proof to `Q`. Removing the
  dummy parameters produced the passing rational proof.
- Broad simplification of inverse matrices and large categorical expressions
  is slow and unstable. Explicit matrix entries, `rw`, and `calc` worked.
- Unfolding a mapped `GL2` unit inverse too early produces nonsingular-matrix
  inverse goals. Establish the inverse equality in the unit group first, then
  take entries with `GeneralLinearGroup.map_inv`.
- `LaurentPolynomial AU` does not synthesize faithful flatness automatically
  under the chart algebra structure. Use
  `Module.FaithfullyFlat.finsupp (R := AU) Int` explicitly.
- The tensor-product/base-change transfer from
  `AU tensor[A] B` to `BU` was the interrupted final probe step. The Laurent
  equivalence itself passes; resume by packaging the canonical localization
  equivalence as an `AU`-linear equivalence rather than reopening matrix proof
  search.
- Base-changing the split-root datum does not automatically transport its
  closed-subgroup generation clause with the current API.
- The full product of finite local integer rings did not synthesize
  `CompactSpace`; compactness was proved through explicit closed represented
  matrix loci and continuous images instead.
- Weighted root generation is not reductivity. A solvable
  `G_m semidirect (G_a x G_a)` with weights `+1,-1` is the required future
  negative regression for the public rename/correction.
- A trivial `GenericShimuraVariety` assignment or constant tower can satisfy
  weak carrier-level properties. Do not use those probes as Target-M progress.

## Verification Boundary

- **PROBE PASSES:** rational `PGL2` split-root proof, rational reductivity
  wiring, full literal-semantics `R` removal, indexed M1 assembly, both inverse
  normalized-matrix identities, the complete `chartU` Laurent algebra
  equivalence, quotient-coefficient compatibility, and faithful flatness of
  `BU` over `AU`.
- **PRODUCTION SOURCE CHECK PASSES:**
  `GL2AdjointSplitReductive.lean`, `ModularCurveAdjointReductivity.lean`,
  `ModularCurveLiteralSemantics.lean`, `M1Production.lean`, and the current
  finite-presentation/adjoint-formula portion of `GL2AdjointFppf.lean`.
- **MODULE BUILD / `.olean` REFRESH PASSES:**
  `GL2AdjointSplitReductive`, `ModularCurveAdjointReductivity`,
  `ModularCurveLiteralSemantics`, `StandardModularPGL2SplitReductive`, and
  `M1Production`.
- **DOWNSTREAM REGRESSION:** no broad regression or retired global audit was
  run. The focused modular dependencies rebuilt while refreshing the two
  production roots.

No global semantic report, audit-root build, or repository-wide `lake build`
was run.
