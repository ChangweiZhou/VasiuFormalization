# Persistent Task State

**Updated:** 2026-08-29

**Authoritative roadmap:** Revision 5.3.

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

The rational adjoint quotient fppf source input is now discharged:

- `GL2AdjointFppfCharts.lean` promotes the lower-left-entry chart to an
  explicit Laurent algebra equivalence and proves faithful flatness both on
  the chart and after arbitrary base change;
- `GL2AdjointFppfChartV.lean` performs the complementary upper-right-entry
  normalization, constructs its Laurent equivalence, and proves the same two
  faithful-flatness statements;
- `chartU - chartV = 1` makes these principal opens a cover;
- `GL2AdjointFppfSurjective.lean` applies
  `Module.FaithfullyFlat.of_faithfullyFlat_cover`, combines the result with
  `adjointQuotient_finitePresentation`, and constructs
  `standardAdjointQuotientFppfTheorem`;
- `ModularCurveAdjointDatum`, `ModularCurveLiteralSemantics`, and
  `M1Production` now consume that theorem internally. No modular constructor
  accepts a caller-supplied `StandardAdjointQuotientFppfTheorem`.

The modular integral-model carrier is now repaired at the production boundary:

- `IntegralModelAtP` records direct coordinate-algebra flatness and an actual
  rational generic-fibre isomorphism; the legacy `modelReductive` field is
  removed;
- `FixedStandardIntegralModelIdentification` identifies an actual integral
  group with one of the exact fixed standard models by a bialgebra
  equivalence and transports flatness across that equivalence;
- `FixedStandardIntegralModelAtP.representedPGL2` packages the already
  constructed represented `PGL2/Z_(p)` object, its flatness, and its actual
  rational generic-fibre equivalence;
- `standardAdjointIntegralModel` consumes that fixed certificate directly;
- the modular Hodge-cover, transfer, and M1 production path has no occurrence
  of `IntegralModelAtP.modelReductive` or production use of
  `AffineGroupHopf.IsReductive`;
- AE.3 attachment results whose proofs only transported module flatness now
  conclude `IsFlat` and are named accordingly, rather than claiming
  reductivity.

This closes Stage 2's containment exit. It does not prove that weighted root
generation is genuine reductivity, nor does it prove reductivity of the
modular Zariski closure.

The fitted modular good-embedding route has now been removed:

- `StandardModularReductiveClosureAtP`,
  `StandardModularGoodEmbeddingAtP`, and
  `standardModularEmbeddingBoundary` no longer exist;
- `correctedGoodHodgeCoverSourceData` takes a source
  `GoodEmbeddingBoundary`, the universal Va3 Corollary 5.8.6 implication, and
  reductivity of the Zariski closure at the exact
  `ModularCurveGoodLattice.context p hp`;
- `goodEmbeddingAtP_of_reductiveZariskiClosure` combines that exact closure
  premise with the proved perfect alternating form and the rank-two numerical
  bound, so the good-embedding conclusion is derived rather than stipulated;
- the same exact source indices are threaded through
  `correctedPreabelianTransferData`, `M1Production.modularTransferData`, and
  `modularHonestM1Witness`.

This is honest source isolation. The source-faithful definition and proof of
the reductive-closure premise itself remain open.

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
3. The former specialized `HEq` good-embedding predicate has been removed and
   Corollary 5.8.6 is now actually applied. The meaning and proof of genuine
   reductivity of the represented modular Zariski closure remain external in
   `GoodEmbeddingBoundary`.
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

The nearest unresolved mathematical defect on the modular production path is
the exact source meaning of the modular closure premise:

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

The fitted propositions are gone. The constructed lattice already has a
proved perfect alternating form, the embedding is faithful, its dimension is
two, and the prime bound is present. Corollary 5.8.6 now derives good embedding
from this exact premise. What remains is to construct the represented Zariski
closure of this embedding, identify it with fixed `GL2/Z_(p)`, and supply the
genuine SGA 3 reductivity theorem at that actual object.

After that closure edge, the shortest dependency path is:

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

Construct the actual represented Zariski closure of the standard modular
`GL2` embedding in rank-two integral similitudes and identify its coordinate
Hopf algebra with the fixed `GL2/Z_(p)` model. Isolate the genuine SGA 3
reductivity theorem at that exact closure and use it to discharge
`reductiveZariskiClosureAtP`. Reuse the existing passing Corollary 5.8.6
deduction; do not reintroduce a context tag or identify flatness with
reductivity.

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
- The tensor-product/base-change wrapper did not initially synthesize the
  right tensor algebra. Installing the explicit
  `Algebra.TensorProduct.rightAlgebra` instance and proving the left algebra
  map agrees with the chart map closed the goal.
- On the `chartV` normalization, forcing the inverse coordinate to retain an
  unsimplified negative sign produced a sign mismatch. Normalize to the
  positive unit-cancellation identity before assembling the inverse matrix.
- Base-changing the split-root datum does not automatically transport its
  closed-subgroup generation clause with the current API.
- The full product of finite local integer rings did not synthesize
  `CompactSpace`; compactness was proved through explicit closed represented
  matrix loci and continuous images instead.
- Weighted root generation is not reductivity. A solvable
  `G_m semidirect (G_a x G_a)` with weights `+1,-1` is the required future
  negative regression for the public rename/correction.
- `Module.Flat.of_linearEquiv` needed the comparison coordinate equivalence in
  the reverse orientation when transporting flatness from a represented
  equalizer model; use `comparison_isIso.coordEquiv.symm.toLinearEquiv`.
- Initial `R1ARegression` failures after the carrier migration were stale-
  import failures in `ActualHodgeMethodI`, not theorem failures. Refresh that
  named dependency before rechecking the regression; do not repeat the larger
  downstream build.
- An exact fixed-model certificate is not a proof of genuine reductivity. Its
  valid mathematical output here is flatness plus a generic-fibre
  identification.
- Importing a stale `M1Production` `.olean` after the fixed-model API changed
  produced misleading "incorrect number of universe levels" errors at compact-
  open theorems. Focused refreshes of `ModularCurveLiteralSemantics` and then
  `M1Production` restored a coherent import graph; the source-faithful M1 probe
  then passed unchanged.
- A trivial `GenericShimuraVariety` assignment or constant tower can satisfy
  weak carrier-level properties. Do not use those probes as Target-M progress.

## Verification Boundary

- **PROBE PASSES:** rational `PGL2` split-root proof, rational reductivity
  wiring, full literal-semantics `R` removal, indexed M1 assembly, both
  normalized-chart matrix inverses, both Laurent algebra equivalences, both
  chart faithful-flatness proofs after base change, finite-cover descent, and
  removal of the fppf input from the M1 signature; direct-flat
  `IntegralModelAtP` migration; exact fixed-model `PGL2/Z_(p)` certificate;
  connection of that certificate to `standardAdjointIntegralModel`; full
  source-boundary threading through the good-cover, transfer, and M1 witness
  constructors with Corollary 5.8.6 consumed as an implication.
- **PRODUCTION SOURCE CHECK PASSES:**
  `GL2AdjointSplitReductive.lean`, `ModularCurveAdjointReductivity.lean`,
  `GL2AdjointFppfCharts.lean`, `GL2AdjointFppfChartV.lean`,
  `GL2AdjointFppfSurjective.lean`, `ModularCurveAdjointDatum.lean`,
  `CorrectedHodgeCoverSourceData.lean`, `StandardModularIntegralModels.lean`,
  `ModularCurveLiteralSemantics.lean`, `TargetMAE3Attachment.lean`,
  `TargetMAE3RepresentedBridge.lean`, `TargetMAE3QuotientIndexedBridge.lean`,
  `R1ARegression.lean`, `R2ARegression.lean`, `R7Regression.lean`, and
  `M1Production.lean`. The final source-boundary production checks pass for
  `ModularCurveLiteralSemantics.lean` and `M1Production.lean`.
- **MODULE BUILD / `.olean` REFRESH PASSES:**
  `GL2AdjointSplitReductive`, `ModularCurveAdjointReductivity`,
  `StandardModularPGL2SplitReductive`, `GL2AdjointFppfCharts`,
  `GL2AdjointFppfChartV`, `GL2AdjointFppfSurjective`,
  `ModularCurveAdjointDatum`, `CorrectedHodgeCoverSourceData`,
  `StandardModularIntegralModels`, `ModularCurveLiteralSemantics`,
  `ActualHodgeMethodI`, `TargetMAE3Attachment`,
  `TargetMAE3RepresentedBridge`, `TargetMAE3QuotientIndexedBridge`, and
  `M1Production`. After the source-boundary change,
  `ModularCurveLiteralSemantics` has a fresh focused `.olean`; `M1Production`
  has a production source check against it but was not rebuilt after the final
  source edit because no downstream import requires a fresh root `.olean` yet.
- **DOWNSTREAM REGRESSION:** no broad regression or retired global audit was
  run. The focused modular dependencies rebuilt while refreshing the two
  production roots.

No global semantic report, audit-root build, or repository-wide `lake build`
was run.
