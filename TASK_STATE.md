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

The represented closure half of the nearest obligation is now constructed in
`StandardModularZariskiClosure.lean`:

- in symplectic rank two the exact point-level embedding stored in
  `ModularCurveGoodLattice.context p hp` is proved bijective, so the standard
  modular group is all of `GSp₂`;
- the determinant identity is proved over an arbitrary commutative algebra,
  and represented `GL₂` points are proved bijective with rank-two standard
  similitudes over every such algebra;
- lattice coordinates identify the integral alternating form with the
  standard rank-two form, giving the fixed `GL₂/ℤ_(p)` represented ambient;
- the generic subgroup is the actual Hopf kernel of the represented
  generic-fibre embedding, and that kernel is proved zero from the bialgebra
  isomorphism;
- extension-contraction along `ℤ_(p) -> ℚ` proves the integral schematic
  closure ideal is zero;
- the resulting closed subgroup is literally the whole fixed integral model,
  and `closureGroupEquiv` gives the explicit coordinate bialgebra equivalence.
- the exact closure is now proved smooth over `ℤ_(p)` and to have connected
  fibres after every field-valued base change; these proofs use the principal-
  localization presentation of `GL₂`, not the closure's flatness theorem.
- for every field-valued point `ℤ_(p) -> K`, `closureFibreEquiv` identifies
  the coordinate Hopf algebra of the actual closure fibre with the standard
  represented `GL₂/K` coordinate Hopf algebra.

This is the actual Zariski-closure construction and identification, not a
reductivity proof. `closureGroup_isFlat` is recorded separately and may not be
used to discharge the genuine SGA 3 theorem. The external predicate
`E.IsReductiveZariskiClosureWithRespectTo ctx` therefore remains in the M1
signature, and M1 remains open.

`M1Production.modularHonestM1Witness` now indexes the twelve proved modular
anti-vacuity clauses against the exact dependent objects in
`ActualTargetMSpineInput`. It leaves explicit only:

1. the full `Va3Lemma623SourceData` package;
2. nonconstancy of the supplied finite-level tower;
3. nontriviality of the constructed transfer map.

This is a connection to the endpoint, not an M1 completion claim.

## Mathematical Progress In This Cycle

The live `M1Production` signature still contains the exact caller premise

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and `modularHonestM1Witness` still takes the full
`Va3Lemma623SourceData`; inspection of that structure confirms that all
seventeen fields `E -> C -> I -> A -> K -> Q -> H -> R -> P -> hrestrict ->
N -> SFF -> T -> G -> hp2 -> V -> F` remain source inputs. Thus Stage 3 has
not been advanced by signature alone.

The focused probes `/private/tmp/GaussApiProbe.lean` and
`/private/tmp/ClosureGaussProbe.lean` pass. For every commutative `K`-algebra
`A`, `StandardGL2RankOne.lean` now proves by direct matrix calculation the
opposite-root Gauss decomposition on the principal unit locus:

```text
xα(u) x-α(v) = x-α(vs⁻¹) αˇ(s) xα(us⁻¹),  s = 1 + uv ∈ Aˣ.
```

The public theorem `opposite_root_gauss_matrix` takes the honest condition
`IsUnit (1 + u * v)` and uses its canonical unit. The theorem
`opposite_root_gauss_points` lifts the calculation to actual represented
`GL2(A)` points, and `specialLinear_opposite_root_gauss` lifts it into the
actual scheme-theoretic determinant kernel `specialLinear K` by injectivity
of its closed-subgroup inclusion. These are pointwise identities for every
commutative algebra on the stated unit locus, not tags or caller assumptions.

`StandardModularZariskiClosure.lean` transports this relation through
`closureFibreEquiv p hp K` and then into the exact dependent subgroup
`closureFibreSpecialLinear p hp K`. The final theorem is
`closureFibreSpecialLinear_opposite_root_gauss`, at every field-valued fibre
and every commutative algebra over that field.

The new probe `/private/tmp/BigCellProbe.lean` then passes for an arbitrary
actual represented `SL2(A)` point, not merely a product of chosen roots.
`specialLinearMatrix_det` derives determinant one from membership in the
scheme-theoretic determinant kernel. On the honest principal locus where the
upper-left matrix entry is a unit,
`specialLinear_bigCell_factorization` recovers the three parameters from the
matrix entries and proves

```text
g = x-α(ca⁻¹) αˇ(a) xα(ba⁻¹).
```

The passing exact-index probe `/private/tmp/ClosureBigCellProbe.lean`
transports arbitrary closure-fibre points back through `closureFibreEquiv`,
proves standard `SL2` membership from the mapped Hopf ideal, derives the
determinant equation, and proves the corresponding theorem
`closureFibreSpecialLinear_bigCell_factorization` inside
`closureFibreSpecialLinear p hp K` for every commutative `K`-algebra `A`.
This is a functor-of-points factorization over the principal unit locus. A
coordinate-algebra localization isomorphism, schematic openness/density, and
the integral reductivity conclusion are not yet claimed.

This is honest rank-one progress at the exact closure-fibre indices, but it is
not yet reductivity. A complete source-faithful rank-one reductivity criterion,
its integral conclusion for `closureData p hp |>.closureGroup`, and the
boundary connection remain open. The live `M1Production` signature is
unchanged and Stage 3 remains open; no `Va3Lemma623SourceData` field has yet
been constructed.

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
still the exact source meaning of the modular closure premise:

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

The fitted propositions are gone. The constructed lattice has a proved
perfect alternating form, and `StandardModularZariskiClosure` proves that the
exact represented closure is the whole fixed `GL2/Z_(p)` model, is smooth,
has connected geometric fibres, and has every field-valued fibre explicitly
identified by `closureFibreEquiv` with standard represented `GL₂` over that
field.  The determinant-one subgroup in each exact fibre is constructed as
`closureFibreSpecialLinear`, and both opposite represented roots now factor
through that exact subgroup. The represented coroot, Weyl/coroot identity,
both weight-`±2` coroot-conjugation identities, and the opposite-root Gauss
decomposition on `D(1 + uv)` are constructed and proved inside it on all
commutative algebra-valued points. In addition, every arbitrary point on the
principal locus where its upper-left standard matrix entry is a unit now has
an explicit `U⁻ T U⁺` factorization at the exact dependent closure-fibre
indices. Corollary 5.8.6 derives good embedding once the displayed premise is
available. What remains is a complete genuine
reductivity theorem transported back to
`StandardModularZariskiClosure.closureData p hp |>.closureGroup`, and a
source-faithful connection of that conclusion to the boundary predicate.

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

Upgrade the proved functor-of-points `U⁻ T U⁺` factorization to the actual
principal-open coordinate theorem for standard represented `SL2`: construct
the algebra equivalence between the localization of `O(SL2)` at the
upper-left entry and the coordinate algebra of `G_a × G_m × G_a`, then prove
the image open and schematically dense. Transport that exact theorem to
`closureFibreSpecialLinear p hp K`, package the complete source-faithful split
rank-one criterion, and only then derive the genuine integral reductivity
conclusion and boundary premise. Do not use the legacy weighted-root-
generation predicate, `closureGroup_isFlat`, smoothness alone, connectedness
alone, or the pointwise factorization alone as the conclusion.

## Failed Approaches Worth Remembering

- `include p hp` does not force unused parameters onto nondependent
  definitions after specializing the integral `PGL2` proof to `Q`. Removing the
  dummy parameters produced the passing rational proof.
- Broad simplification of inverse matrices and large categorical expressions
  is slow and unstable. Explicit matrix entries, `rw`, and `calc` worked.
- Rewriting `ha.unit_spec` inside a goal that also contains the dependent
  choice `ha.unit` produces an ill-typed rewrite motive. Derive the two narrow
  cancellation equations with `congrArg` and use those equations in the
  matrix-entry `calc` blocks.
- Generic `rw [map_mul]` tried to treat the plain
  `affineGroupPointsEquiv` as a `MulHomClass`. First simplify only the actual
  point-map homomorphisms, then invoke
  `affineGroupPointsEquiv_map_mul` explicitly.
- Transported determinant-one membership is best proved by the closed-
  subgroup `mem_points_iff`: map each element of the standard Hopf ideal into
  the transported ideal with `Ideal.mem_map_of_mem`, then use the exact
  closure point's annihilation theorem.
- In the Gauss matrix proof, rewriting `s = 1 + uv` cannot solve the
  bottom-right entry because that goal contains only `s⁻¹`. Insert the unit
  identity `s * s⁻¹ = 1` in a narrow `calc`, then finish by `ring`. The pure
  matrix theorem does not depend on the field parameter `K`, so call it
  without a spurious `K` argument.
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
- `BialgEquiv` exposes its algebra map through
  `toAlgEquiv.toAlgHom`; the direct `toAlgHom` projection does not exist.
  For point-map bijectivity, evaluate equality after precomposing with the
  inverse coordinate equivalence and use `AlgEquiv.symm_apply_apply`.
- After packaging a concrete `GenericFibreSubgroupData`, instance search may
  not unfold its projected base rings within the default heartbeat limit.
  State the canonical map with an explicit `change`, and install the local
  `IsDedekindDomain (input p hp).R` instance by changing it back to
  `IntLocalizedAt p hp`.
- Defining the generic closure ideal directly as `⊥` obscures why it is the
  scheme-theoretic image. Use `HopfIdeal.kerOfSurjective` on the actual
  represented embedding and prove that Hopf kernel is zero from the
  bialgebra isomorphism before contracting it.
- `GeneralLinearCoordinate.Coordinate` is a named localization, so neither
  `Algebra.Smooth` nor `IsDomain` synthesized directly in the geometry probe.
  For smoothness, install the polynomial and principal-localization instances
  explicitly and compose them. For fibre integrality, use
  `IsLocalization.isDomain_of_le_nonZeroDivisors` with the proved nonzero
  universal determinant, then invoke irreducibility of the prime spectrum.
- The closure equivalence targets the named `integralSimilitudeGroup`; install
  the `Algebra.Smooth` instance at that exact target before using
  `Algebra.Smooth.of_equiv`.
- Writing the new fibre theorem directly with
  `((closureData p hp).closureGroup.baseChange K).Coord` made elaboration ask
  for `Algebra (input p hp).R K` before the proof could install it. State the
  definitionally equal tensor-product coordinate algebra explicitly and add a
  local projected-base algebra instance in the body.
- Method notation on `(closureGroupEquiv p hp).toBialgHom.baseChange K`
  selected `LinearMap.baseChange`. Use the qualified
  `AffineGroupHopf.Hom.baseChange K` so the scalar extension retains the
  bialgebra homomorphism structure.
- Rewriting a function equality directly under `Function.Bijective` did not
  fire. Transport injectivity and surjectivity separately across the explicit
  equality with the tensor-product algebra equivalence.
- A return type containing
  `((closureData p hp).closureGroup.baseChange K).ClosedSubgroup` asks for the
  projected instance `Algebra (input p hp).R K` before the definition body is
  entered. Install that instance with a dependent `letI` in the return type;
  a body-local instance is too late.
- Importing the stale `StandardModularZariskiClosure.olean` did not expose its
  newer transitive `StandardGL2RankOne` declarations.  Add the direct import in
  the probe or refresh the exact named dependency only when the downstream
  proof genuinely needs it; do not mistake the unknown identifiers for source
  failures.
- `AffineGroupHopf.Hom` did not coerce directly to the required `AlgHom` in the
  determinant-composite statement.  Use `.toSchemeHom`, then explicitly
  expose the coordinate calculation with `change`; broad `rw` could not see
  through that wrapper.
- `rw [← AffineGroupHopf.Hom.pointsMap_comp]` does not unfold named point
  constructors or transported root definitions automatically. Use an
  explicit `change` to expose the nested point maps before rewriting.
- Applying `congrArg` directly to the large dependent closure-fibre point map
  exhausted the default heartbeat budget. A typed local monoid hom and a
  three-line `calc` using only `map_mul` transported the Weyl relation cleanly.
- Importing the previously built closure `.olean` initially hid even the
  already-committed closure-fibre point declarations. Refresh the focused
  `StandardModularZariskiClosure` target before a probe that imports those
  declarations; this is a stale-artifact issue, not a theorem failure.
- In the exact closure-fibre conjugation probe, the result type required the
  projected instance `Algebra (input p hp).R K`. Install the local instance by
  changing it to `Algebra (IntLocalizedAt p hp) K` before naming the local
  point-map monoid hom.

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
  The current cycle also passes
  `StandardModularZariskiClosureProbe.lean`, including the actual generic image
  Hopf kernel, contraction, zero-ideal proof, whole-closed-subgroup equality,
  fixed-model bialgebra equivalence, and bijectivity on algebra-valued points.
  `/private/tmp/StandardModularClosureGeometryProbe4.lean` passes for the new
  smoothness and connected-geometric-fibre proofs at the exact closure.
  `/private/tmp/StandardModularClosureFibreProbe.lean` passes for the new exact
  field-fibre bialgebra equivalence with standard represented `GL₂/K`.
  `/private/tmp/StandardGL2RankOneProbe.lean` passes for the arbitrary-field
  determinant morphism and represented determinant kernel, and
  `/private/tmp/ClosureFibreSL2Probe.lean` passes for transport of that kernel
  to the exact modular closure fibre. Earlier passing probes cover both
  determinant-one root factorizations and their exact closure-fibre transport.
  This cycle adds passing `/private/tmp/StandardGL2CorootProbe.lean` for the
  represented coroot, determinant-one factorization, exact point matrices,
  and the Weyl/coroot identity inside represented `SL2`;
  `/private/tmp/ClosureFibreCorootProbe.lean` for the exact transported coroot;
  and `/private/tmp/ClosureFibreRelationProbe.lean` for the Weyl/coroot
  identity inside the exact closure-fibre determinant-one subgroup. This
  cycle adds `/private/tmp/StandardGL2ConjugationProbe.lean` for both
  weight-`±2` conjugation identities at the matrix, represented `GL2`, and
  represented `SL2` levels, and
  `/private/tmp/ClosureFibreConjugationProbe.lean` for their transport into
  the exact dependent closure-fibre determinant-one subgroup. This cycle adds
  `/private/tmp/GaussApiProbe.lean` for the opposite-root Gauss decomposition
  at the matrix, represented `GL2`, and represented `SL2` levels, and
  `/private/tmp/ClosureGaussProbe.lean` for its transport to the exact
  dependent closure-fibre determinant-one subgroup. The present cycle adds
  passing `/private/tmp/BigCellProbe.lean` for the determinant equation and
  arbitrary-point `U⁻ T U⁺` factorization in represented `SL2(A)`, and
  `/private/tmp/ClosureBigCellProbe.lean` for Hopf-ideal membership,
  determinant one, and that factorization at the exact dependent modular
  closure-fibre indices.
- **PRODUCTION SOURCE CHECK PASSES:**
  `GL2AdjointSplitReductive.lean`, `ModularCurveAdjointReductivity.lean`,
  `GL2AdjointFppfCharts.lean`, `GL2AdjointFppfChartV.lean`,
  `GL2AdjointFppfSurjective.lean`, `ModularCurveAdjointDatum.lean`,
  `CorrectedHodgeCoverSourceData.lean`, `StandardModularIntegralModels.lean`,
  `ModularCurveLiteralSemantics.lean`, `TargetMAE3Attachment.lean`,
  `TargetMAE3RepresentedBridge.lean`, `TargetMAE3QuotientIndexedBridge.lean`,
  `R1ARegression.lean`, `R2ARegression.lean`, `R7Regression.lean`, and
  `M1Production.lean`, `StandardGL2RankOne.lean`, and
  `StandardModularZariskiClosure.lean`. The final
  source-boundary production checks pass for `ModularCurveLiteralSemantics.lean`
  and `M1Production.lean`; the new closure module has its own focused source
  check, including the smoothness, connected-fibre, exact field-fibre
  equivalence, represented coroot, Weyl relation, and both transported
  coroot-conjugation relations, plus the transported opposite-root Gauss
  relation and arbitrary-point principal-unit-locus big-cell factorization.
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
  This cycle focused-built `StandardGL2RankOne` after adding the standard
  big-cell theorem because the exact-index closure probe genuinely needed its
  new declarations. The closure-fibre big-cell additions have a focused
  source check; `StandardModularZariskiClosure` was not rebuilt because no
  downstream import requires a fresh `.olean` yet.
- **DOWNSTREAM REGRESSION:** no broad regression or retired global audit was
  run. The focused modular dependencies rebuilt while refreshing the two
  production roots.

No global semantic report, audit-root build, or repository-wide `lake build`
was run.

The Gauss-relation checkpoint commit was attempted after focused verification,
but this execution environment denied creation of `.git/index.lock` because
the repository metadata is read-only. The six relevant tracked files therefore
remain as an uncommitted, recoverable checkpoint.

The unrelated untracked `scripts/run_vasiu_target_m.sh` remains preserved and
untouched.
