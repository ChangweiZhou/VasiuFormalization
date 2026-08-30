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

### Autonomous continuation cycle (2026-08-29)

Mechanical inspection of the live `M1Production` signatures confirms that
the exact unresolved production premise remains

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still requires the complete
`Va3Lemma623SourceData` package, with its seventeen fields in the fixed order
`E -> C -> I -> A -> K -> Q -> H -> R -> P -> hrestrict -> N -> SFF -> T ->
G -> hp2 -> V -> F`.  No stage advanced and no source-data field was
fabricated.

This cycle isolated the next exact algebraic obligation after the actual
represented `SL₂` big-cell equivalence.  The available localization theorem
requires
`Submonoid.powers (upperLeft K) ≤ nonZeroDivisors (specialLinear K).Coord`.
The live coordinate algebra is the localization of the four-variable
polynomial algebra followed by the determinant-kernel quotient, but it has no
available `IsDomain` instance.  `Ideal.Quotient.isDomain` requires an
independent prime determinant-kernel ideal, and `RingHom.ker_isPrime` requires
an already injective map into a domain.  Thus the existing localized
equivalence cannot honestly prove its own injectivity, and no shortcut theorem
was found in the pinned API.  No production source changed and no
reductivity premise was introduced.

Verification level: focused
`lake env lean RequestProject/Vasiu/StandardGL2BigCell.lean` passes; direct
API checks confirm the circularity boundary above.  The exact next
mathematical action is to construct the actual quotient presentation
`K[a,b,c,d]/(ad - bc - 1)`, prove its determinant ideal prime (or prove the
explicit Laurent-map injectivity directly), then apply
`IsLocalization.injective` and transport schematic density to
`closureFibreSpecialLinear p hp K`.

### Autonomous continuation cycle (2026-08-29)

Mechanical inspection of the live `M1Production` declarations again confirms
that the exact unresolved production premise is

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still receives the complete
`Va3Lemma623SourceData` package, whose seventeen fields remain exposed in the
fixed order `E -> C -> I -> A -> K -> Q -> H -> R -> P -> hrestrict -> N ->
SFF -> T -> G -> hp2 -> V -> F`.  No stage advanced and no source-data field
was fabricated.

This cycle continued the shortest unresolved mathematical dependency:
schematic density of the represented `SL₂` principal big cell.  The focused
`/private/tmp/SL2DensityProbe.lean`, `/private/tmp/SL2DomainRouteProbe.lean`,
and `/private/tmp/SL2PrimeProbe.lean` checks against the live artifact confirm
that `IsLocalization.injective` requires
`Submonoid.powers (upperLeft K) ≤ nonZeroDivisors (specialLinear K).Coord`,
whereas `RingHom.ker_isPrime` can only establish primality after an injective
map into a domain.  `Ideal.Quotient.isDomain` likewise requires an independent
prime determinant-kernel ideal.  The existing localization equivalence to
`K[l,t,t⁻¹,u]` therefore cannot supply density without circularity.  Guessed
quotient-equivalence and determinant-primality helpers are absent from the
current environment.  No production source changed and no reductivity premise
was introduced.

Verification level: `lake env lean RequestProject/Vasiu/StandardGL2BigCell.lean`
passes, and the probes successfully check the available theorem signatures;
their only failures are intentionally tested nonexistent helper names.  No
new density theorem was proved.

The exact next mathematical action is to identify the actual determinant-kernel
coordinate algebra with `K[a,b,c,d]/(ad - bc - 1)`, prove that presentation's
determinant ideal prime (or directly prove the explicit map into the Laurent
big-cell algebra injective), then apply `IsLocalization.injective` and
transport the principal-open density statement to
`closureFibreSpecialLinear p hp K`.  Only after that edge is closed should a
source-faithful rank-one reductivity theorem be attempted.

### Autonomous continuation cycle (2026-08-29, final)

Mechanical inspection of the live `M1Production` signatures again confirms that the exact
unresolved production premise remains

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still requires all seventeen
`Va3Lemma623SourceData` fields in the fixed order `E -> C -> I -> A -> K -> Q -> H -> R
-> P -> hrestrict -> N -> SFF -> T -> G -> hp2 -> V -> F`. No production stage advanced
and no source-data field was fabricated.

This cycle made one exact algebraic advance toward the shortest unresolved dependency,
schematic density of the represented `SL₂` principal big cell. The new theorem
`StandardGL2RankOne.determinant_entry_formula_sub_one_mem_specialLinearIdeal` rewrites
the genuine determinant-kernel relation in the four matrix-entry generators: `a*d - b*c
- 1` belongs to the actual represented kernel ideal. It is derived from the universal
determinant identity and the previously proved membership of `determinantElement - 1`; it
is not a caller-supplied equation or a point-level wrapper.

The four-variable quotient presentation, prime-ideal/domain argument, non-zero-divisor
or injectivity proof, and schematic density theorem remain open. Failed approaches worth
retaining are unchanged: `Ideal.Quotient.isDomain` needs an independently proved prime
determinant-kernel ideal, `RingHom.ker_isPrime` needs an already injective map into a
domain, and the existing localization equivalence starts after inverting the upper-left
coordinate, so it cannot establish that injectivity without circularity. No reductivity
premise or source-data field was introduced.

Verification level: focused `lake env lean` checks pass for
`RequestProject/Vasiu/StandardGL2RankOne.lean`,
`RequestProject/Vasiu/StandardGL2BigCell.lean`, and
`RequestProject/Vasiu/M1Production.lean`; `git diff --check` passes. No named `.olean`
was refreshed, no broad build or retired audit was run, and no checkpoint commit was made.

The exact next mathematical action is to use this entry-coordinate relation to construct
the actual four-variable quotient presentation of the determinant-kernel coordinate
algebra, then prove its determinant ideal prime (or prove direct injectivity into the
Laurent big-cell algebra), apply `IsLocalization.injective`, and transport principal-open
density to `closureFibreSpecialLinear p hp K`. Only after that edge is closed should the
source-faithful rank-one reductivity theorem be attempted.

### Autonomous continuation cycle (2026-08-29, current)

Mechanical inspection of the live `M1Production` signatures confirms that
the exact unresolved premise is still

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still requires the complete
`Va3Lemma623SourceData` package, with its seventeen fields in the fixed order
`E -> C -> I -> A -> K -> Q -> H -> R -> P -> hrestrict -> N -> SFF -> T ->
G -> hp2 -> V -> F`.  No production stage advanced and no source-data field
was fabricated.

This cycle pursued the shortest unresolved mathematical edge, schematic
density of the represented `SL₂` principal big cell.  The focused
`/private/tmp/SL2PrimeProbe.lean` check confirms that the usable API still
requires an independently proved prime determinant-kernel ideal for
`Ideal.Quotient.isDomain`, or an independently proved injective map before
`RingHom.ker_isPrime` can be used.  The existing localization equivalence
`O(SL₂)[a⁻¹] ≃ K[l,t,t⁻¹,u]` starts after localization and therefore cannot
prove the required injectivity without circularity.  No production source
changed and no reductivity premise was introduced.

Verification: `lake env lean RequestProject/Vasiu/StandardGL2BigCell.lean`
passes.  The exploratory probe reaches the expected API boundary and reports
only intentionally tested nonexistent shortcut identifiers; it does not
constitute a density theorem.

The exact next mathematical action remains to identify the actual
determinant-kernel coordinate algebra with the quotient of the four-variable
polynomial algebra by `ad - bc - 1`, prove that presentation’s ideal prime (or
directly prove injectivity into the Laurent big-cell algebra), then apply
`IsLocalization.injective` and transport principal-open density to
`closureFibreSpecialLinear p hp K`.  Only after that edge is closed may the
source-faithful rank-one reductivity theorem be attempted.

### Autonomous continuation cycle (2026-08-29, current)

Mechanical inspection of the live `M1Production` signatures again confirms
that the exact unresolved production premise is

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still requires all seventeen fields of
`Va3Lemma623SourceData` in the fixed order `E -> C -> I -> A -> K -> Q -> H
-> R -> P -> hrestrict -> N -> SFF -> T -> G -> hp2 -> V -> F`.  No stage
advanced.

The shortest unresolved mathematical dependency remains schematic density of
the represented `SL₂` principal big cell.  The focused probe
`/private/tmp/SL2PrimeProbe.lean` completed against the current
`StandardGL2BigCell` artifact and pinned the usable API: `Ideal.Quotient.isDomain`
requires an independently proved prime determinant-kernel ideal, whereas
`IsLocalization.injective` requires
`Submonoid.powers upperLeft ≤ nonZeroDivisors Coord`.  The existing
`O(SL₂)[upperLeft⁻¹] ≃ K[l,t,t⁻¹,u]` equivalence begins after localization and
therefore cannot prove that injectivity without circularity.  Candidate
shortcut identifiers for a represented `SL₂` domain/prime theorem are not
present in the live environment.  No production source changed and no
reductivity premise was introduced.

Verification level: `lake env lean /private/tmp/SL2PrimeProbe.lean` passes its
actual API checks; it reports only the intentionally tested nonexistent
shortcut names.  The focused source check
`lake env lean RequestProject/Vasiu/StandardGL2BigCell.lean` remains passing.

The exact next mathematical action is to identify the actual determinant-kernel
coordinate algebra with the four-variable quotient by `ad - bc - 1`, prove
that ideal prime (or prove the equivalent injectivity into the Laurent
big-cell algebra), then apply `IsLocalization.injective` and transport the
principal-open density statement to `closureFibreSpecialLinear p hp K`.
This density step remains distinct from reductivity.

### Autonomous continuation cycle (2026-08-29, current)

Mechanical inspection of the live `M1Production` declarations confirms that
the exact unresolved production premise remains

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still requires the complete
`Va3Lemma623SourceData` package, with all seventeen fields exposed in the
fixed order `E -> C -> I -> A -> K -> Q -> H -> R -> P -> hrestrict -> N ->
SFF -> T -> G -> hp2 -> V -> F`.  No stage advanced.

The shortest unresolved mathematical dependency remains schematic density of
the represented `SL₂` principal big cell.  A focused
`/private/tmp/SL2PrimeProbe.lean` checked the live API around the actual
determinant-kernel coordinate algebra.  `Ideal.Quotient.isDomain` requires an
independently proved prime determinant-kernel ideal, while
`RingHom.ker_isPrime` requires an already injective map into a domain.  The
existing equivalence
`O(SL₂)[a⁻¹] ≃ K[l,t,t⁻¹,u]` starts only after inverting `a`, so it cannot
honestly prove injectivity of the localization map or density without a
separate coordinate-algebra argument.  No production source was changed and
no reductivity premise was introduced.

Verification level: `lake env lean RequestProject/Vasiu/StandardGL2BigCell.lean`
passes; the exploratory probe passes its available API checks and reports
only intentionally tested nonexistent shortcut theorem names.  The exact
next mathematical action is to prove, from the four-variable determinant
equation presentation of the actual kernel coordinate algebra, either that
the determinant-kernel ideal is prime (then derive `IsDomain` and the
upper-left non-zero-divisor) or directly that the explicit map into the
Laurent big-cell algebra is injective.  Then apply `IsLocalization.injective`
and transport the principal-open density statement to
`closureFibreSpecialLinear p hp K`.  This remains a prerequisite for a
source-faithful rank-one criterion and is not itself reductivity.

### Autonomous continuation cycle (2026-08-29, final)

Mechanical inspection of `M1Production` confirms that the exact unresolved
production premise remains

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still requires the complete
`Va3Lemma623SourceData` package, with all seventeen fields exposed in the
fixed order `E -> C -> I -> A -> K -> Q -> H -> R -> P -> hrestrict -> N ->
SFF -> T -> G -> hp2 -> V -> F`.  No stage advanced and no production source
was changed.

The shortest unresolved mathematical dependency remains schematic density of
the represented `SL₂` principal big cell.  A focused `/private/tmp/SL2DomainProbe.lean`
against the live `StandardGL2BigCell` artifact verified the relevant API:
`Ideal.Quotient.isDomain` requires a separately proved prime determinant-kernel
ideal, while `RingHom.ker_isPrime` requires an already injective map into a
domain.  The existing localization equivalence to
`K[l,t,t⁻¹,u]` starts only after inverting the upper-left coordinate, so it
cannot itself establish the required injectivity without circularity.  The
focused source check `lake env lean RequestProject/Vasiu/StandardGL2BigCell.lean`
passes; the exploratory probe's only errors are absent guessed theorem names,
and its placeholder example remains unused.

Verification level: the current big-cell source is focused-checked, but no
new density theorem is proved.  The exact next mathematical action is to
identify the actual determinant-kernel coordinate algebra with the quotient of
the four-variable polynomial algebra by `ad - bc - 1`, prove that ideal prime
(or directly prove injectivity of the explicit map into the Laurent big-cell
algebra), then apply `IsLocalization.injective` and transport density to
`closureFibreSpecialLinear p hp K`.  Do not infer reductivity from this edge.

### Autonomous continuation cycle (2026-08-29, current)

Mechanical inspection again leaves the exact M1 production premise

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

in place, and `modularHonestM1Witness` still requires the complete
`Va3Lemma623SourceData` package with all seventeen fields in the fixed order
`E -> C -> I -> A -> K -> Q -> H -> R -> P -> hrestrict -> N -> SFF -> T ->
G -> hp2 -> V -> F`.  No stage was advanced.

The focused mathematical attempt continued the exact next edge: proving the
upper-left coordinate is a non-zero-divisor in the actual represented
`SL₂/K` coordinate algebra.  The quotient-domain route was checked against
the live Lean API.  `Ideal.Quotient.isDomain` requires an independently proved
prime determinant-kernel ideal, while `RingHom.ker_isPrime` can only be used
after constructing an injective map from the determinant-kernel quotient into
the Laurent big-cell algebra.  The existing big-cell equivalence begins only
after localizing at upper-left, so using it to establish that injectivity would
be circular.  No production source was changed and no reductivity premise was
introduced.

Verification level: `/private/tmp/SL2DomainProbe.lean` imported the current
`StandardGL2BigCell` artifact and completed the API checks in a focused
`lake env lean` run; the only failures were intentionally exploratory unknown
guesses and the placeholder example was not used as a theorem.  The exact
next mathematical action is to prove, from the determinant-kernel coordinate
presentation, either (a) primality of the ideal generated by `ad - bc - 1`
in the polynomial presentation and transport it through the localization and
quotient identifications, or (b) the equivalent injectivity of the explicit
map from the actual `SL₂` coordinate algebra to the Laurent big-cell algebra;
then apply `IsLocalization.injective` and transport the result to the exact
modular closure-fibre subgroup.

### Autonomous continuation cycle (2026-08-29, current)

Mechanical signature inspection confirms that the live production root still
requires the exact premise

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still receives the full
`Va3Lemma623SourceData`.  Its seventeen fields remain exposed in the fixed
order `E -> C -> I -> A -> K -> Q -> H -> R -> P -> hrestrict -> N -> SFF
-> T -> G -> hp2 -> V -> F`; no stage was advanced.

The exact mathematical attempt was to close the next schematic-density edge
after the modular `SL₂` big-cell coordinate equivalence.  A focused probe
confirmed that the available theorem
`IsLocalization.injective` requires the actual result
`Submonoid.powers upperLeft ≤ nonZeroDivisors (specialLinear K).Coord`.
The existing localization equivalence to
`K[l,t,t⁻¹,u]` does not prove this, so it cannot honestly be used as a
substitute for density.  Guessed helper names for a represented `SL₂`
domain theorem and an `Away` injectivity theorem are absent from the current
environment.  No production source was changed and no reductivity claim was
introduced.

Verification level: `/private/tmp/SL2DensityProbe.lean` imported the current
`StandardGL2BigCell` `.olean` and completed its API checks in a focused
`lake env lean` run; the probe reported only the two nonexistent guessed
identifiers.  The exact next mathematical action is to prove, from the
actual determinant-kernel coordinate algebra (not from the big-cell
equivalence alone), that `upperLeft` is a non-zero-divisor, then apply
`IsLocalization.injective` and transport that density statement to the exact
modular closure-fibre subgroup.

### Autonomous continuation cycle (2026-08-29)

Mechanical inspection of the live `M1Production` declarations confirms that
the exact unresolved premise is still

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `Va3Lemma623SourceData` still exposes all seventeen fields in the
fixed order `E -> C -> I -> A -> K -> Q -> H -> R -> P -> hrestrict -> N ->
SFF -> T -> G -> hp2 -> V -> F`.  No stage was advanced.

The next mathematical subgoal remains schematic density of the represented
`SL₂` principal big cell: prove that the upper-left coordinate is a
non-zero-divisor in the actual coordinate algebra, hence that its localization
map is injective, and transport the resulting principal-open statement to
`closureFibreSpecialLinear p hp K`.  This is required before packaging a
source-faithful split rank-one criterion; the existing big-cell algebra
equivalence only identifies the localization and does not itself prove that
the localization map is injective.

Failed verification approaches worth retaining: a fresh probe importing
`RequestProject.Vasiu.StandardGL2BigCell` and a lighter probe importing
`RequestProject.Vasiu.StandardGL2RankOne` both timed out before elaboration
(25-second bounded runs), despite the corresponding named `.olean` files being
present.  A direct bounded `lake env lean RequestProject/Vasiu/M1Production.lean`
run behaved the same way.  No source theorem was added, and no unverified
claim about reductivity was introduced.  Verification level for this cycle is
therefore source/signature inspection plus bounded probe attempts, not a
passing Lean proof.  The exact next action is to retry a narrowly isolated
probe for the `SL₂` coordinate domain/non-zero-divisor lemma, then implement
only that lemma in the focused big-cell module once the environment responds.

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
This is a functor-of-points factorization over the principal unit locus.

`StandardGL2BigCell.lean` now upgrades that statement to coordinates.  With
`a` the actual upper-left function in the quotient coordinate algebra of the
represented determinant kernel, it constructs both algebra maps and proves
them inverse:

```text
O(SL2)[a⁻¹] ≃ₐ[K] K[l, t, t⁻¹, u].
```

The forward map is induced by the actual represented product `U⁻ T U⁺`; the
inverse sends `l` to `c/a`, `t` to `a`, and `u` to `b/a`.  Its bottom-right
inverse identity is derived from `specialLinearMatrix_det` on the actual
universal represented `SL2` point.

`StandardModularZariskiClosure.lean` transports this theorem through
`closureFibreEquiv p hp K`.  To keep elaboration finite, it states the target
first as the quotient by the explicitly mapped determinant-kernel Hopf ideal,
proves this quotient definitionally equal to
`(closureFibreSpecialLinear p hp K).toAffineGroup.Coord`, and exposes
`closureFibreBigCellAlgEquiv` with that named exact dependent subgroup in its
type.  Schematic density of the principal open and the integral reductivity
conclusion are not yet claimed.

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
indices, and the corresponding principal localization is now explicitly
equivalent to `K[l,t,t⁻¹,u]` at those same indices. Corollary 5.8.6 derives
good embedding once the displayed premise is available. What remains is
schematic density of this principal open, a complete genuine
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

Prove schematic density of the now-constructed principal big cell.  Concretely,
prove injectivity of the localization map from the actual represented `SL2`
coordinate algebra at its upper-left entry (equivalently, prove that entry is
a non-zero-divisor), identify the induced `Spec` map as the standard principal
open immersion, and transport both statements to
`closureFibreSpecialLinear p hp K`. Then package the complete source-faithful
split rank-one criterion and only then derive the genuine integral reductivity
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
- Asking Lean to infer `transportQuotientEquiv` directly against the deeply
  dependent named closure-fibre subgroup exhausted even four million
  heartbeats.  State the target quotient by the explicit mapped Hopf ideal,
  apply `Ideal.quotientEquivAlg`, then prove the quotient coordinate type is
  definitionally the named subgroup coordinate algebra.  Supplying the two
  localization submonoids explicitly also avoids a stuck
  `IsLocalization` metavariable.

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
  closure-fibre indices. `/private/tmp/BigCellCoordinateProbe.lean` passes for
  the mutually inverse standard principal-localization maps, including the
  determinant-derived bottom-right coordinate. The exact-index quotient and
  named-coordinate checks also pass in `/private/tmp/ClosureCoordEqProbe.lean`
  and `/private/tmp/ClosureNamedBigCellProbe.lean`.
- **PRODUCTION SOURCE CHECK PASSES:**
  `GL2AdjointSplitReductive.lean`, `ModularCurveAdjointReductivity.lean`,
  `GL2AdjointFppfCharts.lean`, `GL2AdjointFppfChartV.lean`,
  `GL2AdjointFppfSurjective.lean`, `ModularCurveAdjointDatum.lean`,
  `CorrectedHodgeCoverSourceData.lean`, `StandardModularIntegralModels.lean`,
  `ModularCurveLiteralSemantics.lean`, `TargetMAE3Attachment.lean`,
  `TargetMAE3RepresentedBridge.lean`, `TargetMAE3QuotientIndexedBridge.lean`,
  `R1ARegression.lean`, `R2ARegression.lean`, `R7Regression.lean`, and
  `M1Production.lean`, `StandardGL2RankOne.lean`,
  `StandardGL2BigCell.lean`, and `StandardModularZariskiClosure.lean`. The final
  source-boundary production checks pass for `ModularCurveLiteralSemantics.lean`
  and `M1Production.lean`; the new closure module has its own focused source
  check, including the smoothness, connected-fibre, exact field-fibre
  equivalence, represented coroot, Weyl relation, and both transported
  coroot-conjugation relations, plus the transported opposite-root Gauss
  relation and arbitrary-point principal-unit-locus big-cell factorization,
  plus the exact principal-localization equivalence
  `closureFibreBigCellAlgEquiv`.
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
  This cycle focused-built `StandardGL2RankOne` and `StandardGL2BigCell`, then
  refreshed `StandardModularZariskiClosure` because the exact-index
  localization theorem genuinely required the new declarations. The final
  closure source, including `closureFibreBigCellAlgEquiv`, passes a focused
  `lake env lean` check.
- **DOWNSTREAM REGRESSION:** no broad regression or retired global audit was
  run. The focused modular dependencies rebuilt while refreshing the two
  production roots.

No global semantic report, audit-root build, or repository-wide `lake build`
was run.

Checkpoint commit `a15081e` now records the rank-one pointwise and standard
coordinate big-cell work together with the synchronized state files.  The
present exact-index quotient elaboration repair remains a focused follow-up
until its final checkpoint decision at the end of this cycle.

### Autonomous continuation cycle (2026-08-29)

Mechanical inspection of the live `M1Production` declarations again confirms
that the exact unresolved premise is

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still requires all seventeen
`Va3Lemma623SourceData` fields in the fixed order `E -> C -> I -> A -> K -> Q
-> H -> R -> P -> hrestrict -> N -> SFF -> T -> G -> hp2 -> V -> F`.
No stage advanced and no source-data field was fabricated.

This cycle continued the shortest unresolved mathematical dependency after
the exact represented `SL₂` big-cell equivalence: prove that the
upper-left coordinate is a non-zero-divisor, so that the principal
localization map is injective and the big cell is schematically dense.  A
fresh `/private/tmp/SL2DomainRouteProbe.lean` imported the current
`StandardGL2BigCell` artifact and checked the live API.  The quotient-domain
route still requires an independently proved prime determinant-kernel ideal;
`RingHom.ker_isPrime` still requires an injective map into a domain; and
`IsLocalization.injective` still requires the non-zero-divisor result itself.
The existing localization equivalence to
`K[l,t,t⁻¹,u]` begins after inversion and therefore cannot supply this result
without circularity.  Guessed quotient-equivalence and determinant-primality
helpers are absent from the environment.  No production source changed and
no reductivity premise was introduced.

Verification level: `lake env lean RequestProject/Vasiu/StandardGL2BigCell.lean`
passes.  The exploratory probe confirms the available theorem signatures and
reports only intentionally tested nonexistent shortcut identifiers; it does
not claim a density theorem.

Exact next mathematical action: identify the actual determinant-kernel
coordinate algebra with the four-variable presentation
`K[a,b,c,d]/(ad - bc - 1)`, prove that presentation’s determinant ideal is
prime (or directly prove its map into the Laurent big-cell algebra is
injective), then apply `IsLocalization.injective` and transport density to
`closureFibreSpecialLinear p hp K`.  Only after that edge is closed should
the source-faithful rank-one reductivity theorem be attempted.

### Autonomous continuation cycle (2026-08-29, current)

Mechanical inspection of the live `M1Production` declarations confirms that
the exact unresolved production premise is still

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still exposes all seventeen
`Va3Lemma623SourceData` fields in the fixed order `E -> C -> I -> A -> K -> Q
-> H -> R -> P -> hrestrict -> N -> SFF -> T -> G -> hp2 -> V -> F`.
No production stage advanced and no source-data field was fabricated.

This cycle continued the shortest honest dependency: the represented `SL₂`
principal big-cell density edge.  The live source contains the genuine
preliminary lemma `StandardGL2RankOne.BigCellCoordinate.upperLeft_ne_zero`,
obtained by evaluating the actual determinant-kernel coordinate at its
identity point.  Focused checks of `StandardGL2BigCell.lean` and
`M1Production.lean` both pass.  The lemma establishes nonzeroness only; it
does not establish regularity, a domain, or schematic density.

Failed approaches worth retaining: `Ideal.Quotient.isDomain` still requires
an independently proved prime determinant-kernel ideal; `RingHom.ker_isPrime`
still requires an injective map into a domain; and the existing localization
equivalence to `K[l,t,t⁻¹,u]` begins after inverting the upper-left coordinate,
so it cannot prove that injectivity without circularity.  No source-faithful
reductivity theorem or caller premise was introduced.

Verification level: focused `lake env lean` checks pass for
`RequestProject/Vasiu/StandardGL2BigCell.lean` and
`RequestProject/Vasiu/M1Production.lean`.  No named `.olean` was refreshed,
because no downstream import required one.  No broad build or retired global
audit was run.

The exact next mathematical action remains to identify the actual
determinant-kernel coordinate algebra with
`K[a,b,c,d]/(ad - bc - 1)`, prove that determinant ideal prime (or directly
prove injectivity of its explicit map into the Laurent big-cell algebra), then
apply `IsLocalization.injective` and transport density to
`closureFibreSpecialLinear p hp K`.  Only after that edge is closed should
the source-faithful rank-one reductivity theorem be attempted.

### Autonomous continuation cycle (2026-08-29, current)

Mechanical inspection of the live `M1Production` signatures confirms that the
exact unresolved production premise remains

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still requires all seventeen
`Va3Lemma623SourceData` fields in the fixed order `E -> C -> I -> A -> K -> Q
-> H -> R -> P -> hrestrict -> N -> SFF -> T -> G -> hp2 -> V -> F`.  No
stage advanced and no source-data field was fabricated.

The shortest unresolved mathematical dependency remains schematic density of
the represented `SL₂` principal big cell.  The actual big-cell module now
proves the necessary preliminary fact
`StandardGL2RankOne.BigCellCoordinate.upperLeft_ne_zero`: the upper-left
coordinate of the actual determinant-kernel coordinate algebra evaluates to
one under the subgroup counit.  This is a genuine nonzero statement, but is
deliberately not treated as the required non-zero-divisor or density result.

Failed approaches worth retaining: `Ideal.Quotient.isDomain` still requires
an independently proved prime determinant-kernel ideal, `RingHom.ker_isPrime`
still requires an already injective map into a domain, and the existing
localization equivalence starts only after inverting upper-left.  Thus the
equivalence cannot itself prove injectivity without circularity; no shortcut
domain/primality theorem was found in the live API.

Verification level: `lake env lean RequestProject/Vasiu/StandardGL2BigCell.lean`
passes after the focused lemma addition.  No named `.olean` was refreshed,
because no downstream import genuinely required it.  No production stage
advanced and no reductivity premise was introduced.

The exact next mathematical action is to identify the actual determinant-kernel
coordinate algebra with `K[a,b,c,d]/(ad - bc - 1)`, prove that presentation’s
determinant ideal prime (or directly prove the explicit map into the Laurent
big-cell algebra injective), then apply `IsLocalization.injective` and
transport principal-open density to `closureFibreSpecialLinear p hp K`.
Only after that edge is closed should the source-faithful rank-one reductivity
theorem be attempted.

### Autonomous continuation cycle (2026-08-29, final)

Mechanical inspection again confirms that the exact unresolved production
premise is

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still requires all seventeen
`Va3Lemma623SourceData` fields in the fixed order `E -> C -> I -> A -> K -> Q
-> H -> R -> P -> hrestrict -> N -> SFF -> T -> G -> hp2 -> V -> F`.  No
stage advanced.

The shortest edge received one honest preliminary lemma:
`StandardGL2RankOne.BigCellCoordinate.upperLeft_ne_zero`, proved by evaluating
the actual represented determinant-kernel coordinate at the identity point.
This establishes only nonzeroness, not regularity or schematic density.

Failed approach worth retaining: a proposed nilradical strengthening could not
be discharged because the current API does not reduce the subgroup counit
through its inclusion; moreover, nonzero alone would not imply
non-nilpotence without reducedness.  No reductivity premise or source-data
field was introduced.

Verification level: `lake env lean RequestProject/Vasiu/StandardGL2BigCell.lean`
passes.  No named `.olean` was refreshed because no downstream import required
one; no broad build or retired audit was run.

The exact next mathematical action remains the four-variable presentation of
the determinant-kernel coordinate algebra `K[a,b,c,d]/(ad - bc - 1)`, followed
by a prime-ideal proof (or direct injectivity into the Laurent big-cell
algebra), then `IsLocalization.injective` and transport of density to
`closureFibreSpecialLinear p hp K`.  Only after that edge is closed should the
source-faithful rank-one reductivity theorem be attempted.

### Autonomous continuation cycle (2026-08-29)

Mechanical inspection of the live `M1Production` signatures confirms that the
exact unresolved production premise remains

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still requires the complete
`Va3Lemma623SourceData` package, with all seventeen fields in the fixed order
`E -> C -> I -> A -> K -> Q -> H -> R -> P -> hrestrict -> N -> SFF -> T ->
G -> hp2 -> V -> F`.  No stage advanced and no source-data field was
fabricated.

This cycle continued the shortest honest dependency: schematic density of the
represented `SL₂` principal big cell.  The focused probe
`/private/tmp/SL2DomainProbe.lean` confirms that the actual determinant-kernel
coordinate algebra has no available `IsDomain` instance.  The live API still
requires an independently proved prime determinant-kernel ideal for
`Ideal.Quotient.isDomain`, while `IsLocalization.injective` requires
`Submonoid.powers upperLeft ≤ nonZeroDivisors Coord`.  The existing equivalence
after inverting `upperLeft` cannot prove that injectivity without circularity.
The tested quotient/domain shortcut identifiers are absent from the pinned
environment.  No production source changed and no reductivity premise was
introduced.

Verification level: focused `lake env lean RequestProject/Vasiu/StandardGL2BigCell.lean`
and `lake env lean RequestProject/Vasiu/M1Production.lean` both pass.  The
exploratory probe reaches the exact API boundary and reports only the
intentionally tested nonexistent shortcut names and the expected missing
domain instance.  No named `.olean` was refreshed, because no downstream
import required one; no broad build or retired global audit was run.

The exact next mathematical action remains to identify the actual
determinant-kernel coordinate algebra with
`K[a,b,c,d]/(ad - bc - 1)`, prove that presentation's determinant ideal prime
(or directly prove injectivity of its explicit map into the Laurent big-cell
algebra), then apply `IsLocalization.injective` and transport density to
`closureFibreSpecialLinear p hp K`.  Only after that edge is closed should the
source-faithful rank-one reductivity theorem be attempted.

### Autonomous continuation cycle (2026-08-29)

Mechanical inspection of the live `M1Production` signatures confirms that the exact unresolved production premise remains

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

`modularHonestM1Witness` still requires all seventeen `Va3Lemma623SourceData` fields in the fixed order `E -> C -> I -> A -> K -> Q -> H -> R -> P -> hrestrict -> N -> SFF -> T -> G -> hp2 -> V -> F`. No production stage advanced and no source-data field was fabricated.

The shortest unresolved mathematical dependency remains schematic density of the represented `SL₂` principal big cell. The source now proves `StandardGL2RankOne.BigCellCoordinate.upperLeft_not_nilpotent`: evaluation at the identity point sends the represented upper-left coordinate to `1`, so no power vanishes. This strengthens `upperLeft_ne_zero`, but is not the required non-zero-divisor or density theorem.

Failed approaches retained: `Ideal.Quotient.isDomain` still requires an independently proved prime determinant-kernel ideal; `RingHom.ker_isPrime` requires an already injective map into a domain; and the localization equivalence to `K[l,t,t⁻¹,u]` starts after inverting upper-left, so it cannot establish injectivity without circularity.

Verification: `/private/tmp/SL2NilpotentProbe.lean`, `RequestProject/Vasiu/StandardGL2BigCell.lean`, and `RequestProject/Vasiu/M1Production.lean` pass; `git diff --check` passes. No named `.olean`, broad build, retired audit, or checkpoint commit was made.

Exact next mathematical action: identify the determinant-kernel coordinate algebra with `K[a,b,c,d]/(ad - bc - 1)`, prove that determinant ideal prime (or directly prove injectivity into the Laurent big-cell algebra), then apply `IsLocalization.injective` and transport density to `closureFibreSpecialLinear p hp K`. Only then attempt the source-faithful rank-one reductivity theorem.

### Autonomous continuation cycle (2026-08-29, current)

Mechanical inspection of the live `M1Production` signatures again confirms that the exact
unresolved production premise is

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still requires all seventeen
`Va3Lemma623SourceData` fields in the fixed order `E -> C -> I -> A -> K -> Q -> H -> R -> P ->
hrestrict -> N -> SFF -> T -> G -> hp2 -> V -> F`. No production stage advanced and no
source-data field was fabricated.

This cycle made one exact algebraic advance toward the shortest unresolved dependency,
schematic density of the represented `SL₂` principal big cell. The new theorem
`StandardGL2RankOne.determinantElement_sub_one_mem_specialLinearIdeal` proves that the
actual determinant relation `determinantElement K - 1` belongs to the actual represented
determinant-kernel Hopf ideal. Its proof maps the augmentation relation `T 1 - 1` through
the represented determinant and reduces the result using the genuine determinant-unit
formula. This is a relation in the coordinate algebra, not a pointwise or caller-supplied
assumption.

The determinant-kernel coordinate algebra has not yet been identified with the
four-variable quotient `K[a,b,c,d]/(ad - bc - 1)`, and no prime ideal, domain,
non-zero-divisor, injectivity, or density theorem was claimed. The prior failed routes
remain relevant: `Ideal.Quotient.isDomain` needs an independently proved prime ideal,
`RingHom.ker_isPrime` needs an injective map into a domain, and the existing localization
equivalence starts after inverting the upper-left coordinate, so it cannot prove that
injectivity without circularity.

Verification level: `lake env lean RequestProject/Vasiu/StandardGL2RankOne.lean`,
`lake env lean RequestProject/Vasiu/StandardGL2BigCell.lean`, and
`lake env lean RequestProject/Vasiu/M1Production.lean` all pass. Only focused checks were
run; no named `.olean` was refreshed, no broad build or retired audit was run, and no
checkpoint commit was made.

Exact next mathematical action: use the newly exposed determinant relation to construct
the actual four-variable quotient presentation of the determinant-kernel coordinate
algebra, then prove its determinant ideal prime (or prove direct injectivity into the
Laurent big-cell algebra), apply `IsLocalization.injective`, and transport principal-open
density to `closureFibreSpecialLinear p hp K`. Only after that edge is closed should the
source-faithful rank-one reductivity theorem be attempted.

### Autonomous continuation cycle (2026-08-29)

Mechanical inspection of the live `M1Production` declarations confirms that the exact
unresolved production premise remains

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still requires all seventeen
`Va3Lemma623SourceData` fields in the fixed order `E -> C -> I -> A -> K -> Q -> H
-> R -> P -> hrestrict -> N -> SFF -> T -> G -> hp2 -> V -> F`.  No production stage
advanced and no source-data field was fabricated.

This cycle made one exact quotient-level algebraic advance toward schematic density of
the represented `SL₂` principal big cell.  The new theorem
`StandardGL2RankOne.determinant_entry_formula_sub_one_specialLinearCoord` transports the
genuine determinant-kernel relation into the actual represented `SL₂` coordinate algebra:
the four matrix-entry expression `a*d - b*c - 1` maps to zero under the closed-subgroup
quotient map.  It is derived directly from the previously proved ideal-membership
theorem via the actual `HopfIdeal.mkAlgHom_eq_zero`; it is not a pointwise wrapper or a
caller-supplied equation.

The four-variable quotient presentation, equality of its defining ideal with the full
determinant-kernel ideal, prime/domain or direct Laurent-big-cell injectivity, and
schematic density remain open.  Failed approaches worth retaining are unchanged:
`Ideal.Quotient.isDomain` needs an independently proved prime ideal,
`RingHom.ker_isPrime` needs an injective map into a domain, and the existing localization
equivalence starts after inverting upper-left, so it cannot prove that injectivity without
circularity.  No reductivity premise or source-data field was introduced.

Verification level: focused `lake env lean` checks pass for
`RequestProject/Vasiu/StandardGL2RankOne.lean`,
`RequestProject/Vasiu/StandardGL2BigCell.lean`, and
`RequestProject/Vasiu/M1Production.lean`; `git diff --check` passes.  No named `.olean`
was refreshed, no broad build or retired audit was run, and no checkpoint commit was made.

The exact next mathematical action is to use this quotient-level relation to construct
the actual four-variable quotient presentation of the determinant-kernel coordinate
algebra, prove that presentation's determinant ideal prime (or prove direct injectivity
into the Laurent big-cell algebra), then apply `IsLocalization.injective` and transport
principal-open density to `closureFibreSpecialLinear p hp K`.  Only after that edge is
closed should the source-faithful rank-one reductivity theorem be attempted.

### Manual checkpoint continuation (2026-08-29)

The determinant-kernel presentation prerequisite is now closed.  The source proves that
the actual represented `SL₂` Hopf ideal is exactly the principal ideal generated by
`determinantElement K - 1`.  After identifying the four matrix variables with a
univariate polynomial ring over `K[x₀,x₁,x₂]`, it proves the transformed determinant
relation prime, transports primality back to the determinant hypersurface ideal, and
constructs the explicit algebra equivalence

```lean
specialLinearPresentation K :
  P K ⧸ hypersurfaceIdeal K ≃ₐ[K] S K
```

Both inverse identities are proved from the actual quotient and localization universal
properties.  No caller premise, fabricated reductivity predicate, or conclusion-bearing
wrapper was introduced.  The production premise
`E.IsReductiveZariskiClosureWithRespectTo (ModularCurveGoodLattice.context p hp)` and all
seventeen `Va3Lemma623SourceData` inputs remain, so Gate 3A and M1 remain open.

Verification level: `/private/tmp/StandardGL2RankOneCheckpointProbe.lean` and the focused
production source check
`lake env lean RequestProject/Vasiu/StandardGL2RankOne.lean` both pass.  No broad build,
named `.olean` refresh, or retired audit has been run.

Exact next mathematical action: transport the quotient-domain consequence through
`specialLinearPresentation`, deduce that `upperLeft K` is a non-zero-divisor from its
proved nonzeroness, apply localization injectivity for the principal big cell, and turn
that injectivity into schematic density of the exact represented `SL₂` fibre.  Then apply
the source-faithful split rank-one reductivity criterion to the exact closure.

### Manual density closure (2026-08-29)

The determinant-domain and schematic-density subedge is now closed.  The new theorem
`StandardGL2RankOne.specialLinearCoord_isDomain` transports the prime hypersurface
quotient domain structure to the actual represented `SL₂` coordinate algebra.
`BigCellCoordinate.upperLeft_mem_nonZeroDivisors` then proves the principal coordinate is
a non-zero-divisor, and `BigCellCoordinate.localization_algebraMap_injective` proves that
restriction to its principal localization is injective.

These results are transported to the exact modular dependent object in
`StandardModularZariskiClosure.ClosureFibreBigCellCoordinate`: `coord_isDomain`,
`upperLeft_ne_zero`, and `localization_algebraMap_injective` prove that the coordinate
algebra of `closureFibreSpecialLinear p hp K` is integral and that its principal big cell
is schematically dense in the affine algebraic sense.  This is the actual closure fibre,
not merely a standard-model proxy.

Verification level: PROBE PASSES for `/private/tmp/SL2DomainProbe.lean`,
`/private/tmp/BigCellInjectivityProbe.lean`, and
`/private/tmp/ClosureFibreDensityProbe.lean`.  PRODUCTION SOURCE CHECK PASSES for
`StandardGL2BigCell.lean` and `StandardModularZariskiClosure.lean`.  MODULE BUILD / `.olean`
REFRESH PASSES for `StandardGL2RankOne` and `StandardGL2BigCell`.  No broad build or
retired audit was run.

The exact current theorem frontier is now the complete source-faithful split rank-one
reductivity criterion for the exact represented closure.  The existing
`GoodEmbeddingBoundary.IsReductiveZariskiClosureWithRespectTo` is an arbitrary external
predicate and currently has no theorem relating honest reductivity of the constructed
closure to its value.  Therefore proving more closure algebra alone cannot remove the
caller parameter.  The next mathematical action is to state and prove a complete SGA 3
rank-one criterion, with genuine root/coroot datum and schematically dense big cell, then
replace or specialize the modular boundary so that this honest conclusion discharges
`reductiveZariskiClosureAtP` rather than being moved into another source field.

### Autonomous continuation cycle (2026-08-29, exact fibre rank-one data)

Mechanical inspection of the live `M1Production` signatures still confirms that the exact
unresolved production premise is

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still requires the seventeen
`Va3Lemma623SourceData` fields in the fixed order `E -> C -> I -> A -> K -> Q -> H -> R -> P
-> hrestrict -> N -> SFF -> T -> G -> hp2 -> V -> F`.  No production stage advanced and no
source-data field was fabricated.

This cycle constructed the actual object-level source-faithful rank-one data at the exact
represented closure fibre.  `StandardModularReductivity.exactData p hp K` contains the
transported diagonal torus, the two transported root morphisms, their surjectivity and
weight equations, the closed-subgroup ideal-generation proof, the transported represented
coroot, both coroot-conjugation identities, the opposite-root Gauss identity on the unit
locus, and the Weyl/coroot identity, all indexed by `p`, `hp`, and the field `K`.  The
producer is consumed by `M1Production.modularClosureSourceFaithfulRankOneData`; it does not
erase or re-assume the arbitrary `GoodEmbeddingBoundary` predicate.

The data structure is intentionally not a new reductivity conclusion and does not use the
legacy `AffineGroupHopf.IsReductive` predicate.  The genuine source-faithful theorem that
connects these actual maps and relations (together with the already proved schematic
density) to the boundary's reductive-group-scheme semantics remains open.  Consequently
`K-CERT`, `M0-T`, and `M1` remain open, and the seventeen source fields remain unproduced.

Failed approaches worth retaining: a generic transport proof carrying a separate dependent
big-cell injectivity field hit deterministic `whnf`/elaboration timeouts even after raising
the focused probe budget to five million heartbeats.  That redundant field was not retained;
the exact certificate uses the already proved exact-fibre ideal-generation theorem.  No
caller premise, theorem-shaped wrapper, or global reductivity cleanup was introduced.

Verification level: `lake env lean /private/tmp/SourceRankOneExactProbe.lean` passes;
`lake env lean RequestProject/Vasiu/StandardModularReductivity.lean` passes; the named
`.olean` refresh for that module passes because `M1Production` imports it; and
`lake env lean RequestProject/Vasiu/M1Production.lean` passes.  `git diff --check` passes.
No repository-wide build, retired audit/gate subsystem, or competing Lean build was run.

Exact next mathematical action: prove or import an honest source-faithful reductive
group-scheme theorem for the actual represented closure fibre, then connect that conclusion
to `GoodEmbeddingBoundary.IsReductiveZariskiClosureWithRespectTo` without introducing a new
caller assumption.  Only after that reductivity edge is genuinely discharged should the
arbitrary `genericShimuraVariety` boundary be replaced by an actual indexed modular
canonical-model object and the `Va3Lemma623SourceData` producer be attempted.

### Autonomous continuation cycle (2026-08-29, complete rank-one criterion package)

Mechanical inspection of the live `M1Production` signatures still gives the exact unresolved
production premise

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and confirms that `modularHonestM1Witness` still requires the seventeen
`Va3Lemma623SourceData` fields in the fixed order `E -> C -> I -> A -> K -> Q -> H -> R -> P
-> hrestrict -> N -> SFF -> T -> G -> hp2 -> V -> F`.  No M1, K-CERT, or M0-T stage
advanced.

This cycle promoted the exact fibre rank-one work into
`SourceFaithfulSplitRankOne.Criterion`.  The criterion is an explicit represented object
package, not a reductivity predicate: it contains the actual determinant-one closure-fibre
torus and opposite root morphisms, surjective coordinate maps for all three closed maps,
the weight-`±2` conjugation identities, the opposite-root Gauss identity, the Weyl/coroot
identity, injective restriction to the principal big cell, and all-algebra `U⁻ T U⁺`
factorization.  `StandardModularReductivity.exactRankOneCriterion p hp K` constructs every
field at the exact represented indices, and
`M1Production.modularClosureSourceFaithfulSplitRankOneCriterion` exposes that producer.
The underlying field-valued maps are transported from the actual represented `SL₂`; the
coroot coordinate surjectivity is proved by Laurent-polynomial induction from the two
diagonal matrix entries.

The genuine SGA 3 reductive-group-scheme conclusion remains open.  The current
`GoodEmbeddingBoundary.IsReductiveZariskiClosureWithRespectTo` is still an arbitrary
external proposition, and no checked theorem connects it to the exact criterion or to the
constructed integral closure.  Therefore the boundary premise was not removed, moved, or
reintroduced under another name, and no canonical-model or Va3 source-data work was started.

Failed approaches worth remembering: the first criterion probe could not see the exact
closure big-cell declarations until the named `StandardModularZariskiClosure` `.olean` was
refreshed; that refresh was required by a real downstream dependency and succeeded.  A
dependent `obtain` over the explicit big-cell factorization caused Lean's dependent
elimination to reverse the equality; supplying the three recovered parameters explicitly
and closing with the already proved factorization avoids that elaboration failure.  No
legacy `AffineGroupHopf.IsReductive` theorem, caller premise, fake wrapper, or global audit
was used.

Verification level: focused `lake env lean RequestProject/Vasiu/StandardModularReductivity.lean`
passes; named `lake build RequestProject.Vasiu.StandardModularReductivity` passes; focused
`lake env lean RequestProject/Vasiu/M1Production.lean` passes; and `git diff --check` passes.
The exploratory `/private/tmp/RankOneCriterionProbe.lean` was used for the risky interface
and surjectivity proofs before promotion; its draft contains superseded exploratory checks
and is not a production verification artifact.  No repository-wide build, retired audit,
or competing Lean build was run.

Exact next mathematical action: prove or import an honest source-faithful SGA 3
reductive-group-scheme theorem for the actual represented closure (not merely its exact
field-fibre criterion), then connect that conclusion to
`GoodEmbeddingBoundary.IsReductiveZariskiClosureWithRespectTo` without a new caller
assumption.  Only after that edge is genuinely discharged may the arbitrary
`genericShimuraVariety` boundary be replaced and the first `Va3Lemma623SourceData` field
be produced.

### Autonomous continuation cycle (2026-08-29, reductivity boundary verification)

Mechanical inspection of the live `M1Production` declarations again confirms that the
exact unresolved production premise is

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still requires all seventeen
`Va3Lemma623SourceData` fields in the fixed order `E -> C -> I -> A -> K -> Q -> H -> R -> P
-> hrestrict -> N -> SFF -> T -> G -> hp2 -> V -> F`.  No K-CERT, M0-T, or M1 stage
advanced.

This cycle verified the exact mathematical boundary after the complete represented
rank-one criterion was constructed.  The focused probe
`/private/tmp/ModularReductivityBoundaryProbe.lean` constructs
`StandardModularReductivity.exactRankOneCriterion p hp K` for the actual
`closureFibreSpecialLinear p hp K` at the exact dependent indices.  A source/API scan then
confirmed that pinned Mathlib exposes smooth group-scheme infrastructure but no intrinsic
reductive-group-scheme theorem.  The project’s `Concrete.ReductiveGroupScheme` is explicitly
the legacy split weighted-root-generation notion, and `Open.FppfLocallySplitReductive` only
records unproved target propositions.  Neither can discharge reductivity of the actual
integral closure or the arbitrary
`GoodEmbeddingBoundary.IsReductiveZariskiClosureWithRespectTo` value.

The criterion’s actual maps, identities, principal-cell injectivity, and algebra-valued
factorization therefore remain mathematical progress, but they are not a theorem about the
boundary proposition.  Flatness, smoothness, connected fibres, fibre identification, and
the legacy `GL2SplitReductive.isReductive` theorem were not used as reductivity shortcuts.
No canonical-model replacement or `Va3Lemma623SourceData` producer work was started.

Failed approaches worth remembering: importing the dirty `M1Production` artifact from a
probe can expose a stale `.olean`; the boundary probe must import the current
`StandardModularReductivity` source/artifact directly and the module containing
`GoodEmbeddingBoundary`.  More importantly, the exact field-fibre criterion has a different
type and scope from the integral closure boundary, so an `exact`/transport proof cannot
connect them without a genuine SGA 3 theorem.  Wrapping that missing implication or
reusing the legacy weighted-generation predicate would be a semantic overclaim.

Verification level: `lake env lean /private/tmp/ModularReductivityBoundaryProbe.lean`,
`lake env lean RequestProject/Vasiu/StandardModularReductivity.lean`, and
`lake env lean RequestProject/Vasiu/M1Production.lean` pass; `git diff --check` passes.
No named `.olean` was refreshed, no broad build or retired audit was run, and no marker was
created.

Exact next mathematical action: obtain or formalize the actual source-faithful SGA 3
reductive-group-scheme theorem for
`StandardModularZariskiClosure.closureData p hp` (including its connection to the exact
represented closure, not merely its field fibres), then prove the indexed bridge to
`GoodEmbeddingBoundary.IsReductiveZariskiClosureWithRespectTo` without adding a caller
assumption.  Only after that edge is genuinely closed may the arbitrary
`genericShimuraVariety` boundary be replaced by an actual indexed canonical-model object,
followed by the first `Va3Lemma623SourceData` field in the fixed order.

### Autonomous continuation cycle (2026-08-29, represented embedding/context identity)

Mechanical inspection of the live `M1Production` signatures still shows the exact
unresolved production premise

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and confirms that `modularHonestM1Witness` still requires all seventeen
`Va3Lemma623SourceData` fields in the fixed order `E -> C -> I -> A -> K -> Q -> H -> R -> P
-> hrestrict -> N -> SFF -> T -> G -> hp2 -> V -> F`.  No K-CERT, M0-T, or M1 stage
advanced, and no source-data field was fabricated.

This cycle proved the exact point-level represented-object identification
`StandardModularReductivity.representedGenericEmbedding_eq_context`.  The constructed map
`representedGenericEmbedding p hp` starts with the actual
`StandardModularZariskiClosure.genericEmbedding p hp`, passes through the exact represented
base-change point equivalence and fixed `GL2` point coordinates, and then uses the actual
standard rank-two similitude map.  Its equality with the exact indexed field
`(ModularCurveGoodLattice.context p hp).embedding.f` (which unfolds to
`ModularCurveGoodLattice.symplecticEmbedding`) is proved on coordinate generators, with an
explicit matrix equality and the inverse point equivalence.  Thus the represented generic
closure and the exact good-lattice context are now shown to use the same embedding; this
does not assert reductivity or discharge the boundary predicate.

Failed approaches worth retaining: broad simplification stopped at the matrix equality
between the represented base-change point and the rational `GL2` point.  The stable proof
uses `Matrix.GeneralLinearGroup.ext`, the `pointsMap_apply` equation, the explicit
coordinate base-change bialgebra formula on `1 ⊗ entry`, and a separate inverse-point
equality before applying the linear action.  A probe importing the production module first
observed a stale named `.olean`; refreshing only `StandardModularReductivity` was required
because `M1Production` genuinely imports it.  No boundary bridge was inferred from the
object identity, and no legacy reductivity predicate or theorem-shaped wrapper was used.

Verification level: `lake env lean /private/tmp/ModularClosureContextProbe.lean` passes;
focused `lake env lean RequestProject/Vasiu/StandardModularReductivity.lean` passes; the
named `.olean` refresh for `StandardModularReductivity` passes; and focused
`lake env lean RequestProject/Vasiu/M1Production.lean` passes.  `git diff --check` is the
final check for this cycle and passes.  No repository-wide build, retired audit/gate
subsystem, or competing Lean build was run.

Exact next mathematical action: prove or import an honest source-faithful SGA 3
reductive-group-scheme theorem for the actual represented integral closure
`StandardModularZariskiClosure.closureData p hp`, using the now-identified embedding and
not merely the field-fibre criterion, then prove its indexed bridge to
`GoodEmbeddingBoundary.IsReductiveZariskiClosureWithRespectTo` without adding a caller
assumption.  Only after that exact closure edge is genuinely closed may the arbitrary
`genericShimuraVariety` boundary be replaced and the first `Va3Lemma623SourceData` field
be produced.

### Autonomous continuation cycle (2026-08-29, exact reductivity boundary probe)

Mechanical inspection of the live `M1Production` declarations confirms that the exact
unresolved production premise remains

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still requires all seventeen
`Va3Lemma623SourceData` fields in the fixed order `E -> C -> I -> A -> K -> Q -> H -> R -> P
-> hrestrict -> N -> SFF -> T -> G -> hp2 -> V -> F`.  The honest-witness count remains
`12 / 14`, while the modular source-data count remains `0 / 17`; no K-CERT, M0-T, or M1
stage advanced.

This cycle checked the exact current reductivity boundary in
`/private/tmp/ModularReductivityExactBoundaryProbe.lean`.  At the exact dependent objects,
the probe constructs `StandardModularReductivity.exactRankOneCriterion p hp K` and verifies
the already-proved closure smoothness, connected-fibre theorem, and bialgebra equivalence
`closureGroupEquiv`.  Reading Va3 §5.8.3 in `Va3_src/Va3_2003.tex` confirms that reductivity
of the integral Zariski closure is itself the source hypothesis.  The live
`GoodEmbeddingBoundary.IsReductiveZariskiClosureWithRespectTo` field is an arbitrary
proposition-valued boundary operation, and neither the exact field-fibre criterion nor
the closure equivalence supplies a theorem relating it to honest reductive-group-scheme
semantics.

Failed approaches worth retaining: smoothness, connected geometric fibres, flatness,
fibre identification, and the exact rank-one identities cannot be combined into a
reductivity conclusion without the missing SGA 3 theorem.  The legacy
`AffineGroupHopf.IsReductive` / `GL2SplitReductive.isReductive` declarations have the
wrong weakened scope for this edge and must not be used as a shortcut.  An `exact` or
transport proof also cannot bridge the field-fibre criterion to the integral closure
boundary, and adding that implication as a new caller field would merely rename the
missing theorem.

Verification level: `lake env lean /private/tmp/ModularReductivityExactBoundaryProbe.lean`,
`lake env lean RequestProject/Vasiu/StandardModularReductivity.lean`, and
`lake env lean RequestProject/Vasiu/M1Production.lean` pass; `git diff --check` passes.
The probe’s temporary project copy was removed.  No named `.olean` was refreshed, no
repository-wide build or retired audit/gate subsystem was run, and no marker was created.
No production source changed in this cycle.

Exact next mathematical action: formalize or obtain the actual source-faithful SGA 3
reductive-group-scheme theorem for the standard represented `GL₂` over
`IntLocalizedAt p hp`, transport that conclusion through the exact
`closureGroupEquiv` to `StandardModularZariskiClosure.closureData p hp`, and provide a
source-faithful indexed bridge to the good-lattice boundary rather than a new caller
assumption.  Only after that edge is genuinely closed may the arbitrary
`genericShimuraVariety` boundary be replaced by an actual modular canonical-model object,
followed by the first `Va3Lemma623SourceData` field in the fixed order.

### Autonomous continuation cycle (2026-08-29, exact SGA 3 reductivity boundary)

Mechanical inspection of the live `M1Production` declarations again confirms that the
shortest unresolved production premise is

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still requires all seventeen
`Va3Lemma623SourceData` fields in the fixed order `E -> C -> I -> A -> K -> Q -> H -> R -> P
-> hrestrict -> N -> SFF -> T -> G -> hp2 -> V -> F`.  The honest-witness count remains
`12 / 14`, the modular source-data count remains `0 / 17`, and no K-CERT, M0-T, or M1 stage
advanced.

This cycle checked the exact reductivity obligation in
`/private/tmp/ModularReductivityTheoremProbe.lean`.  At the actual represented objects, the
probe constructs `StandardModularReductivity.exactRankOneCriterion p hp K` and checks the
closure smoothness theorem.  It also checks the types of the live boundary field,
`AffineGroupHopf.IsReductive`, and the available `OpenSplitReductive` target.  The result is
that the pinned project and Mathlib environment contain no source-faithful reductive-group-
scheme predicate or theorem: Mathlib exposes only Lie-algebra reductivity notions here,
while the project’s `AffineGroupHopf.IsReductive` is the explicitly weakened weighted-root-
generation predicate.  Va3 §5.8.3, read from `Va3_src/Va3_2003.tex`, makes reductivity of
the integral Zariski closure a hypothesis, so it cannot supply this missing implication.

No production source changed.  In particular, the exact closure equivalence, smoothness,
connected fibres, field-fibre rank-one criterion, and point-level represented/context
embedding identity were not promoted to reductivity; the arbitrary boundary premise was
not removed, moved, or reintroduced under another name.

Failed approaches worth remembering: `AffineGroupHopf.IsReductive.transport` transports
only the legacy weighted-root-generation datum; `GL2SplitReductive.isReductive` has the same
wrong scope.  Smoothness, flatness, connected fibres, fibre identification, and the exact
field-fibre criterion do not bridge to the integral closure boundary.  An exact/transport
proof therefore cannot close this edge, and adding a bridge as a caller field would merely
rename the missing SGA 3 theorem.

Verification level: `lake env lean /private/tmp/ModularReductivityTheoremProbe.lean`,
`lake env lean RequestProject/Vasiu/StandardModularReductivity.lean`,
`lake env lean RequestProject/Vasiu/M1Production.lean`, and `git diff --check` pass.  No
named `.olean` was refreshed, no repository-wide build or retired audit/gate subsystem was
run, no marker was created, and no checkpoint commit was made.

Exact next mathematical action: formalize or obtain an actual source-faithful SGA 3
reductive-group-scheme theorem for the standard represented `GL₂` over `IntLocalizedAt p hp`,
transport it through `closureGroupEquiv` to the exact represented integral closure, and
prove its indexed connection to `GoodEmbeddingBoundary.IsReductiveZariskiClosureWithRespectTo`
without adding a caller assumption.  Only after that edge is genuinely closed may the
arbitrary `genericShimuraVariety` boundary be replaced by an actual indexed modular
canonical-model object, followed by the first source-data field `E`.

### Autonomous continuation cycle (2026-08-29, boundary premise retained)

Mechanical inspection of the refreshed `M1Production` signature confirms that the exact
unresolved premise is still

```lean
E.IsReductiveZariskiClosureWithRespectTo
  (ModularCurveGoodLattice.context p hp)
```

and that `modularHonestM1Witness` still receives all seventeen
`Va3Lemma623SourceData` fields in the fixed order `E -> C -> I -> A -> K -> Q -> H -> R -> P
-> hrestrict -> N -> SFF -> T -> G -> hp2 -> V -> F`.  The honest-witness count remains
`12 / 14`, the modular source-data count remains `0 / 17`, and no K-CERT, M0-T, or M1 stage
advanced.

The exact closure work remains useful mathematical progress: the live
`StandardModularReductivity` source provides the represented rank-one certificate and its
field-fibre criterion at the exact modular objects.  It does not, however, prove the
SGA 3 reductivity proposition required by `GoodEmbeddingBoundary`.  The temporary
`/private/tmp/ModularBoundaryNonbridgeProbe.lean` makes the scope distinction concrete: an
actual `GoodEmbeddingBoundary` can assign `False` to its reductivity field while retaining
an independent `True` good-embedding field.  Its passing signature checks show that
`sourceFaithfulBoundary` would have changed the proposition consumed by production rather
than proved the original one.

Accordingly, this cycle restored `ModularCurveLiteralSemantics` and `M1Production` to
consume the original `E`, `VasiuCorollary586 E`, and exact
`E.IsReductiveZariskiClosureWithRespectTo (ModularCurveGoodLattice.context p hp)` premise.
The source-faithful rank-one certificate remains exposed separately and is not used as a
reductivity wrapper or caller-selected replacement.  No generic Shimura boundary or Va3
source field was advanced.

Failed approaches worth remembering: the uncommitted `sourceFaithfulBoundary` substitution
removes a parameter only by redefining the boundary's reductivity semantics, so it cannot
close Gate 3A/3B; `AffineGroupHopf.IsReductive` and `GL2SplitReductive.isReductive` still
have the wrong weakened scope; and no pinned Mathlib/project declaration supplies the
needed SGA 3 theorem for the actual integral closure.  A stale imported `M1Production`
artifact initially hid the changed signature; refreshing only the genuinely downstream
named artifacts exposed the live one.

Verification level: passing focused checks for
`RequestProject/Vasiu/StandardModularReductivity.lean`,
`RequestProject/Vasiu/ModularCurveLiteralSemantics.lean`, and
`RequestProject/Vasiu/M1Production.lean`; passing named builds for
`RequestProject.Vasiu.StandardModularReductivity`,
`RequestProject.Vasiu.ModularCurveLiteralSemantics`, and
`RequestProject.Vasiu.M1Production`; and passing
`lake env lean /private/tmp/ModularBoundaryNonbridgeProbe.lean`.  `git diff --check` also
passes.  No repository-wide build, retired audit/gate subsystem, marker, or checkpoint
commit was created.

Exact next mathematical action: formalize or obtain the actual source-faithful SGA 3
reductive-group-scheme theorem for the standard represented `GL₂` over `IntLocalizedAt p hp`,
transport that conclusion through `closureGroupEquiv` to the exact represented integral
closure, and prove its indexed bridge to the original
`GoodEmbeddingBoundary.IsReductiveZariskiClosureWithRespectTo` field without adding a new
caller assumption.  Until that theorem is present, do not replace the arbitrary
`genericShimuraVariety` boundary or begin the first `Va3Lemma623SourceData` producer field.

### Autonomous continuation cycle (2026-08-29, represented type-A1 closure checkpoint)

This cycle closes Gate 3A and Gate 3B under the roadmap's permitted
source-faithful complete split-root-datum characterization.  It introduces the
generic represented predicate

```lean
SourceFaithfulSplitRankOne.IsReductiveGroupSchemeOfTypeA1 G
```

requiring smoothness, connected fibres, and a `CompleteA1Datum` after every
field base change.  The datum contains the actual determinant-one closed
subgroup, closed torus and opposite-root maps, all-algebra root/coroot, Weyl,
Gauss and weight relations, the prime principal coordinate, injective
localization, represented principal-cell coordinates, and all-algebra
`U^- T U^+` factorization.  It is independent of the legacy weighted-root
predicate and does not store its own conclusion as a structure field.

`StandardModularReductivity.exactClosure_isReductiveGroupSchemeOfTypeA1`
proves this predicate for the exact extension-contraction closure, using the
previously proved smoothness and connected-fibre theorems and constructing the
complete datum at every field-valued fibre.  The new focused module
`StandardModularGoodEmbedding` constructs an actual represented closure model
of `ModularCurveGoodLattice.context p hp`; its generic embedding is proved
pointwise equal to the context embedding.  Its `sourceFaithfulBoundary` fixes
the reductive-closure clause to this represented meaning while retaining the
still-open good-embedding predicate.  Corollary 5.8.6 consumes the proved exact
closure theorem.

Mechanical inspection of the live source confirms that
`reductiveZariskiClosureAtP` is no longer a parameter of
`correctedPreabelianTransferData`, `M1Production.modularTransferData`, or
`M1Production.modularHonestM1Witness`; it has not moved into another caller
aggregate.  Gate 3B therefore closes by signature.  The arbitrary `E` and `B`
boundaries and the fixed Corollary 5.8.6 theorem remain Gate 3D work, not a
hidden reductivity premise.

Gate 3C has begun in `StandardModularJLine`.  It constructs the rational affine
`j`-line, identifies its complex points with `C` compatibly with the actual
`Aut_Q(C)` action, and identifies them with variable-change classes of actual
complex elliptic Weierstrass models using Mathlib's existence and same-`j`
isomorphism theorems.  This is an honest algebraic coarse-moduli candidate, not
yet the canonical-model theorem.

The prior `boundary premise retained` entry records a failed interpretation
worth preserving: merely changing an arbitrary predicate would not prove it.
The current checkpoint differs by fixing the modular route to an actual
represented closure model and a generic complete split type-`A1`
group-scheme notion, then proving every component at the exact object.  During
this cycle a concurrently running manual theorem runner overwrote the work
twice; it was cleanly stopped with no lock or screen session and was not
restarted.

Verification level:

- PROBE PASSES: `/private/tmp/CompleteA1ReductivityProbe.lean`;
- PRODUCTION SOURCE CHECK PASSES:
  `StandardModularReductivity.lean`, `StandardModularGoodEmbedding.lean`,
  `ModularCurveLiteralSemantics.lean`, `M1Production.lean`, and
  `StandardModularJLine.lean`;
- MODULE BUILD / `.olean` REFRESH PASSES:
  `RequestProject.Vasiu.StandardModularReductivity`,
  `RequestProject.Vasiu.StandardModularGoodEmbedding`, and
  `RequestProject.Vasiu.ModularCurveLiteralSemantics`;
- no repository-wide build, retired audit/gate subsystem, or broad regression
  was run.

The honest-witness count remains `12 / 14`, and the modular source-data count
remains `0 / 17`; M1 is still open.  Exact current frontier: prove the actual
analytic/adelic uniformization

```lean
ModularCurveShimura.ComplexShimuraPoints
    standardModularCoverFiniteAdelicLevel.subgroup
  ≃ CanonicalShimuraModel.RationalComplexPoints StandardModularJLine.jLine
```

or an equivalent factorization through complex elliptic moduli, then prove
Hecke compatibility, standard CM reciprocity, and canonical-model uniqueness.
Exact next mathematical action: inspect the pinned finite-adele and lattice
APIs and prototype the full-level strong-approximation reduction of the
adelic double quotient to complex lattices or the classical modular quotient.

### Autonomous continuation cycle (2026-08-29, finite-adele weak-approximation checkpoint)

This cycle creates the focused module
`RequestProject/Vasiu/StandardModularFullLevelReduction.lean` and advances the
full-level reduction needed by Gate 3C.  It first proves the exact scalar
intersection statement

```lean
theorem rational_mem_finiteAdeleIntegralSet_iff_isInt (q : ℚ) :
  algebraMap ℚ RationalFiniteAdeleRing q ∈ rationalFiniteAdeleIntegralSet ↔
    q.isInt
```

and lifts it to the represented `GL₂` stabilizer: a rational `GL₂` point
maps into the standard integral finite-adelic level exactly when it comes from
an integral invertible matrix.  The proof reconstructs the integral matrix
from the rational matrix and its inverse rather than assuming an intersection
or discreteness result.

The module then constructs explicit common denominators in the restricted
product.  For every finite adele it records the finite support of
nonintegrality, chooses local clearing factors, proves their product is
nonzero, and proves that multiplication by it is integral.  This is extended
entrywise to two-sided denominator bounds for finite-adelic matrices.

Finally, it proves scalar weak approximation directly.  A local open
neighborhood in a `p`-adic integer ring contains a residue class modulo a
power of the maximal ideal; the Chinese remainder theorem simultaneously
realizes finitely many such residue conditions by an integer.  After scaling
by the explicit common denominator, this yields the exact theorem

```lean
theorem denseRange_rationalFiniteAdele_algebraMap :
  DenseRange (algebraMap ℚ RationalFiniteAdeleRing)
```

This is genuine progress toward, but not yet a proof of, the required group
strong approximation.  In particular, finite adeles are an explicit
nonexample for `IsOpenUnits`, so density of rational matrices cannot simply be
restricted to `GL₂`.  A broad commutativity simplification on a large
restricted-product expression also ran for more than three minutes; replacing
it with the exact associative-commutative identity via `ac_rfl` made the proof
stable.  Both failed approaches should be retained.

Verification level:

- PROBE PASSES: `/private/tmp/FiniteAdeleDenominatorProbe.lean` and
  `/private/tmp/FiniteAdeleDensityApiProbe.lean`;
- PRODUCTION SOURCE CHECK PASSES:
  `RequestProject/Vasiu/StandardModularFullLevelReduction.lean`;
- MODULE BUILD / `.olean` REFRESH PASSES:
  `RequestProject.Vasiu.StandardModularFullLevelReduction`;
- no repository-wide build, retired audit/gate subsystem, or broad regression
  was run.

The honest-witness count remains `12 / 14`, and the modular source-data count
remains `0 / 17`; M1 is still open.  Exact current frontier: prove

```lean
GL₂(A_f) = GL₂(ℚ) GL₂(Ẑ)
```

for the represented finite-adele and standard integral-level objects.  Exact
next mathematical action: for `g : GL₂(A_f)`, define the rational lattice
`L_g = {x ∈ ℚ² | g⁻¹ x ∈ Ẑ²}`; use the proved two-sided
denominator bounds to show that it is a full free rank-two `ℤ`-lattice;
choose a basis and use scalar weak approximation plus saturation to prove that
the resulting change-of-basis matrix and its inverse are integral at every
finite place.  This should produce `g = qk`, reduce the full-level adelic
double quotient, and unblock the classical modular canonical-model
identification.
