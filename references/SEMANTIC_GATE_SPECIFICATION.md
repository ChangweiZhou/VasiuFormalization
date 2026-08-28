# Semantic gate specification

This document specifies the machine-enforced semantic gates of this repository
(Phase 0 of the recovery plan).  The gates are implemented in Lean
metaprogramming over the `Environment` and over elaborated `Expr` trees:

| file | role |
| --- | --- |
| `RequestProject/Audit/Attributes.lean` | attributes and the persistent registry |
| `RequestProject/Audit/EnvironmentGates.lean` | the gate implementations |
| `RequestProject/Audit/Registry.lean` | classification of the actual public surface |
| `RequestProject/Audit/GateTests.lean` | pass/fail regression fixtures |
| `RequestProject/Audit/GateReport.lean` | the runner; fails the build on violations |
| `scripts/run_semantic_gates.sh` | CI entry point |

No gate uses a regular expression over source text as its authority.  The only
string-level checks are on *public metadata* (docstrings, registry payloads),
which is itself the object being audited.

## The three closure targets

Nothing in this repository may be reported as "complete" without naming which
target is meant.

* **Target H — hygiene closure.**  No hidden semantic-vacuity pattern in public
  endpoints; no unexplained bare proposition fields; no discarded load-bearing
  computations; no reflexive or conclusion-equivalent interfaces; no unreviewed
  projection-only or `rfl` theorem presented as mathematics.
* **Target O — honesty closure.**  Public theorem names match their formal
  scope; source statements are transcribed and matched; corrected statements are
  distinguished from the original publications; every theorem is classified;
  build and axiom claims are reproducible; scope restrictions live in types.
* **Target M — mathematical closure.**  The abstract signatures are instantiated
  by actual Shimura data, algebraic groups, reflex fields, integral models and
  integral canonical models, and the Moonen-facing endpoints are applied to
  those objects.  **Target M is open.**

## Classification vocabulary (Gate G0)

Every public endpoint carries `@[moonenv_public_endpoint]` and exactly one of:

| attribute | meaning |
| --- | --- |
| `@[moonenv_blueprint_endpoint]` | a specification of proof obligations: the statement is quantified over abstract semantic signatures whose meaning the caller supplies. Not a theorem about Shimura varieties. |
| `@[moonenv_verified_endpoint]` | verified mathematics about concrete objects, with no uninstantiated semantic signature. |
| `@[moonenv_external_interface]` | an exact interface to a named external theorem. |
| `@[moonenv_toy_instance]` | a toy model. Never a Shimura-theoretic instantiation. |

Supporting registry attributes:

| attribute | payload | purpose |
| --- | --- | --- |
| `@[moonenv_semantic_signature]` | — | marks a structure as an abstract semantic signature |
| `@[moonenv_intended_instance E]` | endpoint name | registers a concrete intended instantiation of `E` |
| `@[moonenv_trivial_model E]` | endpoint name | registers a trivial (`PUnit`/`True`) model of `E`'s signatures |
| `@[moonenv_load_bearing x y]` | argument names | those arguments must occur in the proof term |
| `@[moonenv_projection_adapter "…"]` | disclosure kind | discloses a projection proof |
| `@[moonenv_rfl_whitelist "…"]` | reason | permits a definitional-equality proof |
| `@[moonenv_semantic_field_justification "…"]` | justification | whitelists a structure's semantic `Prop` fields |
| `@[moonenv_discarded_ok "…"]` | reason | audit-only suppression of Gates G5/G5a; the reason is printed with the downgraded finding |
| `@[moonenv_source_type_status S "…"]` | status + reason | source-type fidelity status of a semantic signature (governance metadata; see `GLOBAL_SOURCE_TYPE_CENSUS.md`) |
| `@[moonenv_scope_const c]`, `@[moonenv_scope_five_le_p]` | — | required scope restrictions |
| `@[moonenv_source_record "doc" "§" "status"]` | — | source fidelity record |

Attributes may be attached retroactively (`attribute [...] Foo.bar`), which is
how `Registry.lean` classifies the frozen mathematical modules without editing
them.  `RequestProject/Audit/DiscardedSuppressions.lean` and
`RequestProject/Audit/SourceTypeCensus.lean` do the same for the G5a
suppressions and for the source-type census.

### Source-type fidelity statuses (not a gate)

`@[moonenv_source_type_status S "…"]` records whether the Lean *type* of a
semantic notion can denote the source object it is named after.  `S` ranges over
`Moonenv.sourceTypeStatuses`: `TYPE_EXACT`, `TYPE_FAITHFUL_BLUEPRINT`,
`SOURCE_INDEXED_BUT_UNDER_TYPED`, `DETACHED_SEMANTIC_PREDICATE`,
`BARE_PROP_PLACEHOLDER`, `CONCLUSION_EQUIVALENT_INTERFACE`.  The generated
report ends with a table of the status of every registered semantic signature
(`Moonenv.sourceTypeCensusSection`), printing `UNCLASSIFIED` for any signature
the census has not reached.  This is informational governance metadata: it
changes no severity and proves nothing.  In particular a Gate G3 justification
means "known and disclosed", **not** "source-type faithful".

## The gates

### G0 — public endpoint registry

Fails when a registered public endpoint has no classification or more than one,
when a classified declaration is not registered as a public endpoint, or when a
blueprint endpoint's docstring advertises it as proved or resolved.

### G1 — trivial-model susceptibility

For every public endpoint the gate determines whether the statement is
quantified over a registered semantic signature.  Then:

* signature present and no registered intended instance ⇒ the endpoint must be
  classified `blueprint`;
* a registered trivial model ⇒ any classification stronger than `blueprint`
  fails; with `blueprint` the certificate is displayed in the report;
* signature present and no trivial-model certificate yet ⇒ warning.

So: *trivializable + advertised as mathematics = failure; trivializable +
explicitly blueprint = honest but incomplete.*

### G2 — certificate obligation and certificate linkage

`verified_endpoint` over a semantic signature requires a registered
`@[moonenv_intended_instance]` companion.  Intended-instance and trivial-model
registrations must point at existing public endpoints.

Registration alone is not enough.  For every registered trivial-model
certificate or intended instance `c` of an endpoint `E`, the gate additionally
requires that

1. `c` exists in the environment,
2. the type of `c` is a proposition, and
3. the constant `E` occurs in the **elaborated value** of `c`.

So a declaration such as

```lean
theorem fakeCertificate : True := trivial
```

tagged as a certificate for an unrelated endpoint is a violation.  This is a
linkage check only: it proves that the certificate genuinely exercises the
advertised endpoint, **not** that the model is semantically correct.  Endpoints
that produce data rather than a proof are certified by the corresponding
inhabitation statement (`Nonempty …`), proved by applying the endpoint.

### G3 — semantic `Prop` field detector

For structures in the audited semantic core, the gate reports

* bare `Prop` fields (caller-selected meaning),
* fields that are witnesses of a bare `Prop` field of the same structure,
* fields defining a named semantic predicate (`Is…`/`Has…` returning `Prop`).

A structure with `@[moonenv_semantic_field_justification "…"]` is whitelisted:
its findings appear as informational entries carrying the justification.  This
does not assert that the field is harmless; it records why it is still abstract.

Ordinary hypotheses about independently defined objects are *not* flagged; see
the passing fixture `Moonenv.Fixtures.LegitimateHypotheses`.

### G4 — hypothesis and evidence usage

Traverses the elaborated value of each public endpoint and reports explicit
arguments that occur neither in the value nor in the types of the other
arguments.  Instance-implicit arguments are never reported.  A finding is an
error exactly when the argument is registered `@[moonenv_load_bearing]`.

### G5 — discarded computation detector

Reports `let x := v; b`, `(fun x => b) v` and `letFun v (fun x => b)` where the
bound variable does not occur in `b` **and** the value `v` was not inlined into
`b`.  The second condition prevents false positives from Lean's zeta-expanding
`let` tactic: a duplicated computation is not a discarded one.  Errors for
public endpoints (unless `@[moonenv_discarded_ok "reason"]`), warnings inside
the audited core.

### G5a — authored discarded-evidence detector

G5 is purely syntactic, so run over the whole repository it is dominated by
elaboration noise: constant-function beta redexes and zeta-expanded hygienic
binders emitted by `simp`, `decide`, matrix literals and `Finset` congruence
lemmas.  A raw whole-project G5 run yields 32 896 findings, of which only 138
come from binders the author actually wrote, and those 138 collapse to 63
source sites once duplicate occurrences of one `have` are merged.

G5a is the precise gate.  It keeps a discarded binding only when

1. the binder name is user-written (`!n.hasMacroScopes && !n.isInternal`), and
2. the bound value is a **proof** (`isProp (← inferType v)`),

and it deduplicates per

```text
(declaration, binder name, hash of the bound proof, hash of its type)
```

The resulting number is a count of **deduplicated authored-binder classes**: a
conservative proxy for the number of source sites, *not* an exact source-site
count.  Two distinct source `have`s in one declaration that share a binder name
and elaborate to structurally identical proofs of identical types still merge
(undercount); conversely, one source `have` that the elaborator duplicates at
different instantiations is counted once per instantiation (overcount).  The
earlier `(declaration, binder name)` key was documented as giving "one finding =
one source site"; that claim was withdrawn in `SEMANTIC_GATE_SELF_AUDIT_1.md`,
where the key was strengthened and the baseline recomputed.

Scope is every `RequestProject.*` module except
`RequestProject.Scratch` and `RequestProject.Audit`.  Severity is `error` inside
`coreModules` or on a registered public endpoint, `warning` elsewhere, and
`info` when the declaration carries `@[moonenv_discarded_ok "reason"]`.

#### Justified suppression must carry its payload

A `moonenv_discarded_ok` justification downgrades a G5a finding; it never
deletes it, and the finding is emitted with the registered reason appended:

```text
authored discarded evidence: `let hLie` is proved and never used
suppressed authored-discarded finding:
<reason>
```

If several `moonenv_discarded_ok` attributes are attached to one declaration,
*all* reasons are printed, one per line (`Moonenv.suppressionSuffix`).  In
`AUDIT/gate_report.md` the line breaks are rendered as `<br>` inside the table
cell, so the justification really appears in the generated report and a
suppressed finding is never indistinguishable from a silently disabled gate.
The same payload is carried in `AUDIT/gate_report.json` with the newlines
escaped.

The regression fixtures `Moonenv.Fixtures.unsuppressedDiscardedBinder` and
`Moonenv.Fixtures.justifiedDiscardedBinder` pin both halves of this behaviour:
an unsuppressed authored discarded binder is a warning/error carrying no
suppression payload, and a justified one is informational *with* its reason.
The suppressions currently in force are collected in
`RequestProject/Audit/DiscardedSuppressions.lean` and discussed in
`HYGIENE_TARGET_H_CLOSURE.md`.

### G6 — `rfl` classification

`rfl`/`Eq.refl`/`Iff.refl`/`HEq.refl` proofs of public endpoints must be
whitelisted with a reason.  The gate does not ban `rfl`; it prevents `rfl` from
being misrepresented.

### G7 — projection-proof disclosure

A public endpoint whose elaborated value is a projection, a chain of
projections, or a direct application of a structure field must be disclosed as
one of `adapter`, `interface projection`, `packaging theorem`,
`mathematical theorem`.

### G8 — scope-in-types

Registered scope restrictions must occur in the *statement*, not merely in the
docstring.  The gate searches the endpoint's type, the values of the definitions
it mentions, and the field types of the structures it mentions, for

* the restriction `5 ≤ _` (`@[moonenv_scope_five_le_p]`), and
* required constants such as `ClassicalAdjointFactorization`
  (`@[moonenv_scope_const]`), which carries the nonempty-finite-product and
  classical-Dynkin restrictions in its type.

### G9 — source fidelity

Every public endpoint needs a `@[moonenv_source_record]` with a document
identifier, a section/theorem number, and a transcription status in
`verbatim`, `checked paraphrase`, `primary text unavailable`.  While
`Moonenv.moonenPrimaryTextAvailable = false` — that is, while Moonen §5 is not
in the repository — the status `verbatim` is refused outright.

### G10 — reproducible build and axiom report

The runner regenerates `AUDIT/axiom_report.md` from `CollectAxioms` and fails on
any non-foundational axiom (in particular `sorryAx`).  The script additionally
checks the presence of `lake-manifest.json`, the pinned toolchain, the CI
script and this specification, and writes the exact source scan.

`#print axioms` is retained but is explicitly **unable to detect semantic
vacuity**: a blueprint endpoint is axiom-clean and may still say nothing about
Shimura varieties.  Only Gate G1 speaks to that.

#### Panic freedom is part of reproducibility

A Lean metaprogram panic (`panic!`, e.g. `PANIC at Lean.Meta.whnfEasyCases …:
loose bvar in expression`) prints to stderr, returns a default value and lets
elaboration continue.  `lake build` can therefore exit `0` while a gate ran on
corrupted intermediate data, so **an exit code of zero is not sufficient** for
a report to be authoritative.

The reproducibility obligation of G10 consequently includes:

* every gate must be *total* on arbitrary environment expressions — no gate may
  hand an expression with loose bound variables to a `MetaM` routine
  (`inferType`, `whnf`, `forallTelescope`, typeclass resolution).  A gate may
  be incomplete (skip a candidate with a documented reason); it may not be
  partial (panic);
* `scripts/run_semantic_gates.sh` scans `AUDIT/build.log` for `PANIC at`,
  `loose bvar in expression` and `lean_panic_fn` after the build step and
  **fails closed** (`status=1`, `semantic gate runner PANIC detected`) if any
  of them occurs, whatever Lake's exit code was;
* a gate report produced by a panicking run may not be quoted as an
  authoritative count.

The historical panic, its cause and its repair are recorded in
`SEMANTIC_GATE_PANIC_AUDIT.md`; the panic-regression fixtures live in
`RequestProject/Audit/GateTests.lean`.

### G11 — case branches and branch evidence must be load-bearing

The elaborated proof of a public endpoint may not contain a *decorative* case
split.  Walking the proof term, the gate recognises applications of `match`
auxiliaries, recursors and `I.casesOn`, and reports a case analysis with at
least two branches when all of the following hold:

1. the conclusion of the motive, reached after stripping its binders and the
   branch hypotheses, does not mention the discriminant or its indices, so every
   branch inhabits the same type;
2. no branch uses any of its own binders — in particular the branch-local
   evidence introduced by `cases`/`rcases` occurs nowhere in the branch body;
3. all branch bodies are then syntactically (hence α-)equal: every branch calls
   the same theorem with the same surviving arguments.

This is a conservative *sufficient* criterion for the split carrying no
proof-theoretic weight, not a semantic equivalence checker: branches that agree
only up to definitional unfolding, or that consume their evidence through a
proof-irrelevant coercion, are not reported.  Severity is `error`, `info` under
`@[moonenv_discarded_ok "reason"]`.

G11 is a *new* identifier.  It does not reuse G6, which is and always was the
`rfl` whitelist/classification gate; the stale catalogue entry that advertised
G6 as a case-split gate was a documentation defect, repaired in
`SEMANTIC_GATE_SELF_AUDIT_1.md`.

The manual precedent is `AUDIT/claim592_erasure.md`: the former three-way case
split of `VasiuICM.moonen_claim_5_9_2_corrected` had exactly this shape.  That
split was removed by hand before G11 existed, so the gate finds nothing there
today; the fixture `Moonenv.Fixtures.decorativeThreeWaySplit` reproduces the
idiom and is detected.

## Gate self-consistency

The runner table `Moonenv.gateRunners` is the single source of truth for which
gates exist: `runGatesOn` executes exactly that table and
`Moonenv.implementedGateIds` is derived from it.  The regression in
`RequestProject/Audit/GateTests.lean` fails the build unless the published
`Moonenv.gateCatalogue` lists exactly those identifiers, in the same order and
without duplicates, and the report generator additionally refuses any finding
emitted under an identifier outside that list.  A gate therefore cannot be
advertised under a nonexistent or recycled identifier.

## Running the gates

```bash
./scripts/run_semantic_gates.sh
```

The script exits nonzero on any unsuppressed violation, regression failure, or
missing artefact.  Equivalent manual invocation:

```bash
lake build RequestProject.Audit.GateTests RequestProject.Audit.GateReport
```

## Regression fixtures

`RequestProject/Audit/GateTests.lean` contains audit-only fixtures that must
pass or fail each gate, including a legitimate proposition field, a bare
proposition paired with its witness, an unused theorem argument, a typeclass
argument that must not be flagged, a disclosed projection adapter, an
undisclosed projection presented as mathematics, a legitimate `rfl`, and a
semantic `rfl` overclaim.  The module asserts the expected findings and fails
elaboration if a gate stops detecting a defect class.

The fixtures added with the gate self-audit are:

| fixture | expectation |
| --- | --- |
| `realCertificate` | trivial-model certificate invoking its endpoint — passes G2 |
| `fakeCertificate` | `True := trivial` tagged for an endpoint — fails G2 |
| `dataCertificate` | registered certificate that is not a proposition — fails G2 |
| `decorativeThreeWaySplit` | three branches, same theorem, evidence erased — fails G11 |
| `distinctBranchProofs` | branches invoking different theorems — passes G11 |
| `branchEvidenceUsedInOneBranch` | branch-local evidence used — passes G11 |

## Round metric

The only tracked metric is

```text
net gate violations closed.
```

Lines, theorem counts, build jobs and "percentage complete" are not progress.
