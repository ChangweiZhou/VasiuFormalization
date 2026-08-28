# Semantic gate self-audit 1 — auditing the audit machinery

This document records the first audit **of the gate layer itself**.  The gates
are now load-bearing governance infrastructure for this repository, so gate
metadata that misdescribes the implemented checks is itself a project defect.

Nothing in this round changes any mathematical statement of the project.

---

## 0. Dated reconciliation note (added 2026-08-08)

The measurements recorded below are **historical**: they are the counts of the
run that produced this document, and they are deliberately left unedited.
Three different numbers appear in the repository's history, and they are three
different measurements, not a contradiction:

```text
45 = count under the *old* G5a deduplication key (binder name only);
59 = count immediately after this gate self-audit (new key, panicking runner);
60 = count reported by the cluster-2 status files (one further authored-binder
     class introduced by cluster 2, still on the panicking runner);
current panic-free post-cluster-2 count = N = 70.
```

The last number is the first **authoritative** one: every earlier run emitted
Lean metaprogram panics (`PANIC at Lean.Meta.whnfEasyCases …: loose bvar in
expression`) inside Gate G5a while `lake build` still exited `0`, so its counts
were produced by a run in which the detector silently dropped candidates.  See
`SEMANTIC_GATE_PANIC_AUDIT.md` for the panic, its cause and its repair.

The step 60 → 70 is not new debt.  Class by class it is: 7 classes withdrawn,
6 classes added, and one authored `have` (`h1` in
`BasedSl2StringSumData.positionSubmodule_eq_span_singleton`) split into its 12
elaborated instantiations, because values that mention an enclosing binder are
now typed in the correct local context instead of being dropped by a failing or
panicking `inferType`.  The itemised comparison is in
`SEMANTIC_GATE_PANIC_AUDIT.md` §7.  Baseline for the second burn-down is
therefore `70`; see `DISCARDED_EVIDENCE_BURNDOWN_2.md`.

After that second burn-down the panic-free count is `41`
(`0 violations, 41 warnings, 112 informational`); that checkpoint is frozen in
`PANIC_FREE_GATE_BASELINE_41.md`.  A third burn-down then took it to `3`
(`0 violations, 3 warnings, 112 informational`); see
`DISCARDED_EVIDENCE_BURNDOWN_3.md`.  The live figure is `3` classes; all three
were then adjudicated as nondefects and registered `@[moonenv_discarded_ok "…"]`,
so they appear in the live report as *informational* findings carrying their
reasons (`0 violations, 0 warnings, 113 informational`); see
`HYGIENE_TARGET_H_CLOSURE.md`.

---

## 1. Mismatches found

| # | defect | evidence |
| --- | --- | --- |
| 1 | `PROJECT_STATUS.md` claimed the gate report showed "0 violations, **0 warnings**" | `AUDIT/gate_report.md` reported `violations: 0`, `warnings: 45` |
| 2 | the generated gate catalogue described G6/G7/G8 as "case splits load-bearing" / "suppressions must be justified" / "toy instances may never upgrade an endpoint" | the implementations are, respectively, the `rfl` whitelist (`gateG6G7`), projection-proof disclosure (`gateG6G7`), and scope-in-types (`gateG8`) |
| 3 | the catalogue advertised a case-split gate that did not exist anywhere in the implementation | no gate function inspected branch structure; the Claim 5.9.2 erasure was a *manual* audit (`AUDIT/claim592_erasure.md`) |
| 4 | a trivial-model certificate was only required to be *registered*; nothing checked that it exercises the endpoint | two of the six registered certificates did not contain their endpoint's constant at all (`trivialModel_conclusion_reduces`, registered for `preabelian_integralCanonicalModel_from_goodCover_p_ge_5`, was the `Iff.rfl` reduction lemma) |
| 5 | G5a deduplicated by `(declaration, binder name)` and the specification called the result "one finding = one source site" | two distinct source `have`s in one declaration may share a binder name; the claim was not valid |
| 6 | nothing prevented the catalogue from listing a gate under a nonexistent or recycled identifier | the catalogue and the runner were two independent hand-maintained lists |

---

## 2. Exact repairs

### 2.1 Authoritative status corrected

`PROJECT_STATUS.md` now reads

```text
H — machine-enforced but not yet closed:
0 error-severity violations, 59 warning-severity G5a findings.
```

Hygiene is explicitly **not** called complete.  (The number is 59 rather than 45
because the G5a key was strengthened in §2.5 below; see §3.)

### 2.2 Catalogue corrected

`Moonenv.gateCatalogue` in `RequestProject/Audit/EnvironmentGates.lean` — the
generating Lean code, not the markdown output — now describes the actual
implementations:

| gate | catalogue entry now | implementing code |
| --- | --- | --- |
| G0 | registry + exactly one classification + no "proved" metadata on blueprints | `gateG0` |
| G1 | trivial-model / uninstantiated-signature classification cap | `gateG1G2` |
| G2 | certificate obligation **and certificate linkage** | `gateG1G2`, `certificateLinkage` |
| G3 | caller-selected semantic `Prop` fields in structures | `gateG3Modules` |
| G4 | explicit arguments must occur in the elaborated value | `gateG4` |
| G5 | discarded computations (syntactic) | `gateG5Modules` |
| G5a | authored discarded proof-typed binders (whole project) | `gateG5AuthoredModules` |
| G6 | `rfl` proofs of endpoints must be whitelisted | `gateG6G7` |
| G7 | projection proofs must be disclosed | `gateG6G7` |
| G8 | registered scope restrictions must occur in the statement | `gateG8` |
| G9 | source record and transcription status | `gateG9` |
| G10 | axiom hygiene (+ shell artefacts) | `gateG10` / `axiomReport` |
| G11 | decorative case splits (new) | `gateG11` |

`SEMANTIC_GATE_SPECIFICATION.md` was updated to match.

### 2.3 New gate G11 — case branches / branch evidence must be load-bearing

`G11` is a **new** identifier; `G6` was not overloaded.

`Moonenv.gateG11` walks the elaborated proof of every registered public
endpoint and recognises applications of `match` auxiliaries, recursors and
`I.casesOn`.  A case analysis with at least two branches is reported when

1. the conclusion of the motive, after stripping its binders and the branch
   hypotheses (`motiveConclusionIsUniform`), does not mention the discriminant
   or its indices — so all branches inhabit the same type;
2. no branch mentions any of its own binders (`branchSkeleton`) — the
   branch-local evidence introduced by `cases`/`rcases` is erased; and
3. all branch skeletons are syntactically (hence α-)equal — every branch calls
   the same theorem with the same surviving arguments.

Regression fixtures in `RequestProject/Audit/GateTests.lean`:

| fixture | expectation | result |
| --- | --- | --- |
| `decorativeThreeWaySplit` | three-way split, same theorem in every branch, evidence erased | detected (error) |
| `distinctBranchProofs` | branches invoke genuinely different theorems | not detected |
| `branchEvidenceUsedInOneBranch` | branch-local evidence used in a branch | not detected |

**The Claim 5.9.2 precedent.**  The three-way case split of
`VasiuICM.moonen_claim_5_9_2_corrected` recorded in `AUDIT/claim592_erasure.md`
had exactly the shape G11 detects: `cases` on `C.case`, the branch evidence
introduced and discarded, and the same generic theorem applied in all three
branches.  That split was removed by hand in an earlier round, so G11 finds
nothing there today — the endpoint's elaborated proof no longer contains a case
analysis.  The fixture `decorativeThreeWaySplit` is the same idiom, reproduced
so that the detection capability is regression-tested rather than asserted.

### 2.4 Trivial-model certificate registration strengthened

`Moonenv.certificateLinkage`, used by G2 for **both** trivial-model
certificates and intended-instance registrations, now requires a registered
certificate `c` for endpoint `E` to

1. exist in the environment,
2. have a proposition type, and
3. contain the constant `E` in its **elaborated value**.

A declaration `theorem fakeCertificate : True := trivial` tagged for an
unrelated endpoint is therefore a violation
(fixture `Moonenv.Fixtures.fakeCertificate`); so is a non-propositional
registration (`dataCertificate`); a certificate that really applies its
endpoint passes (`realCertificate`).

This is a *linkage* check only.  It proves that the certificate genuinely
exercises the advertised endpoint.  It does **not** prove that the trivial model
is a semantically correct interpretation of the endpoint's signatures.

Consequences in the repository: three registrations were repaired in
`RequestProject/Audit/TrivialMoonenModel.lean`.

| endpoint | previously registered | now registered |
| --- | --- | --- |
| `preabelian_integralCanonicalModel_from_goodCover_p_ge_5` | `trivialModel_conclusion_reduces` (an `Iff.rfl` reduction lemma that never mentions the endpoint) | `trivialModel_fromGoodCover_endpoint`, which applies the endpoint to the trivial model |
| `goodHodgeCover_classicalAdjoint` | `trivialCover` (data, not a proposition) | `trivialModel_classicalAdjoint_endpoint : Nonempty (GoodHodgeCoverData …)`, proved by applying the endpoint |
| `goodHodgeCover_simpleFactors_to_product` | `trivialProductCover` (data, not a proposition) | `trivialModel_productCover_endpoint`, likewise |

The three remaining registrations already satisfied the new requirement.

### 2.5 G5a counting claim repaired (Option A + honest wording)

The deduplication key is now

```text
(declaration, binder name, Expr.hash of the bound proof, Expr.hash of its type)
```

and the count is described everywhere as **deduplicated authored-binder
classes**, a conservative proxy for the number of source sites, never as an
exact source-site count.  Both the preferred stronger key (Option A) and the
honest wording (Option B) were applied.

### 2.6 Gate self-consistency regression

`Moonenv.gateRunners` is now the single source of truth for which gates exist:
`runGatesOn` executes exactly that table, and `Moonenv.implementedGateIds` is
derived from it.  Two checks were added:

* `RequestProject/Audit/GateTests.lean` fails elaboration unless the published
  catalogue lists exactly the implemented identifiers, in the same order,
  without duplicates — and unless every finding produced by a gate run carries
  an identifier from that list;
* `RequestProject/Audit/GateReport.lean` repeats both checks before writing the
  report.

---

## 3. Current counts

Regenerated by `./scripts/run_semantic_gates.sh` (exit 0):

```text
violations (error): 0
warnings:           59
informational:      112
total findings:     171
```

Per gate (err / warn / info):

| gate | G0 | G1 | G2 | G3 | G4 | G5 | G5a | G6 | G7 | G8 | G9 | G10 | G11 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| err | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| warn | 0 | 0 | 0 | 0 | 0 | 0 | 59 | 0 | 0 | 0 | 0 | 0 | 0 |
| info | 15 | 16 | 8 | 56 | 0 | 0 | 0 | 0 | 0 | 7 | 10 | 0 | 0 |

The regression suite reports `29 expectations met` plus the catalogue
self-consistency check over 13 identifiers.

**Why 59 and not 45.**  The old key merged, inside a single declaration, every
discarded binder sharing a name.  The new key separates binders whose proof
terms differ.  The whole increase is concentrated in two declarations whose
proofs discard a repeatedly-named binder at different instantiations, most
visibly `VasiuICM.BasedSl2StringSumData.positionSubmodule_eq_span_singleton`
(11 classes named `h2`).  45 and 59 are therefore two different measurements of
the same repository, not a regression: the old number was an undercount of
binder classes, the new number is an overcount of source sites.  Neither is an
exact source-site count, which is why the metric is now named honestly.

---

## 4. Limitations of each heuristic gate

| gate | what it cannot do |
| --- | --- |
| G0 | classification is registry metadata; it cannot verify that a classification is *deserved*, only that exactly one is present and that blueprint metadata does not overclaim. |
| G1 | detects *susceptibility* to trivialization only through registered signatures and registered trivial models; an endpoint over an unregistered abstract signature is invisible to it. |
| G2 | the linkage check is syntactic on the elaborated value: it proves the certificate mentions the endpoint, not that the model interprets the signature faithfully. A certificate could invoke the endpoint in a discarded position. |
| G3 | name-based (`Is…`/`Has…`) plus bare-`Prop`/witness-pair structure; a caller-selected predicate named otherwise (e.g. `goodAt`) is not flagged. |
| G4 | "occurs in the elaborated value" is not "is load-bearing": an argument may occur only in an erased or trivially-consumed position. Instance-implicit arguments are never reported. |
| G5 | purely syntactic; dominated by elaborator noise when run outside the semantic core, which is why G5a exists. |
| G5a | counts deduplicated authored-binder classes, which both over- and under-counts source sites (§2.5); it cannot see a `have` whose value the elaborator inlined, and it treats all proof-typed binders alike regardless of why they were written. |
| G6 | recognises `rfl`/`Eq.refl`/`Iff.refl`/`HEq.refl` as the head of the value; a definitional-equality proof routed through another lemma is not recognised. |
| G7 | recognises projections and structure-field applications at the head of the value only. |
| G8 | searches the type, the values of the definitions it mentions and the field types of the structures it mentions; a restriction hidden behind further indirection is not found. |
| G9 | records provenance; it cannot check a transcription against a text that is not in the repository, which is why `verbatim` is refused outright. |
| G10 | `#print axioms` cannot detect semantic vacuity: a blueprint endpoint is axiom-clean and may still say nothing about Shimura varieties. |
| G11 | a conservative *sufficient* criterion: branches equal only up to definitional unfolding, branches whose evidence is consumed proof-irrelevantly, and decorative splits nested below a non-uniform motive are not reported. It inspects public endpoints only. |

---

## 5. Verification

```bash
lake build RequestProject.Audit.GateTests     # regression suite: 29 expectations met
lake build RequestProject.Audit.GateReport    # 0 violations, 171 findings
./scripts/run_semantic_gates.sh               # exit 0
lake build                                    # whole project
```

Regenerated artefacts: `AUDIT/gate_report.md`, `AUDIT/gate_report.json`,
`AUDIT/axiom_report.md`, `AUDIT/source_scan.txt`.

`RequestProject/MinimalCore.lean` and `ARISTOTLE_SUMMARY.md` were not modified.
