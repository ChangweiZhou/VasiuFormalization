# Discarded-evidence burn-down, round 1

Round scope: remove one concentrated defect class — *evidence-erasing binders*
— without adding any mathematical content, any new endpoint, or any status
upgrade.

The authority for every number below is Lean's `Environment`/`Expr`, via
`RequestProject/Audit/EnvironmentGates.lean`.  No count in this document comes
from a regular expression over source text.

---

## 1. Making the measurement meaningful

The pre-existing Gate G5 (`gateG5Modules`) is purely syntactic: it reports
`let x := v; b`, `(fun x => b) v` and `letFun v (fun x => b)` whenever the bound
variable does not occur in `b` and `v` was not inlined into `b`.  It was scoped
to `coreModules` plus registered public endpoints, where it reported **0**
findings.

Running the *same* detector over every `RequestProject.*` module (excluding
`RequestProject.Scratch` and `RequestProject.Audit`) gives:

```text
G5, whole project, unfiltered: 32896 findings
```

That number is not a defect count.  Its distribution is:

| binder | count | origin |
| --- | ---: | --- |
| `have/λ a._@._internal._hyg.0` | 19986 | elaborator-internal constant-function redexes |
| `have/λ i` | 12006 | matrix-literal / `Finset` congruence elaboration |
| everything else | 904 | mixture |

So **over 97 %** of the raw findings are elaboration artefacts that no author
wrote, and the remainder is further inflated because one source `have` can be
duplicated many times inside an elaborated proof term (a single
`have h2` in `BasedSl2StringSumData.positionSubmodule_eq_span_singleton`
accounts for 72 raw findings on its own).

### Architectural repair of the measurement

Rather than hand-triaging 32 896 findings, the gate itself was repaired.
`EnvironmentGates.lean` now also implements

```lean
Moonenv.authoredDiscardedEvidence   -- Expr + Meta
Moonenv.gateG5AuthoredModules       -- Gate G5a
Moonenv.projectModules              -- whole-project scope
```

Gate **G5a** keeps a discarded binding only when

1. the binder name is user-written — `!n.hasMacroScopes && !n.isInternal` — so
   it corresponds to a `have` / `let` / `set … with` an author actually typed;
   and
2. the bound value is a **proof**, i.e. `isProp (← inferType v)`, so the finding
   is genuinely *evidence* that was computed and then erased rather than a
   discarded data abbreviation;

and it deduplicates per `(declaration, binder name)`, so one finding is one
source site.  Severity is `error` inside `coreModules` or on a registered
public endpoint, `warning` elsewhere, `info` under
`@[moonenv_discarded_ok "reason"]`.

`RequestProject/Audit/GateReport.lean` now imports every project module so that
`projectModules` really sees the whole repository.

```text
G5, whole project, unfiltered          : 32896
G5a, authored + proof-typed            :   138
G5a, deduplicated per source site      :    63   ← the burn-down baseline
```

---

## 2. Violations at the start of the round

**Total at start: 63** (all `warning`; 0 `error`, because none of the 63 lies in
`coreModules` or on a registered public endpoint).

### By file

| module | sites |
| --- | ---: |
| `Conditional.IntegralChevalleyRootStrings` | 12 |
| `Conditional.EndLieTraceKillingData` | 8 |
| `Verified.Sl2StringSumRecovery` | 6 |
| `Verified.Sl2StringPositionRecovery` | 5 |
| `Verified.CommutingPolynomialProjectors` | 4 |
| `Verified.TruncatedExponential` | 2 |
| `Verified.SeparatedSpectrumProjectors` | 2 |
| `Verified.FactorialUnitBinomial` | 2 |
| `Conditional.HenselianFactorTransitivity` | 2 |
| `Conditional.EtaleAwayBaseChange` | 2 |
| 18 further modules | 1 each |

### By idiom class

| class | sites | description |
| --- | ---: | --- |
| `SET_WITH` | 18 | `set x := v with h` where the naming equation `h` is never used |
| `RFL_DECOR` | 2 | `have h : X = X := rfl`, generated for documentation only |
| `PLAIN_HAVE` | 43 | an intermediate `have`/`let` proved and then not consumed |

### Load-bearing vs decorative

All 63 are **decorative by construction**: G5a only fires when the bound proof
occurs neither as a variable in the body nor inlined into it, so by definition
the elaborated proof term does not depend on it.  None of the 63 was a
load-bearing hypothesis being silently dropped from a *statement*; that failure
mode is Gate G4's, and G4 currently reports 0 findings.

Accordingly, no hypothesis was strengthened and no theorem statement was
touched in this round, in line with the round rule *"do not invent stronger
hypotheses merely to make the evidence syntactically used"*.

---

## 3. The cluster repaired in this round

**Chosen cluster: `SET_WITH` — unused `set … with h` naming equations.**

It is the largest single coherent idiom (18 of 63 sites, 29 %), it is uniform
across six files, and the repair is exact: dropping the `with h` clause removes
the erased evidence while leaving the abbreviation `x := v` — and hence the
whole proof — unchanged.

Sites repaired (one line each):

| file | lines | binders |
| --- | --- | --- |
| `RequestProject/Conditional/CanonicalCompletedAdjacentAction.lean` | 185 | `hE` |
| `RequestProject/Conditional/EndLieTraceKillingData.lean` | 84, 85, 147, 148, 348, 371, 379 | `hX`, `hY`, `hX`, `hY`, `hT'`, `hcomm_XU`, `hcomm_XT` |
| `RequestProject/Conditional/EtaleAwayBaseChange.lean` | 121, 122 | `hs'`, `hT` |
| `RequestProject/Conditional/HenselianFactorTransitivity.lean` | 126 | `hO_def` |
| `RequestProject/Conditional/IntegralChevalleyRootStrings.lean` | 168–171, 229, 230 | `hσ`, `hτ`, `hq`, `hr`, `hqi`, `hrj` |
| `RequestProject/Verified/SectionedQuadraticNormalization.lean` | 128 | `hnf` |

Total diff: 18 lines changed, 0 lines of mathematics added or removed.

The cluster is fixed **completely**: after the repair, Gate G5a reports no
`SET_WITH`-class site anywhere in the repository.

---

## 4. Gate regression

| | count |
| --- | ---: |
| starting G5a violations | 63 |
| fixed | 18 |
| new | 0 |
| **net violations closed** | **18** |
| remaining G5a violations | 45 |

Error-severity violations were 0 before and 0 after; the whole G5a population is
warning-severity, so the gate run continues to pass.  Total gate findings moved
`167 → 149` (the other 104 are unchanged G0/G1/G3/G8/G9 informational entries).

### Remaining 45 sites, by class

| class | sites |
| --- | ---: |
| `RFL_DECOR` | 2 |
| `PLAIN_HAVE` | 43 |

The largest remaining concentrations are
`BasedSl2StringSumData.positionSubmodule_eq_span_singleton` (6),
`ChevalleyRootHomomorphismFormulaData.*` (6),
`Sl2StringPositionRecovery` (5) and
`polynomialAtEnd_commute_of_commute` (4).  They are left for a later round;
this round deliberately repaired one cluster only.

---

## 5. Verification

```bash
lake build
```

```text
info: RequestProject/Audit/GateReport.lean:268:0: semantic gates: 0 violations,
      149 findings recorded in AUDIT/gate_report.md
Build completed successfully (8302 jobs).
```

```bash
./scripts/run_semantic_gates.sh
```

```text
  gates: PASS
info: RequestProject/Audit/GateTests.lean:222:0: semantic gate regression suite: 22 expectations met
info: RequestProject/Audit/GateReport.lean:268:0: semantic gates: 0 violations, 149 findings recorded in AUDIT/gate_report.md
```

```bash
rg -n --glob '*.lean' '\bsorry\b|\badmit\b|^axiom\b|unsafe|implemented_by' \
  RequestProject --glob '!Scratch/**'
```

Only prose occurrences of the word `sorry` inside docstrings
(`RequestProject/Examples.lean`, `RequestProject/Foundations/NoetherianTopology.lean`,
`RequestProject/Verified/AffineEtaleLocus.lean`,
`RequestProject/Verified/LocalKummerPresentation.lean`,
`RequestProject/Verified/GaloisPropagation.lean`,
`RequestProject/Conditional/CompletedRawTerminalComparison.lean`), each of the
form "no `sorry`".  No `sorry`/`admit` term, no `axiom` declaration, no
`unsafe`, no `implemented_by`.

---

## 6. Status

No mathematical content was added, no endpoint was created or upgraded, and no
status claim changed in this round.

```text
The Moonen layer remains a compiled blueprint.
The trivial model demonstrates semantic trivializability of the abstract layer.
The toy model demonstrates only that the framework can express nontrivial
predicates.
No intended Shimura-theoretic semantic instance has been constructed.
```
