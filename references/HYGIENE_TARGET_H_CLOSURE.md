# Target H — closure as a repository-hygiene target

Date of the run recorded here: 2026-08-09.
Toolchain: `leanprover/lean4:v4.28.0` (`lean-toolchain`).

This document records **what was closed, and what was emphatically not.**

---

## 0. The one-paragraph statement

```text
H — closed as a repository-hygiene target:
0 unsuppressed errors, 0 unsuppressed warnings.
Remaining semantic assumptions are Target O/M items and are disclosed as
informational findings.
```

Target H being closed says nothing about the mathematics.  It says that the
machine-checkable hygiene conditions of `SEMANTIC_GATE_SPECIFICATION.md` are
satisfied, and that every residual heuristic finding carries an explicit,
machine-readable reason.

---

## 1. The closure criterion (also recorded in `PROJECT_STATUS.md`)

Target H may be marked **closed** only if the panic-free generated report has

```text
0 errors
0 warnings
```

Informational findings are allowed **if and only if** they are
classified/disclosed items with machine-readable reasons:

* a Gate G3 field justification (`moonenv_semantic_field_justification`);
* a Gate G5/G5a suppression payload (`moonenv_discarded_ok`), which the gate
  prints under `suppressed authored-discarded finding:`;
* a positive disclosure (G6 whitelist, G7 projection kind, G8 scope constant,
  G9 source record, G2 certificate check), i.e. a finding whose content is "this
  required disclosure is present".

A finding may never be silenced without its reason travelling with it.  "H
closed" is **not** "all mathematics proved".

---

## 2. What was done in this round

No mathematical proof was edited in order to satisfy a gate.

The three declarations that Gate G5a still reported were individually
adjudicated and registered with declaration-specific reasons in
`RequestProject/Audit/DiscardedSuppressions.lean` (attached retroactively, so the
mathematical modules stay frozen — this is exactly the declaration-site
`@[moonenv_discarded_ok "…"]` annotation applied from outside):

| declaration | classification |
| --- | --- |
| `VasiuICM.HodgeTwoTierTensorComparison.toHodgeMixedTensorActionComparison` | elaborator false positive: `hLie` is genuinely consumed by `hLie.symm ▸ targetPackage`; the elaborated motive inlines the equality and leaves a bound copy the traversal reads as unused |
| `VasiuICM.HodgeSeparatedTensorComparison.toHodgeMixedTensorActionComparison` | same false positive, in the separated interface |
| `VasiuICM.Conditional.nonidentity_actsBySwap_under_selectedProductEquiv` | load-bearing source binder: the first `hq_sq` is shadowed by a second `have` of the same name and retrieved later by `‹ρ q * ρ q = 1›`; deletion was tested and broke the proof |

The gate was strengthened at the same time so that the suppression is *visible*:

* `Moonenv.suppressionSuffix` appends every registered reason to the finding's
  message under the line `suppressed authored-discarded finding:` (G5 and G5a);
* the markdown renderer emits multi-line messages inside the table cell with
  `<br>`, so the reason really appears in `AUDIT/gate_report.md`; the JSON report
  carries the same payload with escaped newlines;
* the regression fixtures `Moonenv.Fixtures.unsuppressedDiscardedBinder` and
  `Moonenv.Fixtures.justifiedDiscardedBinder` in
  `RequestProject/Audit/GateTests.lean` pin

  ```text
  unsuppressed discarded source binder -> warning/error;
  justified discarded_ok               -> informational with reason.
  ```

  A suppression that dropped its payload, or that deleted the finding instead of
  downgrading it, fails the build.

---

## 3. Live verification

```text
bash scripts/run_semantic_gates.sh      exit 0
rg -n 'PANIC|loose bvar|lean_panic_fn' AUDIT/build.log     no matches
lake build                              succeeds
```

Generated `AUDIT/gate_report.md` §2:

```text
* violations (error): 0
* warnings: 0
* informational: 113
```

(The count stood at `115` at the moment of closure.  It later fell to `113`
because the cheap-cluster source-type repair described in
`ARCHITECTURE_INVERSION_CHEAP_CLUSTER_REPORT.md` eliminated two G3
detached-predicate findings outright.  No gate, fixture or catalogue entry was
removed; the error and warning counts are unchanged at zero.)

Gate regression suite: 30 expectations met, plus the panic-regression fixtures,
the G5a suppression fixtures and the cluster-1/2/3 and cheap-cluster guards.

---

## 4. The three distinctions that must not be conflated

### 4.1 Closed hygiene

Machine-enforced and now closed.  There is no unsuppressed gate error or
warning; every residual finding is informational and carries a reason.  This is
a property of the *repository*, not of the mathematics: it means no endpoint
hides a semantic-vacuity pattern of a kind the gates can detect, and no
disclosure required by the specification is missing.

### 4.2 Open honesty / source-type fidelity

**Open.**  A Gate G3 justification means "known and disclosed", *not*
"source-type faithful".  Many registered semantic signatures still contain types
that cannot denote the source objects they are named after — for example an
`AE.3` layer with

```text
LocalAffineGroup : Type + Group
coordinateRing   : Subring …
```

and no structural relation saying the group is represented by that coordinate
ring, a `SchematicClosure : Set AmbientGL` that is not a schematic closure of an
affine group scheme, and a residual-preabelian package whose normalizations,
levels and models are arbitrary types carrying caller-selected geometric
predicates.  Only `HodgeCoverTheory` has been audited systematically for
source-type fidelity so far.  The global field-by-field census is
`GLOBAL_SOURCE_TYPE_CENSUS.md`.

Closing H does **not** close this.

### 4.3 Open actual mathematics

**Open.**  Target M is untouched.  No actual Shimura-theoretic instance has been
constructed; the Moonen layer remains a compiled blueprint, the trivial model
still demonstrates semantic trivializability of the abstract layer, and no
Moonen endpoint was added or strengthened in this round.

---

## 5. Reopening condition

Target H reverts to open the moment the panic-free generated report shows a
single unsuppressed error or warning, or a suppression without a payload.  Both
conditions are enforced by the build: the runner fails closed on gate violations
and on Lean metaprogram panics, and the suppression fixtures fail if a reason
stops being printed.
