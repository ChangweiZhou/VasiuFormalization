# Panic-free gate baseline — `0 / 41 / 112`

Date of this checkpoint: 2026-08-08.

> **Superseded as the live figure (same day).**  This document remains the
> frozen record of the `41` checkpoint and of the runner that produced it.  A
> third burn-down has since taken the panic-free count to
> `0 violations, 3 warnings, 112 informational`; see
> `DISCARDED_EVIDENCE_BURNDOWN_3.md`.  Current-status prose quotes `3`.

This document freezes the current **authoritative** semantic-gate measurement.
It exists because the repository has accumulated several different G5a figures
produced by different detectors, some of them by a runner that was panicking
while `lake` still exited `0`.  Only the numbers recorded here are live.

## 1. Runner version / provenance

| item | value |
| --- | --- |
| toolchain | `leanprover/lean4:v4.28.0` (`lean-toolchain`) |
| Mathlib | pinned by `lake-manifest.json` |
| parent commit of this checkpoint | `3e83189259cbe81d6ef0d41a91a376379e0dd7b2` |
| shell runner | `scripts/run_semantic_gates.sh`, sha256 `e71091f5be7664308a878e5eaa75bd3a972b2c87072af2e51add1ac90130c681` |
| gate implementation | `RequestProject/Audit/EnvironmentGates.lean`, sha256 `94c491caeb6297483d226129ca6e2d7c400110d08e20f22c5715bcb3692fe0d5` |
| report generator | `RequestProject/Audit/GateReport.lean` |
| regression suite | `RequestProject/Audit/GateTests.lean` (30 expectations met) |

The runner is *fail-closed* on Lean metaprogram panics: it greps
`AUDIT/build.log` for `PANIC at`, `loose bvar in expression` and
`lean_panic_fn`, and exits nonzero on a match, because such a run's report is
not authoritative (`SEMANTIC_GATE_PANIC_AUDIT.md`).

## 2. The frozen numbers

```text
0 errors
41 warnings
112 informational findings
```

Exact observed runner output:

```text
== Building the project, the gate regression suite and the gate report ==
  gates: PASS
info: RequestProject/Audit/GateTests.lean:519:0: semantic gate regression suite: 30 expectations met
info: RequestProject/Audit/GateReport.lean:268:0: semantic gates: 0 violations, 153 findings recorded in AUDIT/gate_report.md
== Panic scan (fail closed on Lean metaprogram panics) ==
  ok      no Lean metaprogram panic in AUDIT/build.log
exit 0
```

and `AUDIT/gate_report.md` §2:

```text
* violations (error): 0
* warnings: 41
* informational: 112
```

`rg -n 'PANIC|loose bvar|lean_panic_fn' AUDIT/build.log` has **no matches**.

All 41 warnings are emitted by gate **G5a**; every other gate is `0 / 0 / n`.

## 3. What the number 41 is, and what it is not

G5a remains a **deduplicated authored-binder-class proxy**, not a source-site
count:

* it counts one class per `(declaration, binder, type)` key whose binder name is
  user-written and whose bound value is a proof that the body never uses;
* one authored `have` may be *duplicated* by the elaborator into several
  classes (13 such duplications were classified in
  `DISCARDED_EVIDENCE_BURNDOWN_2.md`);
* conversely a `have` whose value the elaborator inlined is invisible to it.

So 41 is a conservative, machine-reproducible upper-bound-flavoured proxy, and
it must not be reported as "41 source defects".

## 4. Historical sequence

```text
45  = pre-self-audit historical count;
59  = immediate post-self-audit count;
60  = later pre-panic-fix count;
70  = first authoritative panic-free G5a baseline;
41  = post-burn-down-2 panic-free count;
 3  = post-burn-down-3 panic-free count (added after this checkpoint).
```

The steps `45 → 59` and `59 → 60` are detector/key changes plus one added
authored binder; `60 → 70` is the panic repair (values that previously could not
be typed are now seen); `70 → 41` is the second burn-down.  Older reports keep
their own dated figures and have not been rewritten.

## 5. Target status

**Target H remains open.**  Hygiene is machine-enforced but not closed: at this
checkpoint there are 0 error-severity violations and 41 warning-severity G5a
classes; after round 3 there are 3.

Target M (mathematics) is likewise unchanged and open: the Moonen layer remains
a compiled blueprint and no Shimura-theoretic instance has been constructed.
