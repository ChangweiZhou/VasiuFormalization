## USER OVERRIDE — GLOBAL AUDIT SUBSYSTEM RETIRED

The user has explicitly retired the repository-wide semantic audit/report
subsystem. This is a binding project constraint.

DO NOT recreate, restore, invoke, or replace any of the following without a
new explicit user request:

- `AUDIT/gate_report.md`, `AUDIT/gate_report.json`, or an equivalent global report;
- `scripts/run_semantic_gates.sh` or an equivalent whole-project semantic harness;
- `RequestProject.Audit.Registry` or an equivalent global endpoint registry used
  to force repository-wide elaboration;
- repository-wide or audit-root `lake build` calls for administrative certification;
- any freshness requirement that blocks mathematical work on a global report.

Required development discipline:

1. proof exploration uses `/private/tmp/*Probe.lean`;
2. ordinary verification uses `lake env lean` on a probe or focused module;
3. a focused named `.olean` build is allowed only when downstream imports genuinely require it;
4. R6/R7 regressions are reserved for the corresponding mathematical milestone;
5. no broad build or global semantic report may run automatically.

Project progress is determined by the mathematical roadmap, source ledger,
TASK_STATE, theorem dependencies, and focused Lean checks. A global audit
artifact is not a milestone and is not a prerequisite for continuing work.


### Clarification: focused guards remain allowed

Focused `RequestProject/Audit/*Guards.lean` and narrow audit regression files are
allowed and remain part of the repository. They are ordinary focused tests.

The retired subsystem is specifically the global aggregation/report layer:
`RequestProject.Audit.Registry`, `GateReport`, `GateTests`,
`scripts/run_semantic_gates.sh`, and generated `AUDIT/gate_report.*`.

Do not recreate a global aggregator that imports all focused guards.
