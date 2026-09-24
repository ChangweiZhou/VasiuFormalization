# Project layout and working conventions

This file is a map of the repository.  It is descriptive: it records what is
where and how to work on it, and makes no claim about the mathematical status
of any individual result (that is the job of the docstrings, of
`docs/SOURCE_LEDGER.md`, of `TASK_STATE.md`, and of the focused audit guards in
`RequestProject/Audit/`).

## Directory map

All Lean sources live under `RequestProject/` (1099 modules, counted 2026-09-24) and
are built by the single `lean_lib` declared in `lakefile.toml` with the glob
`RequestProject.+`, so *every* file in the tree is a build target.

| directory | modules | role |
| --- | --- | --- |
| `RequestProject/` (top level) | 26 | the abstract framework (`Framework.lean`, `Main.lean`), bridge/descent/tensor interfaces, and the `Moonen*Core` source-transcription cores |
| `RequestProject/Vasiu/` | 363 | the Vasiu programme: modular pilot, carriers, productions, Target M spine and M1 endpoint |
| `RequestProject/Conditional/` | 240 | results proved *from named hypotheses* corresponding to the source's dependency ledger; the corrected ICM predicates, pro-étale and extension-property machinery, and the corrected AE.3 / P2 work |
| `RequestProject/Verified/` | 152 | unconditional mathematics: statements proved from Mathlib with no project-specific hypotheses supplied by the caller |
| `RequestProject/Crystalline/` | 86 | crystalline / Dieudonné / `p`-divisible-group infrastructure |
| `RequestProject/Concrete/` | 73 | concrete carriers: represented affine group schemes, Hopf algebras, lattices, quotient/patching algebra |
| `RequestProject/Audit/` | 59 | focused guards and regression files checked *inside* Lean (no global aggregator; see `AGENTS.md`) |
| `RequestProject/External/` | 43 | vendored external Lean developments (`External/FLT/`) |
| `RequestProject/Foundations/` | 22 | general topology/commutative-algebra preliminaries |
| `RequestProject/Open/` | 7 | statements deliberately left open, recorded as targets |
| `RequestProject/Scratch/` | 28 | API audits and over-claim regressions; kept as evidence, not part of the critical path |

**`RequestProject/Main.lean` is not the endpoint of the Vasiu programme** (audit N14).
It transitively imports 165 modules, none of them under `RequestProject/Vasiu/`; its
theorems are abstract categorical statements over arbitrary categories (audit N01, N02),
not statements about schemes.  The programme's critical path runs through
`RequestProject/Vasiu/`: the Target M spine (`Vasiu/TargetMSpine.lean`, 136 modules in
its import closure; the corrected target `Vasiu/TargetMSourceFaithful.lean`, 139) and the
M1 endpoint (`Vasiu/M1Production.lean`, 330).  A module not reachable from these is not
by itself a defect, but it *is* the right place to look when asking what has been built
and not yet wired in.

This is not hypothetical.  On 2026-08-23 an import audit found that the whole
source-correct quotient-indexed reduced AE.3 chain
(`AE3RepresentedGlobalClosedEmbedding`,
`AE3QuotientIndexedGlobalAmalgamation`, `AE3RootCoverQuotientIndexedGlobal`)
was imported by nothing outside itself, so none of its results reached
`RequestProject/Vasiu/TargetMSpine.lean`.  Run the audit before assuming a
chain is wired in:

```sh
grep -rln "RequestProject.Conditional.<module>" --include="*.lean" RequestProject/
```

The connecting edge is now
`RequestProject/Vasiu/TargetMAE3QuotientIndexedBridge.lean`.

## Documentation

* `docs/VASIU_FULL_FORMALIZATION_ROADMAP.md` — the work-package plan (P0–P8)
  and the frozen final goal.
* `docs/SOURCE_LEDGER.md` — source identifiers and per-edge status.
* `docs/AE3_P2_*_PROGRESS_REPORT.md` — the two narrow P2 progress reports.
* `docs/P2_STATUS.md` — the current P2 frontier, maintained as work proceeds.
* `TASK_STATE.md`, `CURRENT_FRONTIER.md` (first section only), `PROJECT_STATUS.md` —
  the current checkpoint.  The global gate report (`AUDIT/gate_report.*`) is retired
  (`AGENTS.md`).

## Build conventions (agile, no whole-project builds)

The full library is expensive to build from cold and a handful of modules in
the corrected-AE.3 chain are individually expensive.  Work module by module:

```sh
# build exactly one module and its dependencies
lake build RequestProject.Conditional.AE3RepresentedQuotientComulRange
```

Rules of thumb used in this repository:

* never launch a bare `lake build` while iterating — it schedules every module
  in the tree, including the expensive frontier ones, and several heavy
  elaborations then run concurrently and compete for memory;
* run at most one expensive module build at a time, in the background, with
  its log redirected to a file, and check the log rather than restarting;
* prefer editing/auditing a module against the already-built `.olean`s of its
  dependencies, and re-check with a targeted build;
* keep new files small.  A module that needs
  `set_option maxHeartbeats` far above the default is a candidate for
  splitting, not for a larger budget.
