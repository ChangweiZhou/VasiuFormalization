# Project layout and working conventions

This file is a map of the repository.  It is descriptive: it records what is
where and how to work on it, and makes no claim about the mathematical status
of any individual result (that is the job of the docstrings, of
`docs/SOURCE_LEDGER.md`, and of the audit gates in `AUDIT/`).

## Directory map

All Lean sources live under `RequestProject/` (569 modules at the time of
writing) and are built by the single `lean_lib` declared in `lakefile.toml`
with the glob `RequestProject.+`, so *every* file in the tree is a build
target.

| directory | modules | role |
| --- | --- | --- |
| `RequestProject/` (top level) | 26 | capstone (`Main.lean`), the framework/bridge/descent/tensor interfaces, and the `Moonen*Core` source-transcription cores |
| `RequestProject/Verified/` | 133 | unconditional mathematics: statements proved from Mathlib with no project-specific hypotheses supplied by the caller |
| `RequestProject/Conditional/` | 186 | results proved *from named hypotheses* corresponding to the source's dependency ledger; this is where the corrected AE.3 / P2 work lives |
| `RequestProject/Concrete/` | 57 | concrete carriers: represented affine group schemes, Hopf algebras, lattices, quotient/patching algebra |
| `RequestProject/Crystalline/` | 79 | crystalline / Dieudonné / `p`-divisible-group infrastructure |
| `RequestProject/Foundations/` | 1 | general topology/commutative-algebra preliminaries |
| `RequestProject/Audit/` | 55 | semantic gates, registries and regression guards that are checked *inside* Lean |
| `RequestProject/Open/` | 4 | statements deliberately left open, recorded as targets |
| `RequestProject/Scratch/` | 28 | API audits and over-claim regressions; kept as evidence, not part of the critical path |

`RequestProject/Main.lean` is the capstone: it transitively imports 163 of the
569 modules — the ones on the assembled critical path.  The remaining modules
are either infrastructure that the critical path does not (yet) consume, audit
gates, or scratch evidence.  A module not being reachable from `Main.lean` is
therefore not by itself a defect, but it *is* the right place to look when
asking what has been built and not yet wired in.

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
* `AUDIT/` — generated gate/axiom reports.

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
