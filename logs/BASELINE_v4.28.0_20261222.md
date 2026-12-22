# Baseline build on Lean v4.28.0 / Mathlib v4.28.0 (8f9d9cf), branch upgrade/v4.37-stacks

Date: 2026-12-22, cloud machine (4 cores, 15 GB + 8 GB swap). Full `lake build RequestProject`, first pass 17,958 s (about 5 h), then two incremental reruns after fixes.

- Modules in `RequestProject`: 7,796. Built: 7,728. Not built: 68 (`baseline_unbuilt_modules.txt`).
- The 68 are 4 failing modules plus 64 that depend on them. All 4 depend on the old M1 / actual-production API that
  `Vasiu/M1Production.lean` and `Vasiu/StandardModularActualProduction.lean` say was removed on purpose
  ("historical callers require separately checked migration"):
  - `Vasiu/StandardModularHeckeProduction` (uses removed `M1Production.modularTransferData`)
  - `Vasiu/StandardModularVa3BaseChangeCompatibility` (imports only the slimmed `StandardModularActualProduction`)
  - `Vasiu/StandardModularFixedBoundaryLevelAudit` (imports only the slimmed `M1Production`)
  - `Vasiu/StandardModularGenericReconstructionRegressions` (needs `StandardModularHeckeBoundaryLevelAudit`, downstream of HeckeProduction)
  These stay out of the upgrade gates; the same 68 must be the only unbuilt modules after each hop.
- Fixed during the baseline (all committed separately, before any Mathlib change): 20 files with missing imports, 1 call to a
  renamed lemma (`IsDrinfeldBasisOver.lower_schemeTest`), 3 commented local `maxHeartbeats 1000000` raises (Witt cokernel
  theorems), 1 `set_option Elab.async false` for a file whose timing harness needs synchronous elaboration. No statement changed.
- `#print axioms` lines printed during the build: only `propext`, `Classical.choice`, `Quot.sound` (two `sorryAx` lines came from a
  file that failed in the first pass and was then fixed). No `sorry` warnings in successfully built modules.
