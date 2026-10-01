# Iteration 5 recovery checkpoint — 2026-10-01

The runtime stopped responding at about 21:15 UTC and returned with the working directories
and temporary build outputs absent. The pending source changes were recovered before any
new build was attempted. This is a durability checkpoint, not a completed mathematical round.

## Exact source recovery

The following files match their recorded pre-loss SHA-256 hashes:

- `RequestProject/Foundations/FlatFpqcDescent.lean`:
  `b2b0dc49887ff4b6e60d299211b2e6a87d79bc2ae4672581bd83db07caa74776`
- `RequestProject/Conditional/HealthyCoverGenericActionExtension.lean`:
  `4aab16ac7624df4e4d5d95f5fdd95a4a8f8d01fd3ecc5a84b7901aaf1ea58c2b`
- `RequestProject/Conditional/Va3GaloisComponentDescentCore.lean`:
  `71f9552aea0e2476547b3710ae49a2ebc62d4424ef56a11a7bc6834683a142d8`

The original status documents were also recovered exactly, then amended in this checkpoint
so they do not imply that the lost compilation cache still exists. The source baseline is
`835c0b138882daf955dda57329a605d5a43a3f4f`, with pinned Lean/Mathlib 4.28.0.

## Historical verification and current limits

Before the reset, both new helper modules and their named oleans passed; the axiom closures
of all twelve public declarations contained only `propext`, `Classical.choice`, and
`Quot.sound`. A separate extracted density argument also passed. The required named import
cone reached 90/129 successful modules, with no failures recorded. The compiled cache and
local per-module receipts did not survive. These facts are historical checks, not current
cache entries or a new verification receipt.

The integration source check in `Va3GaloisComponentDescentCore` and the downstream checks in
`CorrectedPreabelianTransferSourceData` and `Va3ComponentNormalization` had not started.
They remain pending. The pending integration is included now because the user requested
regular GitHub checkpoints after the runtime loss. No source proof was replaced by an axiom,
`sorry`, `admit`, `unsafe` implementation, or additional conclusion-shaped assumption.

## Next verification and mathematical frontier

Restore the pinned runtime and only the named imports required by those three modules;
then check the actual integration and its public axiom closures. Preserve source and
verification checkpoints as work proceeds. No global audit/report or R6/R7 build is authorized
by this recovery.

The legacy component smoothness field, remaining finite-type/normalization uses, all-level
ambient translations, compact quotient geometry, and output-side correction remain open.
S2, K-CERT, M1 and Target M remain open; roadmap count stays **0/17**.
