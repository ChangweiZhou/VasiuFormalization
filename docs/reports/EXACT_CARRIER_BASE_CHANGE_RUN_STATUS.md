# Run status — exact-carrier adjacent base change

## Completed: Prompt 1 (the boxed central directive)

> Prove simultaneous base change on the exact tensor carriers once, then
> instantiate it twice.

New generic module `RequestProject/Conditional/SimultaneousAdjacentBaseChange.lean`
(`VasiuICM.SimultaneousBaseChange`), fully `sorry`-free, builds inside the
project (8120 jobs), and mentions no Shimura varieties / Witt lifts /
completions / two-group towers. All principal declarations verify with only
`propext`, `Classical.choice`, `Quot.sound`.

Delivered (all Prompt-1 targets):

- `simultaneousBaseChangeMap` (+ `_tmul`, `_includeLeft`, `_includeRight`)
- `simultaneousBaseChangeAlgebra` (the unique `Algebra C₀ C₁`),
  `simultaneousBaseChange_algebraMap_eq`, `simultaneousBaseChange_isScalarTower`
- `simultaneousBaseChangeActionA'` (+ `_tmul`, `_fixes_map`)
- `simultaneousBaseChangeAction` (+ `_tmul`, `_fixes_lower`)
- `isInvariant_simultaneousBaseChange_of_card_isUnit` (direct Reynolds average,
  no tensor-associativity transport)
- `isInvariant_simultaneousBaseChange_orderTwo`
- `moduleFinite_simultaneousBaseChange`
- `injective_simultaneousBaseChange_of_flat`
- Regression tests (§8): unequal universes; two successive base changes.

Design notes and the Mathlib API audit are in
`SIMULTANEOUS_BASE_CHANGE_API_AUDIT.md`. The narrow flat-tensor fallback package
of Prompt 1 §7 was **not** needed: the pinned Mathlib (v4.28.0) provides
`Module.Flat.lTensor_preserves_injective_linearMap`.

## Not yet done: Prompts 2–5

Prompts 2–5 are gated ("run only after the previous compiles") and build a large
downstream tower on the existing (highly intricate) canonical/Witt machinery:
the canonical completed adjacent actions/invariants/injectivity/finiteness
(instantiating Prompt 1 twice, through the padded stage-index congruence),
`RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower`,
`WittLiftToCoverData.ofGlobalTwoGroupTower`, and the source-derived finite-level
GST freeze. These remain to be built. The reusable foundation they consume — the
exact-carrier simultaneous base change — is now in place.

The repository builds cleanly and contains no `sorry`/`admit`/`unsafe`/
`implemented_by`.

## Update: relative module-finiteness repaired

A semantic mismatch in `moduleFinite_simultaneousBaseChange` was repaired:
- old (`[Module.Finite A B₁]`) → renamed `moduleFinite_simultaneousBaseChange_of_baseFinite`;
- `moduleFinite_simultaneousBaseChange` now is the genuine relative theorem
  `[Module.Finite B₀ B₁] → Module.Finite C₀ C₁`, proved by finite generators
  (no Noetherianity, no `Module.Finite A B₁`). A §3 regression `example` uses only
  `[Module.Finite B₀ B₁]`. Details in `SIMULTANEOUS_BASE_CHANGE_API_AUDIT.md`.
