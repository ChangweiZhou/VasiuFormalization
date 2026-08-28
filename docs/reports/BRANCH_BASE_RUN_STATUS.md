# Run status: branch-base section (Prompt 1 complete) + Prompt 2 audit

## Completed and verified this run

**Prompt 1 — Construct the branch-base local section and complete all canonical
stage sections — DONE.**  The central directive ("avoid `HEq` transport by
constructing the base-local section on the contracted branch prime itself") is
fully realized.  See `BRANCH_BASE_COMPLETED_STAGE_SECTION_REPORT.md`.

New verified declarations:

- `RequestProject/Conditional/WittLiftToCover.lean`
  - `CoverWittLiftPointData.basePrime`, `basePrime_isPrime`,
    `basePrime_eq_closedPrime`
  - `CoverWittLiftPointData.baseLocalMapToDVR` (+ `_comp_localization`,
    `_restricts`)
  - `CoverWittLiftPointData.liftAlgHom_heq_of_ideal_eq` (helper)
  - `CoverWittLiftPointData.baseLocalMapToDVR_eq_wittTransport` (audit only)
  - `WittLiftToCoverData.completedEvaluation_restricts` field refactored from
    `HEq …` to an **ordinary equality** over `Localization.AtPrime (basePrime π)`.
- `RequestProject/Conditional/CanonicalCompletedStageSections.lean`
  - `canonicalLocalizedStageSectionAtBranch` (+ `_tmul`)
  - `stageToDVRAlgHom_canonicalGlobalStageMap`
  - `completedEvaluationOverLocalizedBase`
  - `canonicalCompletedStageSection` (+ `_tmul`, `_base`, `_stage`)
  - `canonicalCompletedStageSection_compatible`  ← Prompt 1 stopping-rule target

Hygiene: `lake build` succeeds (8119 jobs); `rg` finds no
`sorry`/`admit`/`unsafe`/`implemented_by` in `RequestProject`.  The only `HEq`
remaining in `WittLiftToCover.lean` / `CanonicalCompletedStageSections.lean` is
inside the explicitly-labelled audit theorem `baseLocalMapToDVR_eq_wittTransport`
and its helper; the preferred interface uses ordinary equality.

**Prompt 2, §1 — API audit — DONE** (documentation):
`CANONICAL_ADJACENT_ACTION_API_AUDIT.md` records the exact verified signatures of
the existing global/completed adjacent-action API and a concrete construction
route (double `Algebra.TensorProduct.map` onto the exact
`CanonicalRawCompletedStage` carrier, upgraded to `≃ₐ[SemilocalStage i]` via the
`adjacentQuotientAction_fixes_base` property — no tensor-associativity equiv
needed).

## Remaining (Prompts 2 §2–§10, 3, 4, 5)

The remaining prompts build, on top of the branch-base sections now in place:

- Prompt 2 §2–§10: `canonicalGlobalAdjacentAction`,
  `canonicalCompletedAdjacentAction` (+ `_tmul`, `_fixes_lower`),
  `canonicalAdjacentInvariant`, `canonicalAdjacentMapInjective`,
  `canonicalAdjacentFinite`.
- Prompt 3: `CanonicalPositiveStageDecompositionData`,
  `RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower` and its formula
  theorems.
- Prompt 4: `WittLiftToCoverData.ofGlobalTwoGroupTower` and the reduced
  finite-level supplier.
- Prompt 5: `gst_preabelian_finiteLevel_sourceDerived` + kernel freeze/audit.

These are gated ("run only after Prompt N compiles") and each involves
substantial construction over the padded-index carriers (adjacent quotient
actions transported across the padding congruences and double base change, then
several large structure assemblies).  The API audit above gives the concrete,
verified route for the Prompt 2 actions.

The repository is left in a clean, fully building, `sorry`-free state with the
Prompt 1 deliverables verified.
