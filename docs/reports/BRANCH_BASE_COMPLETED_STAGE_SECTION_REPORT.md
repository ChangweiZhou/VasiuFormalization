# Branch-Base Completed Stage Section Report (Prompt 1)

Central directive: **avoid `HEq` transport by constructing the base-local section
on the contracted branch prime itself.**  Done.

## New declarations

### `RequestProject/Conditional/WittLiftToCover.lean`
- `CoverWittLiftPointData.basePrime` — `(w.chosenPrime π).comap (algebraMap A B)`,
  the canonical base prime of the tower.
- `CoverWittLiftPointData.basePrime_isPrime`.
- `CoverWittLiftPointData.basePrime_eq_closedPrime` — `= z.closedPrime π`
  (exactly `w.liesOver π`).
- `CoverWittLiftPointData.baseLocalMapToDVR` — `A_p →ₐ[V] V` built directly from
  `z.mapToDVR` by the localization universal property; denominators outside
  `basePrime` map to units (nonunit ⇒ in `(π)` ⇒ `algebraMap A B a ∈ chosenPrime`
  ⇒ contradiction).  Does **not** transport `z.localMapToDVR`.
- `CoverWittLiftPointData.baseLocalMapToDVR_comp_localization` (`@[simp]`).
- `CoverWittLiftPointData.baseLocalMapToDVR_restricts`.
- `CoverWittLiftPointData.liftAlgHom_heq_of_ideal_eq` — general helper.
- `CoverWittLiftPointData.baseLocalMapToDVR_eq_wittTransport` — **audit only**
  (`HEq` comparison with the earlier Witt-localized map).  Downstream uses
  `baseLocalMapToDVR` directly.
- Field `WittLiftToCoverData.completedEvaluation_restricts` refactored from
  `HEq completedBaseData.localizedSection (z.localMapToDVR π hπ)` to the ordinary
  equality `completedBaseData.localizedSection = (coverLift.baseLocalMapToDVR π hπ).toRingHom`.
  Both sides have domain `Localization.AtPrime (coverLift.basePrime π)`.

### `RequestProject/Conditional/CanonicalCompletedStageSections.lean`
- `canonicalLocalizedStageSectionAtBranch` (+ `_tmul`) — preferred localized
  inner-stage section over `w.basePrime π`.
- `stageToDVRAlgHom_canonicalGlobalStageMap` — auxiliary stability under the
  padded global transition map.
- `completedEvaluationOverLocalizedBase` — `R →ₐ[A_p] V` from
  `Dbase.evaluation`, `Dbase.compatibility`, `hRestricts`; no injectivity assumed.
- `canonicalCompletedStageSection` (+ `_tmul`, `_base`, `_stage`).
- `canonicalCompletedStageSection_compatible` — transition compatibility, proved
  by tensor extensionality; stage part reduces to
  `stageToDVRAlgHom_canonicalGlobalStageMap` (unifying `i < T.n` and `i ≥ T.n`).

## Verification

```
rg -n "\bHEq\b" WittLiftToCover.lean CanonicalCompletedStageSections.lean
  → only docstrings + the audit theorem `baseLocalMapToDVR_eq_wittTransport`
    and its helper; the preferred interface (`completedEvaluation_restricts`)
    is an ordinary equality.
lake build → success (8119 jobs)
rg -n '^\s*(sorry|admit)\b|\bunsafe\b|implemented_by' RequestProject → none
```

The stopping-rule target `canonicalCompletedStageSection_compatible` compiles.
