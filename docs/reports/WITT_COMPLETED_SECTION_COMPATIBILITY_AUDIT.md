# Witt completed-section compatibility audit (2026-07-23, new-prompt Prompt 2 §6)

## Field under audit

```lean
WittLiftToCoverData.completedEvaluation_restricts :
  HEq completedBaseData.localizedSection (z.localMapToDVR π hπ)
```

## Status: still-unconsumed primitive compatibility

This field is **not** currently used by any downstream theorem in the preferred
finite-level chain:

```
formallyEtaleLocalRing_of_wittLiftToCover
etaleAtPrime_of_wittLiftToCover
all_primesOver_etale_of_wittLift
allVerticalBranchesEtale_of_density_and_wittLifts
gst_preabelian_finiteLevel_of_density_wittLifts_and_purity
```

None of these reference `W.completedEvaluation_restricts`.  Consuming an
already-constructed raw completed two-group tower (with its stored
`terminalRawComparison` and `quadraticUniformizer_eq`) does not require the
completed evaluation to restrict to the cover-derived local section: the terminal
raw étale-away statement is derived from the global generic hypothesis and the
comparison equivalence alone.

## Why it is kept (do not delete)

The field records the primitive compatibility

```
completedBaseData.localizedSection  ≟(HEq)  z.localMapToDVR π hπ
```

between the standard completed-local-base localized section and the Witt point's
own local section.  This compatibility becomes **mathematically required** once
the raw completed stage family is *constructed canonically from the global
two-group tower and the cover-valued Witt point* (new-prompt Prompt 4), rather
than supplied as an arbitrary `tower` field: the canonical stage sections

```
canonicalCompletedStageSection i : CanonicalRawCompletedStage … i →ₐ[R] V
```

are built by restricting the cover map `coverLift.mapToCoverDVR` through the
completed base evaluation `Dbase.evaluation`, and their compatibility with the
stored `completedBaseData.localizedSection` is exactly what
`completedEvaluation_restricts` provides.

## Classification

- **Not** evidence that the current theorem derives the tower geometrically.
- A still-unconsumed **primitive compatibility datum**, retained for the
  forthcoming canonical global-to-completed tower construction (Prompt 4/5).

## Verification note

`lake build` succeeds with the field present and unused; the Lean linter does not
flag structure fields as unused, so no warning arises.  Removing it would not
break the current build, but it is deliberately preserved per Prompt 2 §6.
