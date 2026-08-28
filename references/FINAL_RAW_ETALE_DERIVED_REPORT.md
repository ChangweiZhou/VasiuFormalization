# Final raw étale-away derivation report (Prompt 2)

## New module

`RequestProject/Conditional/CompletedRawTerminalComparison.lean`.

## Honest terminal comparison datum

`CompletedRawTerminalComparison A B Ap R Terminal` stores a single primitive
construction datum: the `R`-algebra equivalence

```
R ⊗_{Ap} (Ap ⊗_A B) ≃ₐ[R] Terminal.
```

This identifies the completed base change of the finite raw local algebra
`Ap ⊗_A B` (`= RawLocalCoverAtPrime A B p` when `Ap = Localization.AtPrime p`)
with the terminal raw semilocal stage `Terminal`.  The structure contains no
`EtaleAwayFromUniformizer`, `Algebra.Etale`, `Algebra.FormallyEtale`, or
selected-factor field: it is a geometric comparison, not a stored étaleness
conclusion.

## Derivation chain

* `completedRaw_etaleAway_of_rawLocal_etaleAway` — completed base change
  preserves generic étaleness: from `EtaleAwayFromUniformizer Ap C πp` it derives
  `EtaleAwayFromUniformizer R (R ⊗_{Ap} C) (algebraMap Ap R πp)`.  This is
  standard étale base change plus the away-localization/completed-tensor
  compatibility.  That compatibility is one of the permitted blockers and is the
  only remaining `sorry`.

* `finalRawEtaleAway_of_globalGenericEtale` — from global generic étaleness
  `GenericallyEtaleAwayUniformizer V A B π` and a `CompletedRawTerminalComparison`
  it derives `EtaleAwayFromUniformizer R Terminal` at the pushed uniformizer.
  It chains Prompt 1's `rawLocalCover_etaleAway_of_globalGenericEtale`, the
  completed base change above, and transport across `K.comparison` (via
  `EtaleAwayFromUniformizer.of_equiv`).  The proof mentions no selected factor.

## Status of the `WittLiftToCoverData` refactor

The structural datum and its consuming derivation are in place.  Physically
removing the `finalRawEtaleAway` field from `WittLiftToCoverData` and rewiring the
six downstream theorems was **not** performed in this round: the completed-tower
objects carry heavy typeclass/`whnf` machinery, and matching the derived
conclusion type

```
EtaleAwayFromUniformizer R Terminal (algebraMap Ap R (algebraMap V Ap π))
```

to the existing field type

```
EtaleAwayFromUniformizer CompletedBase (tower.SemilocalStage tower.length)
  quadraticBaseData.uniformizer
```

requires an additional uniformizer/base-prime identification.  This is recorded
as the next step; the current tree builds cleanly with only permitted
base-change `sorry`s in the two new modules.

## No stored generic-étale conclusion

Neither new structure stores an étaleness conclusion.  All étaleness statements
are theorems whose only unproved steps are the permitted base-change/localization
comparisons.

---

## Update (base-change gaps closed)

The former permitted base-change blocker is now resolved.  The generic theorem
`EtaleAwayFromUniformizer.baseChange` ("away localization commutes with
tensor-product base change") is fully proved in
`RequestProject/Scratch/AwayTensorBaseChange.lean` and discharges the
corresponding step here with no `sorry`.  See
`AWAY_TENSOR_BASE_CHANGE_COMPLETION_REPORT.md`.  The repository is now
`sorry`-free and the relevant theorems use only `propext`, `Classical.choice`,
and `Quot.sound`.

---

## Closure note (2026-07-23, new-prompt Prompt 1)

The generic base-change theorem `EtaleAwayFromUniformizer.baseChange` has been
**moved out of `Scratch`** into the production module
`RequestProject/Conditional/EtaleAwayBaseChange.lean`; the former
`RequestProject/Scratch/AwayTensorBaseChange.lean` now only re-exports it, and no
preferred/verified module imports a `Scratch` file.

The transport lemmas `localization_pi_equiv_of_algEquiv` (and its `_mk` /
`_algebraMap` formulas), `EtaleAwayFromUniformizer.of_algEquiv`, and
`finalRawEtaleAway_of_globalGenericEtale` are now **fully universe-polymorphic**
in independent universes (source/target algebras and the `V A B R Terminal`
family no longer share a universe). The Mathlib constructor
`IsLocalization.algEquivOfAlgEquiv` was already polymorphic, so no localization
constructor forced equal universes. Unequal-universe regression tests (using
`ULift` only as a witness) live in
`RequestProject/Scratch/EtaleAwayUniverseRegression.lean`.
