# Terminal raw stage geometry audit

The global cover is `A → B`.  Density selects a base prime `p` and an actual
cover-valued Witt lift derives a branch prime `q`; the local map is `A_p → B_q`.
The completed base is a faithfully-flat algebra `A_p → R`.  The raw completed
tower has terminal semilocal algebra `tower.SemilocalStage tower.length`, while
its final selected factor is `tower.SelectedCompletedStage tower.length`.
`CompletedLocalCoverAdapter.finalComparison` identifies only the completed base
change of `B_q` with that selected factor.

These are distinct objects: the terminal raw semilocal algebra is not the
selected completed local factor.  The project currently has no primitive
comparison identifying the terminal raw semilocal stage with a completed base
change of the finite raw local algebra `A_p ⊗_A B` (equivalently, localization
of `B` by the complement of `p`).  Such a comparison is the exact missing
geometric input required to derive the existing terminal étale-away field from
the global generic cover; identifying it with `B_q` would incorrectly revive
the finite-presentation problem repaired in Prompt 1.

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
