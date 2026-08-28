# Raw local cover and generic étaleness report

## Correct finite semilocal object

At a prime `p` of the base `A`, the raw local cover is

```lean
A_p ⊗_A B
```

formalized as `Verified.RawLocalCoverAtPrime A B p`.  It localizes the whole
finite cover by the image of `A \ p`, and is therefore generally semilocal.  A
selected branch localization `B_q` is not used: it is only one local factor and
cannot represent the terminal raw semilocal stage.

## Localization comparison

`rawLocalLocalizationMap` is the canonical map from `A_p` to
`Localization (p.primeCompl.map (algebraMap A B))`.  The narrow
`TensorLocalizationComparisonPackage` records precisely the standard
universal-property equivalence

```lean
A_p ⊗_A B ≃ₐ[A_p] Localization (p.primeCompl.map (algebraMap A B)).
```

It contains no completion, selected factor, group action, Witt point, or
étaleness assertion.  The exported comparison and its pure-tensor and
algebra-map formulas are `rawLocalCover_equiv_localization`,
`rawLocalCover_equiv_localization_tmul`, and
`rawLocalCover_equiv_localization_algebraMap`.

## Finiteness

`rawLocalCover_moduleFinite` is proved by tensor base change.  The reusable
finite-presentation result is `rawLocalCover_finitePresentation`, proved from
finite presentation of `A → B` by base change.

The requested claim that module-finiteness alone implies finite presentation is
not valid over an arbitrary commutative base ring.  It becomes valid with a
noetherian-base hypothesis; the current theorem instead uses the already
available global finite-presentation assumption, without adding an invalid
instance.

## Generic étaleness

`etaleAway_of_genericallyEtale` is the conversion from the pointwise open-locus
hypothesis to actual étaleness after inversion.  The intended proof uses the
étale locus/basic-open correspondence and localization of formal étaleness.

`rawLocalCover_etaleAway_of_globalGenericEtale` is the global-to-local target.
The remaining standard issue is exactly away-localization commuting with the
tensor base change.  No conclusion field for generic étaleness has been added.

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
