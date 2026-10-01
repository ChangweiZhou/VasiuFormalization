# Iteration 5 log

Started 2026-09-29, after iteration 4 removed the finite-level extension property of the base
and cover models from the Va3 6.2.3 chain (`docs/ITERATION_04_LOG.md`).

## Plan

The three remaining wrong-level inputs of the Va3 6.2.3 chain, in order:

1. **S — finite type of the all-level component.**  `Va3SourceIntegralComponent.sourceComponent_smooth`
   (and the datum field) asserts that the selected component of the all-level source model is
   smooth of finite type.  In Va3 6.2.3 the component `𝒞_p` is regular formally smooth (healthy
   regular); smoothness and finite type belong to the compact quotient `𝒞_p/ℋ₀`.  Consumers
   (about 30 sites; `descendedComponent_smooth` is the hub):
   * the stabilizer action on `C_p` (`extendGenericAction` → `extendGenericActionOfHealthyRegular`);
   * reducedness/density in uniqueness arguments (→ healthy regular + flat-reduced test class);
   * finite type of `descendedToAmbient`, the component-induced target model and the
     normalization-identity lemmas (→ restated on the compact quotient).
2. **A — finite-level group actions.**  `P.baseGenericAction`, `J.action` (ambient) and
   `H.ambientGenericAction` (target) let the whole prime-to-`p` group act on finite-level
   objects.  Replace by translations through the all-level ambient `𝓜`
   (`AllLevelHeckeSource`): a map `𝓜₁ ⟶ 𝓜`, the descended component mapped into `𝓜`, the finite
   level reached by the quotient.
3. **O — output side.**  `Va3CompactQuotientExtensionPropertyDescent` (EP of the finite compact
   quotient) and the old-ICM conclusion of `Va3Lemma623TransferTheorem`; restate with
   `IsFiniteLevelOfICM`, EP carried by the all-level target.

Then: corrected Remark 3.2.15 at the all-level object, quasi-compactness in the finite-level
predicate; later the Hecke action on the tower and the `Sh_{K(3ⁿ)}` comparison.

## Progress

### S1 — the source side without component smoothness

* `SourceExtensionData` gains two test-class facts: `healthy_twist` (healthiness is invariant
  under the Galois twist of the base) and `healthy_of_clopen` (it passes to open-and-closed
  pieces).  The smooth test class of the trivial Galois base supplies both.
* New: `sourceModel_flat`, `sourceComponent_healthy`, `twistedSourceComponent_healthy`,
  `twistedSourceComponent_flat`.
* `extendGenericSemilinearMap` and `twistedSourceComponent_genericFibre_nonempty` no longer take
  smoothness: the EP test scheme is healthy, and the generic point is reached by flatness
  (`Flat.generalizingMap`).  `twistedSourceComponent_smooth` removed.
* `sourceComponent_smooth` is now used only on the descent side (`descendedComponent_smooth`).

Affected closure (minus R6/R7): `ALL OK`.

### S2 prerequisites — checked healthy-cover action descent (2026-10-01)

* `Foundations/FlatFpqcDescent` proves that flatness codescends along faithfully flat ring
  maps and that scheme flatness descends along fpqc covers, without finite presentation.
* `Conditional/HealthyCoverGenericActionExtension` extends a generic action on an EP model
  by first extending along a healthy faithfully flat quotient cover. EP uniqueness gives
  invariance upstairs; the categorical quotient descends the maps; faithful flatness on
  generic fibres and uniqueness give the generic restriction and all group laws.
* The helper uses the existing test-class membership of the cover only. It adds no
  healthiness-descent assumption and requires no smoothness or finite type of the quotient.
* Both actual modules and their required named oleans pass pinned Lean 4.28.0. The axiom
  closures of all twelve public declarations are only `propext`, `Classical.choice`, and
  `Quot.sound`. No global audit/report build or R6/R7 regression was run.

The helper checks above are historical pre-reset results. The replacement of
`descendedStabilizerAction` and the descended flatness/density proofs are written in
`Va3GaloisComponentDescentCore`, but its actual source check and the two downstream checks
remain pending. An extracted generic-density proof passed independently.

The required import cone reached 90/129 passes with no failures before the execution
environment reset on 2026-10-01. Compiled outputs and local per-module logs were lost. All
five changed source/document files were recovered with exact matching SHA-256 hashes.
The new verification cache starts empty; old counts are not being reused as fresh receipts.
See `ITERATION_05_RECOVERY_2026-10-01.md`. Under the user's updated publication instruction,
regular source checkpoints include explicitly labelled pending work for durability.

The smoothness field and its remaining finite-type/normalization consumers, compact-quotient
geometry, all-level ambient translations, and output-side correction remain open. K-CERT,
M1, and Target M remain open; final-interface count stays **0/17**.
