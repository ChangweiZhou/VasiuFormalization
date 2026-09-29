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
