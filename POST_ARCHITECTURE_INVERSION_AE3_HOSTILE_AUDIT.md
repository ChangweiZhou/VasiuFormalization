# Post-architecture-inversion AE.3 hostile audit and roadmap reset

Date: 2026-08-14.  Scope: Prompt 9, after implementation of Prompts 2–8.

## Verdict

The reduced-base dependency architecture requested by corrected AE.3
§4.3.6(3) is now represented end to end:

```text
O, pi, R0, R
  -> pi-localized rings and modules
  -> H0Prime and constructed HPrime
  -> component closures over R/I_i
  -> overlap groups over R/(I_i+I_j)
  -> equality over the reduced overlap
  -> equality across the nilpotent thickening
  -> effectivized global H_RPrime
  -> explicit strict-henselian descent boundary back to R0.
```

The fraction-field closure library of §4.3.7(3) is no longer part of the new
corrected endpoint.  This closes the architecture-inversion sequence, but it
does **not** close Target O or Target M.

## Hostile findings that remain

1. **The initial linear ambient is supplied.**  The repository has no
   coordinate-Hopf construction of `GL(M)`.  Consequently `Ambient0`, each
   integral local ambient, and their comparison equivalences remain typed
   source data.
2. **Zariski closure is supplied.**  Each `HLocal` is an actual closed subgroup
   over `R/I_i`, but the theorem constructing it as the closure of the generic
   group is not formalized.
3. **The three corrected-AE.3 branches are not proved.**  Prompt 7 has the
   right reduced overlap groups, but `ReducedEqualityData` remains a source
   theorem interface; the torus/root/`AUTss` arguments that should establish it
   are still under-typed or absent.
4. **Nilpotent recovery is external.**  Nilpotence of the actual nilradical is
   derived, while the SGA3 theorem recovering equality across that thickening
   is explicitly supplied.
5. **Global geometric effectivity remains external.**  Affine amalgamation,
   smooth/reductive descent, and the componentwise-to-global closed-embedding
   theorem are indexed by actual affine groups but are theorem interfaces, not
   first-principles proofs.
6. **Strict-henselian descent remains external.**  The boundary now consumes
   exactly faithful flatness, henselianity, separably closed residue field, and
   the actual global comparison; Mathlib does not supply the source theorem.
7. **Legacy endpoints remain mixed for compatibility.**  The protected older
   Vasiu/Moonen endpoints still expose the §4.3.7 auxiliary.  The two new
   `_reduced_base` endpoints are the source-scoped replacements; consumers have
   not yet been migrated and the legacy interfaces have not been retired.
8. **Downstream Shimura semantics are absent.**  `HodgeCoverTheory`,
   `DerivedCentreGeometry`, `CorrectedPreabelianSourceData`, and the intended
   Shimura-theoretic instances remain under-typed or uninstantiated.

## Target adjudication

```text
Target H -- repository hygiene: closed if the regenerated semantic report
                                  remains at 0 errors / 0 warnings.
Target O -- source-type honesty: open; the architecture is corrected, but the
                                external geometric boundaries above remain.
Target M -- intended mathematics: open; there is no actual Shimura instance.
```

No endpoint may be described as a proof of Vasiu's integral canonical model
theorem on the strength of this sequence.

## Reset roadmap

The next work should be organized by mathematical boundary, not by adding more
fields to the global endpoint:

1. **O1 -- branch-to-reduced-overlap proofs.**  Retype the three AE.3 cases
   against the Prompt-7 groups and make their conclusions construct
   `ReducedEqualityData`.  This includes the special-fibre `AUTss`, torus, root
   subgroup, and Lie-action carriers.
2. **O2 -- linear ambient and closure construction.**  Build a represented
   `GL(M)` (or the minimum source-faithful substitute), then construct the
   integral Zariski closures and their localization comparisons instead of
   taking `Ambient0`, `HLocal`, and comparison equivalences as data.
3. **O3 -- replace external descent interfaces.**  Formalize the SGA3
   nilpotent-thickening theorem, affine-amalgamation effectivity,
   componentwise closed embedding, and strict-henselian reductivity descent.
4. **O4 -- public migration.**  Move all consumers to the two reduced-base
   endpoints and then retire the legacy mixed endpoint without weakening its
   signature protection during migration.
5. **M1 -- intended instantiation.**  Only after O1–O4, instantiate the
   corrected architecture with actual Shimura data and connect it to the
   preabelian integral-canonical-model layer.

Each implementation cluster must keep the semantic gates panic-free, add a
regression guard that checks the repaired dependency, and preserve the honest
blueprint classification until an intended instance exists.

The paper-wide continuation, including effort bands and chapter-level
dependencies, is `VASIU_FULL_FORMALIZATION_ROADMAP.md`.
