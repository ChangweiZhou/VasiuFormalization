# Supersession notice (2026-07-22)

The prerequisite completed theorem is now available as `sectioned_finite_twoGroup_completedCover_isEtale_actual`. Statements below that describe its absence are superseded by `COMPLETED_TO_LOCAL_DESCENT_AUDIT.md` and `COMPLETED_TO_LOCAL_DESCENT_REPORT.md`.

# Descend étaleness and genuine Witt-lift interface — prerequisite report

Date: 2026-07-16

## Prerequisite check

Prompt B explicitly says to run only after
`sectioned_finite_twoGroup_completedCover_isEtale_actual` has been proved.
That declaration is absent from the Lean project.  The existing theorem
`sectioned_finite_twoGroup_completedCover_isEtale` in
`RequestProject/Conditional/CompletedFirstBadStage.lean` is documented and
implemented as a historical **conditional assembly theorem**; it is not the
required actual completed-cover theorem.

Consequently Prompt B was not executed past its prerequisite gate.  In
particular, no descent theorem or Witt-lift interface has been manufactured by
assuming the missing conclusion, and no project-specific axiom or
conclusion-bearing package has been introduced.

## Required report

1. **Faithfully flat descent theorem used.** None yet.  Backporting
   `Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat` belongs to Prompt B,
   which cannot start until the prerequisite actual completed theorem exists.

2. **Exact comparison between original and completed branches.** Not
   constructed.  The project does contain verified selected-factor map
   infrastructure in `RequestProject/Conditional/SelectedFactorMaps.lean`, but
   no source-correct equivalence named `completedSelectedFactor_equiv_baseChange`
   (or substitute) has been proved.

3. **`sectioned_finite_twoGroup_localCover_isEtale`.** Not stated or proved.
   Its required completed input is absent.

4. **`WittLiftToCoverData`.** Not defined.  This avoids placing forbidden
   Kummer, parity, or étaleness conclusions into a structure merely to bypass
   the missing theorem.

5. **`etaleAtPrime_of_wittLiftToCover`.** Not stated or proved.

6. **Propagation to all conjugate primes.** The existing general conjugation
   machinery remains available in `RequestProject/Verified/GaloisPropagation.lean`,
   but no theorem `all_primesOver_etale_of_wittLift` was assembled because the
   one-prime Witt-lift theorem is absent.

7. **Removal of the Kummer surrogate.** Not performed.  Removing it before its
   genuine replacement exists would break the currently preferred finite-level
   path rather than replace that path with a proof.

8. **External standard inputs.** Existing reports identify standard henselian
   finite-algebra decomposition, strict-henselian étale local triviality,
   excellent completed base change, normal local factors, and height-one DVR
   localization.  The preceding Prompt A report additionally identifies tame
   finite-étale invariants as missing standard infrastructure.  Prompt B's
   faithfully flat descent backport was not added because its sole requested
   downstream use is gated on the absent Prompt A theorem.

9. **Axioms and build.** A full `lake build` completed successfully with 8,086
   jobs.  The Lean sources contain no declaration-level `sorry` or `admit`, no
   custom `axiom`, no unsafe declaration, and no `@[implemented_by]`.  Previously
   verified principal declarations use only the standard allowed axioms listed
   in `AXIOMS.md`.

## Exact blocker inherited from Prompt A

`DECONDITIONED_COMPLETED_THEOREM_REPORT.md` records that the actual completed
selected-stage tower and
`sectioned_finite_twoGroup_completedCover_isEtale_actual` were not constructed.
It identifies two remaining mathematical tasks: tame finite-étale fixed-algebra
infrastructure for propagation away from the uniformizer, and the
Vasiu-specific comparison between the localized actual normal quadratic algebra
and its Kummer presentation.  Prompt B must wait for those tasks and the actual
completed theorem, as its own instruction requires.


## Preferred Witt-density finite-level route (2026-07-22)

The Kummer component surrogate is superseded as the preferred route. The current chain is: Witt reduction density → a Witt point on every special-fibre component → genuine completed tower data → completed selected cover étale → faithful-flat descent → Galois propagation at the reduction point → integral going-up → generalization in the open étale locus → vertical generic branches étale → purity → finite étale finite-level cover. See `RequestProject/Conditional/GSTFiniteLevelFromWittDensity.lean` and `GST_FINITE_LEVEL_FROM_WITT_DENSITY_REPORT.md`. The remaining explicit geometric input constructs `WittLiftToCoverData`; it does not return an étaleness conclusion.
