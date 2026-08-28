# Conditional completed-local (2)-group run report

Date: 2026-07-15

## 1–4. Base change, action, invariants, normalization

1. **Invariant base change:** `VasiuICM.Conditional.isInvariant_baseChange_of_card_isUnit` is proved in `RequestProject/Conditional/CompletedInvariantBaseChange.lean` by Reynolds averaging. `isInvariant_baseChange_orderTwo` is its order-two specialization.
2. **Completed quotient action:** `completedAdjacentAction` acts on `CompletedBaseChange A R B = R ⊗[A] B`; `completedAdjacentAction_tmul` proves `q (r ⊗ b) = r ⊗ ρ(q)b`.
3. **Completed invariant ring:** the preceding theorem gives `Algebra.IsInvariant R (R ⊗[A] B) Q` whenever the original fixed ring is `A` and `|Q|` is a unit in `R`.
4. **Normalization package:** `CompletedNormalizationPackage` records only a finite normal completed normalization and its integral normalization map. It deliberately contains no invariant, transitivity, quadratic, or étale conclusion. The precise next standard input is an equivariant excellent-completion/normalization comparison extending the quotient action and identifying the generic fibre.

## 5–6. Completed tower and selected maps

5. A fixed-base completed stage tower has **not yet been constructed**.
6. Selected-factor transition maps have **not yet been constructed**.

These are downstream of the equivariant completed-normalization comparison described under “Exact blocker” below.

## 7–9. Factor deductions

7. **Factor transitivity:** `factorIndexAction_isPretransitive` is proved directly from invariant orbit idempotents. A proper orbit yields a nonzero, non-one invariant idempotent; fixed-ring descent puts it in the local base, where every idempotent is zero or one.
8. **One/two dichotomy:** `factorIndex_card_eq_one_or_two` is proved from transitivity and `Fintype.card Q = 2` via the surjective orbit map.
9. **Split factor:** `selectedFactor_equiv_base_of_twoFactors` proves `F ≃ₐ[R] R` from an actual two-factor swap identification, and `selectedFactor_isEtale_of_twoFactors` transports étaleness. The proof constructs invariant diagonal pairs and proves surjectivity; it does not infer étaleness merely from swapping. The one-factor trivial-action analogues are `oneFactor_equiv_base_of_trivialAction` and `oneFactor_isEtale_of_trivialAction`.

## 10–18. Downstream status

10. First non-étale stage: not yet defined.
11. Actual quadratic generic fibre at a first bad stage: not yet constructed.
12. Étaleness away from the uniformizer: not yet propagated through completed normalized stages.
13. Horizontal parity: not yet proved for a first bad quadratic stage.
14. `ActualSectionedQuadraticNormalizationData`: not yet assembled for such a stage.
15. `sectioned_quadratic_normalization_isEtale`: remains verified in the baseline, but has not yet been invoked in the pending first-bad-stage argument.
16. `sectioned_finite_twoGroup_completedCover_isEtale`: **not yet proved**.
17. Descent to the original branch: not yet proved.
18. `WittLiftToCoverData`: not yet defined.

## 19. Standard external packages used

- `GSTCompletedLocalBaseData` (now with helper theorems for strict henselianity, faithful flatness, and evaluation compatibility).
- `HenselianFiniteAlgebraDecomposition`.
- `HenselianFactorFunctoriality`; its standard functorial data now explicitly includes transport of canonical primitive factor idempotents. It still contains no transitivity.
- `CompletedNormalizationPackage`.
- `StrictHenselianEtaleLocalTrivialityPackage` (available baseline; not yet used downstream here).
- `HeightOneLocalizationDVRPackage`, corrected to require a UFD source.

## 20. Exact downstream call sites

The new files are imported by `RequestProject/Main.lean`. The intended pending call chain is:

`completedAdjacentAction` → `isInvariant_baseChange_orderTwo` → equivariant completed normalization → henselian factor decomposition → `factorIndexAction_isPretransitive` → `factorIndex_card_eq_one_or_two` → split/trivial branch theorems → first-bad-stage quadratic branch → existing sectioned quadratic étale theorem.

## Exact blocker

The conditional theorem is **not blocked by the absence of a concrete** `GSTCompletedLocalBaseData` **instance**.

The exact next Lean goal is to obtain an action and fixed-ring theorem on the completed **normalization** `Cnorm`, starting from:

- `Dbase : GSTCompletedLocalBaseData R₀ R V`;
- an action `ρ : Q →* ((R ⊗[R₀] C) ≃ₐ[R] (R ⊗[R₀] C))`;
- `Algebra.IsInvariant R (R ⊗[R₀] C) Q` (now proved);
- `N : CompletedNormalizationPackage R (R ⊗[R₀] C) Cnorm`.

The required standard theorem is functoriality of normalization under automorphisms, together with the excellent-completion/generic-fibre comparison needed to prove (not assume) the normalized invariant-ring identity. Searches covered Mathlib’s flat equalizer theorem `Module.Flat.eqLocus_lTensor_eq`, tensor-product algebra maps, and invariant-ring APIs. They provide tensor base change but not normalization functoriality/completion comparison. A direct tensor/Reynolds proof succeeded before normalization; an order-two restriction therefore does not resolve this normalization step.

The smallest permissible external package should supply only:

1. extension of each `R`-algebra automorphism of the completed tensor algebra to `Cnorm`;
2. compatibility with `normalizationMap`;
3. the standard generic-fibre comparison for excellent completion/normalization.

It must not supply the normalized fixed-ring equality, factor transitivity, dichotomy, quadratic data, horizontal parity, or étaleness. Once this comparison exists, normalized fixed-ring equality should be proved from generic equality plus normality/integral closure, after which the verified factor results apply.

## 21. Axiom checks

`#print axioms`-equivalent checks were run for the principal new theorems:

- `isInvariant_baseChange_of_card_isUnit`: `[propext, Classical.choice, Quot.sound]`;
- `factorIndexAction_isPretransitive`: `[propext, Classical.choice, Quot.sound]`;
- `factorIndex_card_eq_one_or_two`: `[propext, Classical.choice, Quot.sound]`.

No nonstandard axiom is used.

## 22–23. Build and source checks

- Full build: `Build completed successfully (8080 jobs)`.
- There are no declaration-level `sorry` or `admit` placeholders in `RequestProject/**/*.lean`.
- No custom `axiom`, unsafe declaration, or `@[implemented_by]` declaration was added.

## Documentation

Updated: `CHANGELOG.md`, `DEPENDENCY_GRAPH.md`, `SOURCE_LEDGER.md`, `MATHLIB_GAPS.md`, `COVERAGE.md`, `MOONEN_AUDIT.md`, `GST_8_2_QUADRATIC_STAGE_AUDIT.md`, `GST_LOCAL_BASE_AUDIT.md`, and `AXIOMS.md`. `ARISTOTLE_SUMMARY.md` was read but not edited, as requested.
