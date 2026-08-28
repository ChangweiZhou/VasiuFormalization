# Implementation report — the source-exact `O` / `π`-localization base spine

Round: Prompt 2 of the "Vasiu–Moonen source-exact `O` / `π`-localization"
series, entered after the architecture selection recorded in
`ARCHITECTURE_INVERSION_AE3_O_PI_R0_R_SELECTION.md` and the pinned-Mathlib
probes recorded in `AE3_O_PI_LOCALIZATION_MATHLIB_AUDIT.md`.

Toolchain: `leanprover/lean4:v4.28.0`, Mathlib as pinned in
`lake-manifest.json`.

**Scope of this round.**  Only the base/localization spine was implemented.  No
affine group, no local closure, no overlap group and no public corrected-AE.3
endpoint was migrated; `RequestProject/MinimalCore.lean` and
`ARISTOTLE_SUMMARY.md` were not touched; no Moonen/Vasiu endpoint was
strengthened.

--------------------------------------------------------------------------

## 0. Classification of what this round produced

| layer | status |
| --- | --- |
| `O` / DVR / uniformizer layer | **concrete** (`IsDiscreteValuationRing`, `Irreducible π`) |
| `R₀` domain / local / noetherian layer | **concrete** |
| `R` reduced / local / noetherian layer | **concrete** |
| `π`-localizations and transition maps | **constructed** (`Localization.Away`, `IsLocalization.map`, `IsLocalization.map_comp`) |
| strict-henselization universal object | **unavailable in pinned Mathlib** |
| strict-henselian source extension | **Target-O external construction boundary** |
| affine groups | **not migrated** |
| public AE.3 `Frac(R)` fields | **still present, scheduled for Prompt 4** |

--------------------------------------------------------------------------

## 1. The new module

`RequestProject/Conditional/AE3PiLocalizationBase.lean` (depends on
`RequestProject/Conditional/AE3QuotientBase.lean`, which supplies the chart
quotients `R/I_i` and `R/(I_i+I_j)`).

It realizes the spine

```text
O, π
 ↓
R₀ ─────→ R₀[1/π]
 ↓          ↓
R  ─────→ R[1/π]
 ↓
R/I_i ──→ (R/I_i)[1/π]        and   R/(I_i+I_j) → (R/(I_i+I_j))[1/π]
```

with every arrow a construction and every square a theorem.

### 1.1 The `O` layer (concrete)

```text
O : Type u, [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], π : O, Irreducible π
```

`Irreducible π` is the selected representation of Vasiu §4.3.4's "let `π` be a
uniformizer of it".  Mathlib's DVR file states explicitly that it does *not*
define `Uniformizer` because `Irreducible` already is that notion, so **no
project-local `IsUniformizer` predicate was introduced** (a regression guard now
fails the build if one appears).  The maximal-ideal form is derived, in both
directions, from the actual pinned theorem
`IsDiscreteValuationRing.irreducible_iff_uniformizer`, whose real signature is

```text
Irreducible ϖ ↔ IsLocalRing.maximalIdeal R = Ideal.span {ϖ}
```

— the direction quoted in earlier audit prose is the `mp` direction:

* `maximalIdeal_eq_span_of_irreducible : Irreducible π → maximalIdeal O = span {π}`
* `irreducible_of_maximalIdeal_eq_span` (converse)
* `uniformizer_ne_zero`, `uniformizer_not_isUnit`.

No fraction field of `O` was introduced: it is not needed by this spine and
adding it would create an unused generic-fibre-shaped consumer.

### 1.2 The `π`-localization construction (constructed)

```lean
abbrev PiLocalization (O) [CommRing O] (π : O) (B) [CommRing B] [Algebra O B] :=
  Localization.Away (algebraMap O B π)
```

and the single generic transition-map constructor

```lean
noncomputable def piLocalizationMap (f : A →+* B)
    (hf : ∀ x : O, f (algebraMap O A x) = algebraMap O B x) :
    PiLocalization O π A →+* PiLocalization O π B
```

built with `IsLocalization.map` — **not** `IsLocalization.Away.map`, whose
direct use fails because the element expressions `algebraMap O B π` and
`f (algebraMap O A π)` differ syntactically (failing probe recorded in
`AE3_O_PI_LOCALIZATION_MATHLIB_AUDIT.md` §2.2).

Its square is the theorem `piLocalizationMap_comp` (`IsLocalization.map_comp`),
with the pointwise forms `piLocalizationMap_apply_algebraMap` and
`piLocalizationMap_algebraMap_base`.  The `O`-compatibility argument is passed
as a proof of a standard equation about the actual `algebraMap`s
(`algebraMap_comp_of_tower`), never as a structure field.

### 1.3 The `R₀` layer (concrete)

```text
R₀ : Type u₀, [CommRing R₀] [IsDomain R₀] [IsLocalRing R₀] [IsNoetherianRing R₀] [Algebra O R₀]
```

* `R0PiLocalization O π R₀ = R₀[1/π]`;
* `isNoetherianRing_R0PiLocalization`;
* `isDomain_R0PiLocalization` — integrality propagates to `R₀[1/π]` when the
  uniformizer has nonzero image.  This is the **only** place in the module where
  a domain hypothesis appears, and it is deliberately visible: the contrast with
  the `R` layer, which has no analogous statement and may not acquire one, is
  the source's own distinction between the integral base `R₀` and the merely
  reduced strict henselization `R`;
* `algebraMap_O_R0_injective_of_faithfullyFlat` — the source's "`R₀` is an
  `O`-subalgebra" as the standard proposition
  `Function.Injective (algebraMap O R₀)`, derived from `Module.FaithfullyFlat`
  via `FaithfulSMul.algebraMap_injective`.  No caller-selected
  `IsIntegralOSubalgebra` predicate exists.

### 1.4 The `R` layer (concrete)

```text
R : Type uR, [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsReduced R] [Algebra O R]
             [Algebra R₀ R] [IsScalarTower O R₀ R]
```

* `RPiLocalization O π R = R[1/π]`;
* `isReduced_RPiLocalization`, `isNoetherianRing_RPiLocalization`;
* `algebraMap_O_R_injective_of_faithfullyFlat` — the derived injectivity for the
  faithfully flat `O`-algebra `R`.

**Prohibition, machine-enforced.**  Nowhere in the module does `IsDomain R`,
`Field R`, `Algebra R K` with `K` a field, or `IsFractionRing R _` occur; in
fact no declaration of the module mentions `IsFractionRing` at all.  A
regression guard (§3) fails the build if that changes.

### 1.5 Two faithful-flatness relations, kept apart

The source uses two different faithful-flatness statements and this round keeps
them distinct, each with its own derived injectivity theorem and no inference
between them:

| relation | representation | derived injectivity |
| --- | --- | --- |
| `O → R₀` | `[Module.FaithfullyFlat O R₀]` | `algebraMap_O_R0_injective_of_faithfullyFlat` |
| `O → R` | `[Module.FaithfullyFlat O R]` | `algebraMap_O_R_injective_of_faithfullyFlat` |
| `R₀ → R` (strict henselization) | field `StrictHenselianSourceExtension.faithfullyFlat` | `StrictHenselianSourceExtension.algebraMap_injective_of_faithfullyFlat` |

### 1.6 The strict-henselization boundary (Target-O external construction)

Pinned Mathlib has **no** strict-henselization construction and no
strict-henselization universal property (full-tree probe,
`AE3_O_PI_LOCALIZATION_MATHLIB_AUDIT.md` §5.1).  The source hypothesis "`R` is
the strict henselization of the noetherian integral local subalgebra `R₀ ⊆ R`"
can therefore not be stated in its actual mathematical form in this toolchain.

What was built instead:

```lean
structure StrictHenselianSourceExtension (R₀ R) [CommRing R₀] [CommRing R] [Algebra R₀ R] : Prop where
  algebraMap_injective : Function.Injective (algebraMap R₀ R)
  isLocalHom           : IsLocalHom (algebraMap R₀ R)
  faithfullyFlat       : Module.FaithfullyFlat R₀ R

structure StrictHenselianRLayer (R) [CommRing R] [IsLocalRing R] : Prop where
  henselian : HenselianLocalRing R
  sepClosed : IsSepClosed (IsLocalRing.ResidueField R)
```

Properties of this representation, all deliberate:

* the map is **not** a field: every field is a property of the actual
  `algebraMap R₀ R`;
* there is **no** `provenance` / `hypothesisName` string field — source
  provenance belongs in docstrings, `SOURCE_LEDGER.md` and this census/report
  layer, not in proof-relevant mathematical data;
* it is **not** a caller-selectable `IsStrictHenselization : Prop`: the caller
  cannot choose the meaning, only supply proofs of fixed standard properties;
* `HenselianLocalRing` and `IsSepClosed (ResidueField R)` are Mathlib's actual
  classes, kept as properties of `R` alone so that instance search can consume
  them.

**Limitation, stated exactly**: an inhabitant of `StrictHenselianSourceExtension`
is *strictly weaker* than "`R` is the strict henselization of `R₀`"; the
universal property is absent from the toolchain and is therefore absent from the
formalization.  Nothing downstream may treat the structure as a definition of
strict henselization.

### 1.7 The spine and its scalar towers (constructed)

* `r0ToRPiLocalization : R₀[1/π] →+* R[1/π]` (construction);
* `r0_to_r_piLocalization_comm` (theorem, `IsLocalization.map_comp`), plus the
  pointwise `r0ToRPiLocalization_algebraMap` and
  `r0ToRPiLocalization_algebraMap_base`;
* `algebraR0PiRPi : Algebra (R₀[1/π]) (R[1/π])` — the canonical algebra
  structure derived from that map, with `algebraMap_R0Pi_RPi_eq`;
* `isScalarTowerR0R0PiRPi : IsScalarTower R₀ (R₀[1/π]) (R[1/π])` and
  `isScalarTowerOR0PiRPi : IsScalarTower O (R₀[1/π]) (R[1/π])`, both derived
  from the commuting square.

The two instances are `scoped`, so they are opt-in for consumers and cannot
perturb unrelated instance search.

### 1.8 Component and overlap `π`-localizations (constructed)

Built on the existing quotient-base API, with no new quotient definitions:

| object | declaration |
| --- | --- |
| `(R/I_i)[1/π]` | `componentPiLocalization O π I i` |
| `(R/(I_i+I_j))[1/π]` | `overlapPiLocalization O π I i j` |
| `R[1/π] → (R/I_i)[1/π]` | `rToComponentPiLocalization` |
| `R[1/π] → (R/(I_i+I_j))[1/π]` | `rToOverlapPiLocalization` |
| `(R/I_i)[1/π] → (R/(I_i+I_j))[1/π]` | `componentToOverlapPiLocalization` |

with the localization squares `r_to_component_piLocalization_comm`,
`r_to_overlap_piLocalization_comm`, `component_to_overlap_piLocalization_comm`,
their pointwise forms, and the triangle

```text
componentToOverlapPiLocalization_comp_rToComponent :
  (component → overlap) ∘ (R[1/π] → component) = (R[1/π] → overlap)
```

so that a later `H' := H₀'.baseChange …` and its component/overlap base changes
can be *constructions* consuming theorems, not caller-selected compatibility
data.

--------------------------------------------------------------------------

## 2. Named theorem suite for later base change

```text
r0_to_r_piLocalization_comm
r_to_component_piLocalization_comm
r_to_overlap_piLocalization_comm
component_to_overlap_piLocalization_comm
componentToOverlapPiLocalization_comp_rToComponent
r0ToRPiLocalization_algebraMap(_base)
rToComponentPiLocalization_algebraMap(_base)
rToOverlapPiLocalization_algebraMap(_base)
algebraMap_R0Pi_RPi_eq
```

--------------------------------------------------------------------------

## 3. Anti-conflation regression guard

A new guard in `RequestProject/Audit/GateTests.lean` (built by
`scripts/run_semantic_gates.sh`) fails the build if:

1. any declaration of the spine disappears (explicit required-name list);
2. any declaration of the module mentions `IsFractionRing` — the way
   `R₀[1/π]` could silently be conflated with `Frac(R₀)`;
3. any declaration of the module is stated or implemented through
   `AffineGroupHopf.genericFibre` / `toGenericFibre`;
4. the `R` layer acquires `IsDomain R`, `Field R` or `IsFractionRing R _`
   (checked by telescoping every declaration's type and inspecting the binders
   attached to the binder named `R`);
5. a canonical `π`-localization map stops being a definition built with
   `IsLocalization.map`, or becomes a field of the boundary structure (the
   fields of `StrictHenselianSourceExtension` are pinned to exactly
   `algebraMap_injective`, `isLocalHom`, `faithfullyFlat`, each required to be a
   proposition, with `String` and the `π`-localization constructions forbidden);
6. `PiLocalization` stops being `Localization.Away` of an `algebraMap` image, or
   any of the four localization declarations stops being that construction;
7. a project-local `IsUniformizer` (or `…Uniformizer`) predicate is introduced
   in this layer.

The guard is **not** a no-op: it was exercised against four deliberately wrong
fixtures in this round — adding `[IsDomain R]` to an `R`-layer theorem, adding a
`String`-typed field to `StrictHenselianSourceExtension`, adding a theorem with
an `IsFractionRing R K` hypothesis, and adding a `def IsUniformizer` — and each
produced the corresponding build failure.  All four fixtures were reverted.

Following the round's instructions, no costly reduced non-domain
strict-henselian toy example was built: the noncollapse of the component and
overlap quotients was already established in the previous round
(`AE3_QUOTIENT_BASE_INFRASTRUCTURE_REPORT.md`), and the anti-conflation work
here is at the API level.

--------------------------------------------------------------------------

## 4. What is **not** repaired by this round

* The public corrected-AE.3 package `VasiuAE3ActualSourceData` still carries the
  single `Frac(R)` generic-fibre layer (`K`, `fieldK`, `algebraRK`,
  `fractionRingRK`, `domainR`).  It was deliberately not migrated;
  see §10.2 of `GLOBAL_SOURCE_TYPE_CENSUS.md` and the Prompt-4 slot of the
  serialized order in `ARCHITECTURE_INVERSION_AE3_O_PI_R0_R_SELECTION.md`.
* No affine group lives over any `π`-localization yet; `GL(M)` as an affine
  group remains absent from both Mathlib and the project.
* The strict henselization itself remains an external boundary (§1.6).

Target status is unchanged by this round: Target H closed, Target O open,
Target M open.

--------------------------------------------------------------------------

## 5. Verification actually run

```text
lake build RequestProject.Conditional.AE3PiLocalizationBase   success, no warning from the module
lake build RequestProject.Audit.GateTests                      success, guard logs its summary
bash scripts/run_semantic_gates.sh                             gates PASS, 30 expectations met,
                                                               0 violations, no panic pattern
grep -nE 'PANIC|loose bvar|lean_panic_fn' AUDIT/build.log      no match
lake build                                                     success (8319 jobs)
```

Source scan of the new module: no `sorry`, no `admit`, no `axiom`, no `unsafe`,
no `implemented_by`, and no new suppression of any kind.
