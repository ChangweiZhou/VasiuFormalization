# Architecture inversion, cluster 3 — reflex fields and their compositum

Date: 2026-08-08.  Selection document: `ARCHITECTURE_INVERSION_CLUSTER_3_SELECTION.md`.

This is an **architecture inversion**, not a construction of `E(G,X)`.  What
changed is the *type* of the reflex-field notions and the *ownership* of the
composition law; the source-specific values remain external.

## 1. What the source says

Vasiu, `math/0307098`:

* §2.6 — `E(G,X)` is the subfield of `ℚ̄` corresponding to the stabiliser of the
  class `c(X)` of the Hodge cocharacter `μ_x` in `Gal(ℚ̄/ℚ)`.  In particular it
  is a subfield of **one fixed algebraic closure** of `ℚ`, and it is a number
  field.
* §6.5.1.1 c) — the reflex field of the cover is the **composite field** of
  `E(G,X)` and `E(Res_{K/ℚ}𝔾_m, h_T)`.  A compositum only makes sense because
  both fields sit inside the same `ℚ̄`.

## 2. What was wrong

`VasiuICM.HodgeCoverTheory` carried

```lean
ReflexFieldObject : Type u
ReflexField : ShimuraDatum → ReflexFieldObject
ReflexComposite : ReflexFieldObject → ReflexFieldObject → ReflexFieldObject
ToricReflexField : ShimuraDatum → ReflexFieldObject
```

so the caller chose the ambient type *and* the composition law.  Nothing in the
compatibility statement was field-theoretic; the toy model instantiated it with
`ℕ` and `Nat.lcm`, which is a legitimate model of the old signature and shows
exactly how little the old statement said.

## 3. Ambient-field decision (probes)

The following compiled against the pinned toolchain/Mathlib before any
implementation:

```lean
AlgebraicClosure ℚ                       -- ✓ Field instance
IntermediateField ℚ (AlgebraicClosure ℚ) -- ✓, complete lattice
IntermediateField.finiteDimensional_sup  -- ✓
sup_comm, sup_assoc, sup_idem            -- ✓
(⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) with FiniteDimensional ℚ ⊥ -- ✓
IntermediateField.finrank_sup_le         -- ✓ (used for the degree bound)
```

The `AlgebraicClosure ℚ` API was **not** materially worse than the `ℂ` API for
this purpose, so **no fallback to `ℂ` was needed**: the codomain is
`IntermediateField ℚ (AlgebraicClosure ℚ)`, Vasiu's exact ambient field, and no
auxiliary embedding `ℚ̄ ↪ ℂ` occurs anywhere.

The only cost observed is that `AlgebraicClosure.instField` has no executable
code, so definitions producing reflex fields are `noncomputable`.  This is
recorded rather than worked around; it affects nothing but code generation, and
several model definitions (`trivialTheory`, `toyHodgeCoverTheory` and their
dependents) are now marked `noncomputable` for that reason.

## 4. What was built

`RequestProject/Concrete/ReflexNumberField.lean`:

```lean
structure ReflexNumberField where
  field : IntermediateField ℚ (AlgebraicClosure ℚ)
  finiteDimensional : FiniteDimensional ℚ field
```

* `instFiniteDimensional` installs the finiteness **only** for fields packaged
  as reflex fields — it is not a global instance on all intermediate fields;
* `ext` / `ext_iff'`: wrapper equality is equivalent to equality of `.field`,
  because `FiniteDimensional` is a `Prop`;
* `rat`: the bottom subfield `⊥`, i.e. `ℚ` itself;
* `composite E₁ E₂`: underlying field `E₁.field ⊔ E₂.field`, finite-dimensional
  by `IntermediateField.finiteDimensional_sup`.

Proved laws (all theorems, none of them fields of `HodgeCoverTheory`):

| law | statement |
| --- | --- |
| `composite_comm` | `composite E₁ E₂ = composite E₂ E₁` |
| `composite_assoc` | `composite (composite E₁ E₂) E₃ = composite E₁ (composite E₂ E₃)` |
| `composite_idem` | `composite E E = E` |
| `le_composite_left` | `E₁.field ≤ (composite E₁ E₂).field` |
| `le_composite_right` | `E₂.field ≤ (composite E₁ E₂).field` |
| `composite_le` | the compositum is the least such field |
| `composite_rat_left/right` | `ℚ` is neutral |
| `finrank_composite_le` | `[E₁·E₂ : ℚ] ≤ [E₁:ℚ]·[E₂:ℚ]` (optional degree bound, from `IntermediateField.finrank_sup_le`) |

## 5. Refactor of the signature

`VasiuICM.HodgeCoverTheory` now has

```lean
ReflexField      : ShimuraDatum → ReflexNumberField
ToricReflexField : ShimuraDatum → ReflexNumberField
```

and no `ReflexFieldObject` / `ReflexComposite`.  Both functions stay **external**
because they encode source-specific values that cannot be constructed before
actual Shimura data and Hodge cocharacters exist.

Compatibility statements (in `GoodHodgeCoverData`,
`ProductReflexAndIsogenyTheorem` and `ClassicalAdjointHodgeTheorems`) now read

```lean
T.ReflexField CoverDatum =
  ReflexNumberField.composite (T.ReflexField A.Datum) (T.ToricReflexField CoverDatum)
```

The equality is stated at the `ReflexNumberField` level; this is robust because
of the `ext` lemma above, and the `.field`-level form is available as the
theorem `GoodHodgeCoverData.reflexField_eq_sup`.

New consequences, previously absent (they were not even statable):

```lean
GoodHodgeCoverData.reflexField_base_le   -- E(G,X)   ≤ E(cover)
GoodHodgeCoverData.toricReflexField_le   -- E(toric) ≤ E(cover)
GoodHodgeCoverData.reflexField_finiteDimensional
```

## 6. Models

* trivial model (`RequestProject/Audit/TrivialMoonenModel.lean`): the
  reflex-field component is no longer `PUnit`; both functions are constantly
  `ReflexNumberField.rat` (the bottom field `⊥ = ℚ`), and the compatibility is
  discharged by `composite_idem`.  **This does not defeat trivializability**:
  the model still compiles, so every endpoint quantified over the signature is
  still semantically trivializable.  The trivial model remains a trivial
  semantic model.
* toy model (`RequestProject/Audit/NontrivialToyModel.lean`): same change; its
  nontriviality continues to come from the other components, not from the
  reflex fields.

## 7. Regression gate

`RequestProject/Audit/GateTests.lean` gained a cluster-3 guard which fails the
build if `ReflexFieldObject` or `ReflexComposite` reappears **among the fields of
`VasiuICM.HodgeCoverTheory`** — the check is scoped to that structure's field
list, so an unrelated abstract type or operation with a similar name elsewhere
is not banned.  It also requires `ReflexField`/`ToricReflexField` to take values
in `VasiuICM.ReflexNumberField` and the five compositum laws to exist.

## 8. Verification

```text
lake build RequestProject.Concrete.ReflexNumberField           ✔
lake build (whole project, 8306 jobs)                          ✔
./scripts/run_semantic_gates.sh                                exit 0
rg -n 'PANIC|loose bvar|lean_panic_fn' AUDIT/build.log          no matches
```

The post-cluster-3 gate figures are recorded in §10 of this file.

## 9. Acceptance criteria

| criterion | status |
| --- | --- |
| reflex fields are actual finite subfields of one fixed algebraic closure | met |
| compositum is the actual field join | met |
| compositum laws proved | met (8 laws + degree bound) |
| only the values `E(G,X)` and the toric reflex field remain external | met |
| Moonen/preabelian endpoints remain blueprint-classified | unchanged; no endpoint was added, removed or reclassified |

## 10. Post-run gate figures

The panic-free gate run after this cluster reports exactly the frozen baseline
of `PANIC_FREE_GATE_BASELINE_41.md`:

```text
0 violations, 41 warnings, 112 informational
```

so the inversion introduced no new authored discarded-evidence class and closed
none.  `./scripts/run_semantic_gates.sh` exits `0` and the panic scan of
`AUDIT/build.log` is empty.

A subsequent, independent burn-down round then reduced the G5a count from `41`
to `3` (`DISCARDED_EVIDENCE_BURNDOWN_3.md`); that change is unrelated to this
cluster.
