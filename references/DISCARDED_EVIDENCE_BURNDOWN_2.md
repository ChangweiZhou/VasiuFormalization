# Discarded-evidence burn-down 2

Date: 2026-08-08.

This is the second authored-evidence burn-down.  It is the first one measured
against a **panic-free** gate runner (see `SEMANTIC_GATE_PANIC_AUDIT.md`); the
earlier figures 45, 59 and 60 were produced by runners that either predate the
current G5a detector or ran while the Lean metaprogram was panicking, and are
*not* used as the baseline here.

---

## 1. Baseline

```text
start                = 70
detector             = G5a, current version (telescoping / loose-bvar-safe)
deduplication key    = (decl, binder, Expr.hash(value), Expr.hash(type))
scope                = non-audit modules of RequestProject
```

Caveat, repeated verbatim from the gate specification:

```text
deduplicated authored-binder classes, not exact source sites.
```

A G5a warning is one *class* of authored binder whose elaborated value is a
proof that the surrounding term never mentions.  One authored source line can
produce several classes (the elaborator copies a proof fragment that occurs in
a `have`'s *type* once per use site, and each copy has a different
`Expr.hash`), and conversely one class can cover several source lines.

The panic-free start count was produced by

```bash
./scripts/run_semantic_gates.sh
rg -n 'PANIC|loose bvar|lean_panic_fn' AUDIT/build.log   # no matches
```

giving `0 violations, 70 warnings, 112 informational`.

---

## 2. Obvious decorative sites removed first

Every candidate was read in source before being touched.  A binder was removed
only when all four of the following held:

* the source term is genuinely not referenced later in the proof;
* removing it leaves the theorem statement and the proof strategy unchanged;
* the module rebuilds;
* no stronger hypothesis is introduced anywhere.

| site | file | edit |
| --- | --- | --- |
| `VasiuICM.span_coe_prod_eq_top` (`let hP`) | `RequestProject/Concrete/GoodLattice.lean:298` | dropped `with hP` from `set P := …`; the `set` itself is kept, so the goal abstraction is unchanged |
| `VasiuICM.Verified.good_everywhere_of_dense_separate_kummer_lifts` (`let hP`) | `RequestProject/Verified/SeparateKummerFamily.lean:69` | dropped `with hP` from `set P := …` |
| `VasiuICM.Audit.NontrivialToyModel.toyRatLattice_spans` (`with hP`) | `RequestProject/Audit/NontrivialToyModel.lean:198` | dropped `with hP`; audit modules are outside G5a's scope, so this does **not** change the metric — it was cleaned for consistency only |

Note on `set ... with h`: dropping only the `with h` clause does not change what
`set` does to the goal, so this is a pure removal of an unused name, not a
change of tactic behaviour.  A `set ... with h` whose `h` *is* later used was
left alone; none was encountered among the candidates above.

---

## 3. The one concentrated family

Chosen family (second in the requested preference order, because the first,
`Sl2StringPositionRecovery`, contributes only 2 classes):

```text
VasiuICM.BasedSl2StringSumData.positionSubmodule_eq_span_singleton
RequestProject/Verified/Sl2StringSumRecovery.lean
```

It accounted for 27 of the 70 classes (report entries 38–64).

### 3.1 What was actually there

Three distinct phenomena, only two of which are source defects.

**(a) A verbatim duplicated helper block (38 lines).**
`apply le_antisymm` was issued *before* the shared helpers `E_pow_aux` and
`E_pow_basis` were established, so those helpers were in scope for the first
goal only, and the second goal re-proved them by a character-for-character
copy.  Repair: move `apply le_antisymm` below the helper `have`s, so both goals
see the single copy, and delete the duplicate.  This is a structural
simplification; no statement and no hypothesis changed.

**(b) Decorative arithmetic scaffolding before `omega` (14 lines).**
Five occurrences of the pattern

```lean
have h1 : j.val + (D.dimension σ - r.val) < r.val + (D.dimension σ - r.val) := …
have h2 : r.val + (D.dimension σ - r.val) = D.dimension σ := …
omega
```

together with `have hj_lt`, `have hdim_pos`, `have hpos` and one `have hj_sum`.
In each case `omega` closes the goal from the `Fin` bounds and the ambient
hypotheses alone and does not reference `h1`/`h2` in the certificate it emits —
which is exactly why G5a saw them.  Each was removed individually and the
module rebuilt.

**(c) Detector duplication (13 classes).**
The remaining classes are *not* separate source sites.  The proof fragment

```lean
⟨j.val + (D.dimension σ - r.val), by
  have h1 : … ; have h2 : … ; omega⟩
```

occurs inside the **type** of `hE_map_lt_r` (and symmetrically of
`hF_map_gt_r`).  The elaborator instantiates that type once per use site, so a
single authored binder shows up as several classes with different
`Expr.hash`es.  Per the standing instruction, this is recorded as detector
duplication; no source code was deleted in order to move the metric.

### 3.2 Accounting for the 27 classes

| kind | classes |
| --- | --- |
| distinct authored unused binders (`h1`×5, `h2`×5, `hj_lt`, `hdim_pos`, `hj_sum`, `hpos`) | 14 |
| repeated elaborator copies of two authored fragments | 13 |
| **total** | **27** |

All 27 are now closed: 14 by deleting the authored binder, 13 because the
fragments they duplicated were themselves simplified away.

---

## 4. The metric, honestly

```text
panic-free start count        = 70
source edits made             = 4 files touched
                                (1 theorem restructured, 3 `with h` clauses dropped)
detector false positives
  corrected                   = 0 detector changes;
                                13 of the 70 classes were *classified* as
                                detector duplication rather than treated as
                                source defects
new warnings introduced       = 0
end count                     = 41
net closure                   = 29
```

Separately, and deliberately **not** equated with the G5a figure:

```text
number of actual source lines removed  = 52
number of actual source lines edited
  (not removed)                        = 4
```

of which 38 removed lines are the duplicated helper block and 14 are decorative
`have` lines.  So 29 G5a classes closed corresponds to 14 deleted authored
binders plus one structural de-duplication — the counts are of different
things and should not be compared.

Residual Lean linter warnings in the edited module are unchanged, except that
one `unusedSimpArgs` warning disappeared together with the duplicated block.

---

## 5. Remaining 41 classes

The residue is spread thinly.  The largest remaining clusters are
`ChevalleyRootHomomorphismFormulaData.*` (7 classes, over three declarations
including one auto-generated `_proof_10`) and
`polynomialAtEnd_commute_of_commute` (4 classes).
`Sl2StringPositionRecovery` retains 2 (`ker_E_pow`/`ker_F_pow`), and the
truncated-exponential material retains 6 spread over four theorems
(`truncatedExp_coefficient_convolution`, `truncatedExp_nilpotent_convolution`,
`factorialInverseCoefficient_mul_factorial`, `baseChange_truncatedExp`).  No
single further family would close more than about a sixth of the residue, so
the next burn-down should either take several small families at once or invest
in reducing detector duplication rather than in source edits.

---

## 6. Verification

```bash
./scripts/run_semantic_gates.sh                        # exit 0
rg -n 'PANIC|loose bvar|lean_panic_fn' AUDIT/build.log # no matches
lake build                                             # succeeds
```

Post-edit gate report:

```text
0 violations, 41 warnings, 112 informational, 153 findings
semantic gate regression suite: 30 expectations met
```

The regression suite still detects the decorative case split and the
authored-binder fixtures, and the cluster-2 source-fidelity fixtures still
hold.
