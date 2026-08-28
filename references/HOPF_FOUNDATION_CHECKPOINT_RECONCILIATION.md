# Hopf-foundation checkpoint reconciliation

Round: reconciliation pass before the base-change / AE.3 migration work.
This document records exactly what was changed in the repository's
authoritative status language, and what was *not* changed.

## 1. Status recorded in the authoritative documents

`PROJECT_STATUS.md`, `GLOBAL_SOURCE_TYPE_CENSUS.md` (new §12a) and `README.md`
now all record:

```text
Q-affine-group Hopf carrier foundation: IMPLEMENTED
functor of points:                      IMPLEMENTED
AE.3 Hopf representability pilot:       IMPLEMENTED
Hopf ideals / quotient Hopf algebras:   IMPLEMENTED
closed subgroups / kernels:             IMPLEMENTED
public AE.3 diagram migration:          NOT YET DONE
flat schematic closure:                 OPEN
```

Backing modules:

| item | module |
| --- | --- |
| Hopf carrier | `RequestProject/Concrete/AffineGroupHopf.lean` |
| functor of points | `RequestProject/Concrete/AffineGroupPoints.lean` |
| Hopf ideals, quotient Hopf algebras | `RequestProject/Concrete/HopfIdeal.lean` |
| closed subgroups, kernels, `μₙ` | `RequestProject/Concrete/AffineClosedSubgroup.lean` |
| AE.3 pilot | `RequestProject/Conditional/AE3AffineGroupHopfPilot.lean` |

### Explicitly *not* upgraded

`LocalAffineGroupDescentData` and `AffineGroupDescentEffectivity` keep the
classification `SOURCE_INDEXED_BUT_UNDER_TYPED`.  The concrete pilot exists, but
the public signatures still carry detached abstract `Group` carriers, so neither
is source-faithful.  No Moonen endpoint was strengthened in this pass.

### Priority table

The census priority table (§13) was updated: item #2 (the ℚ-algebraic-group
carrier) is recorded as **carrier built**, with the remaining work being the
migration of public signatures; item #3 (AE.3 representability) becomes the
first live item ("public AE.3 diagram migration: NOT YET DONE"); item #4
(schematic closure) becomes the second live item ("flat schematic closure:
OPEN") and its blocker is restated as *actual base change of affine groups*
plus flatness API, rather than the carrier.

## 2. Build-warning language corrected

The repository no longer claims anywhere in its status documents that "the only
build warning is the intentional fixture".  `PROJECT_STATUS.md` and `README.md`
now state:

```text
semantic gates: 0 warnings;
the full Lean build still emits ordinary linter/deprecation warnings that are
outside Target H.
```

`AUDIT/build.log` does contain ordinary Lean linter warnings (unused variables,
deprecations).  `0 semantic-gate warnings` does **not** mean
`0 Lake/Lean linter warnings`.  No unrelated linter warnings were cleaned in
this pass; that is deliberate.

(The single occurrence of the old phrasing that remains in the repository is
inside `ARISTOTLE_SUMMARY.md`, which this round is not permitted to modify.)

## 3. `μ_n` scope repair

In `RequestProject/Concrete/AffineClosedSubgroup.lean`:

| before | after |
| --- | --- |
| `muHopfIdeal (n : ℤ)` | `muPowerIdeal (n : ℤ)` (low-level, retained) |
| — | `muPowerSubgroup (n : ℤ)` (low-level closed subgroup) |
| `mu (n : ℤ)` | `mu (n : ℕ+)` — source-facing `μₙ` |
| `mem_mu_points_iff (n : ℤ)` | `mem_muPowerSubgroup_points_iff (n : ℤ)`, plus `mem_mu_points_iff (n : ℕ+)` |
| `mem_mu_points_iff_pow (n : ℕ)` | `mem_mu_points_iff_pow (n : ℕ+)` |
| `minusOnePoint_mem_mu_two` at `((2 : ℕ) : ℤ)` | at `(2 : ℕ+)` |

Reason: at `n = 0` the Laurent ideal `(T⁰ - 1) = 0` cuts out all of `𝔾ₘ`, and
negative `n` merely duplicates the subgroup for `-n`; neither is the source
group scheme `μₙ`.  The underlying theorem about `Tⁿ - 1` (all three
Hopf-ideal conditions on the generator) is unchanged — only its name and the
indexing of the source-facing wrapper changed.

New facts:

* `mu_index_pos (n : ℕ+) : 0 < (n : ℕ)`;
* `mu_eq_muPowerSubgroup`, `muPowerSubgroup_ideal`, `mu_ideal`.

### Regression

Two regressions were added.

1. A checked elaboration-failure fixture in the module itself: `mu ℚ 0` does
   not elaborate (`#guard_msgs` on the `OfNat ℕ+ 0` instance failure), i.e. the
   source-facing `μₙ` cannot be instantiated with `n = 0`.
2. An environment-level guard in `RequestProject/Audit/GateTests.lean`
   (cluster-5A block): it fails if `VasiuICM.AffineGroupHopf.mu` stops being
   `PNat`-indexed, or if `muPowerIdeal`, `muPowerSubgroup` or `mu_index_pos`
   disappear.

## 4. Verification

```bash
./scripts/run_semantic_gates.sh
rg -n 'PANIC|loose bvar|lean_panic_fn' AUDIT/build.log
lake build
```

Result recorded at the time of this commit:

```text
semantic gates: 0 violations, 113 findings
panic scan: clean
lake build: success
```

Target H remains `0 unsuppressed semantic-gate errors / 0 unsuppressed
semantic-gate warnings`.
