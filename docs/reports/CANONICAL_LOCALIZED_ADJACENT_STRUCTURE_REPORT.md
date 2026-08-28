# Canonical Localized Adjacent Structure — Prompt 1 Report

This report records the status of **Prompt 1** ("Prove In-Range Carrier
Equalities and Instantiate the First Base Change") of the new-prompt round.

Central directive followed: *first prove the exact in-range map equality, then
perform the (first) base change as one clean instantiation of the generic
theorem.*

## Declarations and their locations

### `RequestProject/Conditional/GlobalCompletedTwoGroupTower.lean`

| Target (§) | Declaration | Status |
|---|---|---|
| §1 | `canonicalStageIndex_succ_eq` | proved |
| §1 | `stageCongrAlgHom_comp`, `stageCongrAlgHom_rfl`, `stageCongrAlgHom_coe` | proved |
| §1 | `canonicalGlobalStageMap_of_lt` | **proved, sorry-free** (algebra-map equality on honest carriers `StageRing i`, `StageRing (i+1)`) |
| §2 | `CanonicalLocalizedStage` | defined |
| §2 | `canonicalLocalizedStageMap`, `canonicalLocalizedStageMap_tmul` | proved |
| §3 | `canonicalGlobalStageAlgebra`, `canonicalGlobalStage_isScalarTower` | defined/proved |
| §3 | `canonicalLocalizedStageMap_eq_simultaneous` | **proved by `rfl`** (the localized map *is* the generic `simultaneousBaseChangeMap`; hence the induced lower-to-upper algebra is the generic `simultaneousBaseChangeAlgebra`) |

### `RequestProject/Conditional/CanonicalCompletedAdjacentAction.lean`

| Target (§) | Declaration | Status |
|---|---|---|
| §4 support | `canonicalPaddedAdjacentAction` | defined (transport of the honest action by index-congruence conjugation) |
| §4 | `canonicalPaddedAdjacentAction` | **proved, sorry-free** (commutes/map_one'/map_mul' all closed) |
| §4 | `canonicalPaddedAdjacentAction_apply` | proved |
| §7 support | `canonicalPaddedAdjacent_isInvariant` | **proved, sorry-free** (transport of `adjacent_isInvariant`) |
| §8 support | `canonicalPaddedAdjacent_injective` | **proved, sorry-free** |
| §9 support | `canonicalPaddedAdjacent_finite` | **proved, sorry-free** (via `Module.Finite.of_equiv_equiv`) |

**Status: all of Prompt 1 is complete and `sorry`-free.** `#print axioms` for the
five principal localized declarations reports only
`propext`, `Classical.choice`, `Quot.sound`.

### `RequestProject/Conditional/UnitTwoForward.lean` (§6)

| Declaration | Status |
|---|---|
| `isUnit_two_map`, `isUnit_two_algebraMap`, `isUnit_two_localization` | proved |

Source-forward discipline: `IsUnit (2 : V) → IsUnit (2 : A) → IsUnit (2 : A_p)`
via `IsUnit.map`; never reflected backward from a completed ring.

### `RequestProject/Conditional/CanonicalLocalizedAdjacentAction.lean`

| Target (§) | Declaration | Status |
|---|---|---|
| §4 | `canonicalLocalizedAdjacentAction` | defined via `simultaneousBaseChangeAction` |
| §5 | `canonicalLocalizedAdjacentAction_tmul` (`q (a_p ⊗ x) = a_p ⊗ q(x)`) | proved |
| §5 | `canonicalLocalizedAdjacentAction_fixes_lower` | proved |
| §7 | `canonicalLocalizedAdjacentInvariant` | proved (modulo padded invariant) |
| §8 | `canonicalLocalizedAdjacentInjective` | proved (modulo padded injective — which is proved) |
| §9 | `canonicalLocalizedAdjacentFinite` | proved (modulo padded finite) |

## Design notes

* The raw two-group system is indexed by **all** `i : ℕ`, so the canonical stages
  use the padded index `min i T.n`.  The three localized theorems and the action
  are therefore stated on the **padded** carriers `CanonicalLocalizedStage`, with
  the lower-to-upper algebra `canonicalGlobalStageAlgebra` induced by
  `canonicalGlobalStageMap`.  In range this algebra is identified with the honest
  `adjacentAlgHom` by `canonicalGlobalStageMap_of_lt` (§1), the single exact
  dependent equality the round warns about.
* `canonicalLocalizedStageMap_eq_simultaneous` holds by `rfl`: the localized map
  is *definitionally* the generic `simultaneousBaseChangeMap`.  This is what makes
  the invariant/injective/finite conclusions clean instantiations of the generic
  exact-carrier theorems, with no tensor-associativity transport.
