# Global completed two-group tower — canonical data report

Date: 2026-07-23 (new-prompt Prompts 4/5)

This report records the state of the canonical raw completed stage family that
is to replace the arbitrary `WittLiftToCoverData.tower` input, and classifies
each field of the eventual `RawCompletedTwoGroupStageSystem` as requested by
Prompt 4 §8.

## What is completed and verified this round

### Foundational base-algebra interface (Prompt 4 §5/§9 blocker, resolved)

`RequestProject/Verified/StageBaseAlgebra.lean` (builds, `sorry`-free, axioms
`propext, Classical.choice, Quot.sound`):

* `TwoGroupTower.algebraMap_mem_stage` — `algebraMap A B a ∈ StageRing T i` for
  every invariant stage `A_i = B^{H_i}`.  Key fact: `SMulCommClass G A B` forces
  `g • algebraMap A B a = algebraMap A B a`, so the image of `A` is fixed by the
  whole group action and lies in each invariant subring.
* `TwoGroupTower.stageBaseHom : A →+* StageRing T i` and
  `TwoGroupTower.stageBaseAlgebra : Algebra A (StageRing T i)` — the canonical
  `A`-algebra structure on each global invariant stage.
* `TwoGroupTower.stageIncl_isScalarTower` — `A → A_i → B` is a scalar tower
  (`stageIncl` is `A`-linear).
* `TwoGroupTower.stageBaseHom_comp_adjacentHom` — `adjacentHom` commutes with the
  base structure, i.e. it is an `A`-algebra map.

This is exactly the interface that Prompt 4 §9 anticipated as a potential
blocker ("no canonical inclusion of a global invariant stage compatible with the
base `A`").  The inclusion `stageIncl : StageRing T i →+* B` was already present;
`SMulCommClass G A B` upgrades it to a genuine `A`-algebra inclusion.  **The
blocker is resolved, not merely identified.**

### Canonical stage ring type (Prompt 4 §2)

With `stageBaseAlgebra` in scope, the local-first canonical stage ring

```lean
CanonicalRawCompletedStage TG i :=
  TensorProduct (Localization.AtPrime p) R
    (TensorProduct A (Localization.AtPrime p) (StageRing TG i))
```

type-checks and carries a `CommRing` and an `Algebra R` structure (verified by
`#check`/`infer_instance` probes).  The adjacent stage map is constructible as

```lean
adjacentAlgHom TG hi : StageRing TG i →ₐ[A] StageRing TG (i+1)
```

(built from `adjacentHom` and `stageBaseHom_comp_adjacentHom`), and its double
base change

```lean
Algebra.TensorProduct.map (AlgHom.id (Localization.AtPrime p) R)
  (Algebra.TensorProduct.map (AlgHom.id (Localization.AtPrime p) (Localization.AtPrime p))
    (adjacentAlgHom TG hi))
```

is the intended `canonicalRawCompletedStageMap`.

## Remaining engineering to finish Prompt 4/5

The only obstacle to landing the full module in the build is **instance
plumbing**, not mathematics: `stageBaseAlgebra` is (correctly) `noncomputable`
and is *not* a global instance, so the `CommRing`/`Algebra` structures on
`CanonicalRawCompletedStage` are only available inside a `letI`/`attribute
[local instance]` scope.  To land the maps, sections, endpoint comparisons and
adjacent actions, the canonical-tower module must:

1. open a section with `attribute [local instance] TwoGroupTower.stageBaseAlgebra`
   (and the away/tensor scalar-tower instances), mirroring the technique used in
   `EtaleAwayBaseChange.lean` to avoid the `OreLocalization`/tensor diamonds;
2. define `canonicalRawCompletedStageMap` and prove `_tmul` / `_comp`;
3. derive `canonicalRawStageZeroEquiv` from `TG.zeroEquiv` and
   `canonicalTerminalRawComparison` from `TG.lastEquiv`, the latter producing
   exactly
   `CompletedRawTerminalComparison A B (Localization.AtPrime p) R
      (CanonicalRawCompletedStage TG TG.n)`
   via tensor associativity / `cancelBaseChange`;
4. build `canonicalCompletedStageSection` by restricting
   `coverLift.mapToCoverDVR : B →ₐ[V] V` through `stageIncl` and the completed
   evaluation `Dbase.evaluation`, at which point
   `WittLiftToCoverData.completedEvaluation_restricts` becomes load-bearing (see
   `WITT_COMPLETED_SECTION_COMPATIBILITY_AUDIT.md`);
5. base-change the verified adjacent quotient action to the canonical stage.

## Classification of the eventual raw-system fields

- **Definitionally constructed** (no new mathematics):
  `SemilocalStage` (= `CanonicalRawCompletedStage`), `stageCommRing`,
  `stageAlgebra`, `length` (= `TG.n`), `semilocalStageMap`
  (= `canonicalRawCompletedStageMap`).
- **Proved from global tower data** (available now, modulo the instance plumbing
  above): the adjacent-map compatibility (`_comp`), the zero endpoint
  (`canonicalRawStageZeroEquiv` from `TG.zeroEquiv`), the terminal comparison
  (`canonicalTerminalRawComparison` from `TG.lastEquiv`), and the stage sections
  (`canonicalCompletedStageSection` from `coverLift.mapToCoverDVR`,
  `stageIncl_isScalarTower`, `Dbase.evaluation`, `Dbase.compatibility`).
- **Standard commutative-algebra input** (to be isolated in a narrow
  `CanonicalCompletedTowerStandardData` package, Prompt 4 §7):
  `stageDecomposition`/`normalFactors` normality, henselian product
  decomposition, normal local factors, invariant base change.
- **Still genuinely geometric** (the last source-faithful inputs): the henselian
  product decomposition of each completed stage and the selected-branch
  comparison of Prompt 5 §2.

## Scope note

Prompts 1–3 are complete and verified.  Prompt 4's foundational base-algebra
interface (its identified §9 blocker) is resolved and in the build; the canonical
stage type and adjacent map are demonstrated constructible.  The remaining
map/section/comparison/action declarations are a self-contained instance-plumbing
+ tensor-associativity construction, documented above, and Prompt 5's assembly
(`WittLiftToCoverData.ofGlobalTwoGroupTower`) builds directly on them.  No
arbitrary raw stage family was introduced (Prompt 4 §9 discipline), and the
repository remains building and `sorry`-free.
