# Canonical raw completed system — assembly report (new-prompt Prompt 2)

## Status summary

| Prompt 2 section | Deliverable | Status |
|---|---|---|
| §1 | `singletonPiAlgEquiv`, `singletonHenselianDecomposition` (+ `factorProjection`/`factorIdempotent`/`decomposition` simp lemmas) | **Done, sorry-free** |
| §2 | `algEquiv_eq_refl_of_equiv_base`, `singletonHenselianFactorFunctoriality` | **Done, sorry-free** |
| §3 | `singletonNormalLocalFactorPackage` | **Done, sorry-free** |
| §4 | `canonicalZeroSelectedFactorEquiv` (+ the zero-stage decomposition/functoriality/normal via the combined family) | **Done, sorry-free** |
| §5 | `CanonicalPositiveStageDecompositionData` | **Done, sorry-free** |
| §6 | `canonicalStageDecomposition`, `canonicalStageFunctoriality`, `canonicalStageNormalFactors` (+ `_zero`/`_pos` simp lemmas) | **Done, sorry-free** |
| §7 | `TwoGroupTower.stageZero_isNoetherian`, `TwoGroupTower.stageZero_to_top_moduleFinite` | **Done, sorry-free** |
| §8 | `RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower` | **Done, sorry-free** |
| §9 | `ofGlobalTwoGroupTower_*` formula theorems | **Done, sorry-free** |

The whole library builds cleanly (`lake build`, 8128 jobs) and every new
declaration listed as *Done* verifies with only `propext`, `Classical.choice`,
`Quot.sound`.

## Files added

* `RequestProject/Conditional/SingletonHenselianDecomposition.lean` — §1–§3.
* `RequestProject/Conditional/CanonicalStageZeroInstances.lean` — §7.
* `RequestProject/Conditional/CanonicalStageDecomposition.lean` — §4, §5, §6.

## Design notes

* `HenselianFiniteAlgebraDecomposition.Factor` was generalized from `Type` to
  `Type*` (Prompt 1) so that the singleton stage-zero decomposition can use the
  completed base `R` (in a nonzero universe) as its unique local factor.
* The zero and positive stages are combined through a single bundled
  `StageDecompBundle` (decomposition + functoriality + normal-factor package)
  matched by cases on `i = 0`.  Bundling keeps every branch internally
  consistent, avoiding cross-definition unification through the equation-compiler
  matcher.
* At the stage-zero singleton, the completed base equivalence
  `canonicalStageZeroWholeEquiv T Dquot p R` carries the tensor-product
  `Semiring`/`Algebra` instances of `CanonicalRawCompletedStage`, whereas the
  generic singleton constructors re-synthesize `[CommRing C]`.  These are
  definitionally equal but the unifier needs the carrier `C` pinned explicitly
  (`(C := CanonicalRawCompletedStage T p R 0)`) to avoid an instance-diamond
  mismatch on the dependent functoriality/normal fields.

## Positive-stage interface redundancy (recorded per Prompt 2, §5)

`CanonicalPositiveStageDecompositionData` currently supplies decomposition,
functoriality, and normal-factor data at *every* positive stage `i`, including
padded post-terminal stages `i > T.n` where the canonical raw stage is held
constant at the terminal stage.  This is a permitted interface redundancy for
this assembly round (an interface refinement, not a mathematical gap).

## §8/§9 landed

`RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower` and its
`ofGlobalTwoGroupTower_length/_stage/_stageMap/_stageSection` formula lemmas are
landed and sorry-free in
`RequestProject/Conditional/CanonicalRawCompletedSystem.lean`; they verify with
only `propext`, `Classical.choice`, `Quot.sound`.  The constructor was
subsequently made load-bearing by
`WittLiftToCoverData.ofGlobalTwoGroupTower` (in
`RequestProject/Conditional/WittLiftToCoverAdapter.lean`), which derives both the
Witt adapter's raw `tower` and its `terminalRawComparison` from the global
two-group tower and is consumed by
`formallyEtaleLocalRing_of_globalTwoGroupTower`.

The original assembly plan (retained for reference) was as follows.

The constructor `RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower` will
assemble the raw system from `Dquot`, `T`, the cover Witt-lift point `w`, the
completed-local base data `Dbase`, the restriction hypothesis `hRestricts`, the
source unit `hTwoA : IsUnit (2 : A)`, and `positiveStageDecomposition`, taking:

```
length            := T.n
SemilocalStage    := CanonicalRawCompletedStage T (w.basePrime π) R
stageDecomposition:= canonicalStageDecomposition …
stageFunctoriality:= canonicalStageFunctoriality …
normalFactors     := canonicalStageNormalFactors …
stageSection      := canonicalCompletedStageSection …
semilocalStageMap := canonicalRawCompletedStageMap …
sectionCompatible := canonicalCompletedStageSection_compatible …
zeroEquiv         := canonicalZeroSelectedFactorEquiv …
AdjacentQuotient  := CanonicalAdjacentQuotient T
adjacentAction    := canonicalCompletedAdjacentAction …
adjacentInvariant := canonicalAdjacentInvariant …
adjacentMapInjective := canonicalAdjacentMapInjective …
adjacentFinite    := canonicalAdjacentFinite …   (installing the §7 zero-stage
                    Noetherian/finite instances internally)
```

All fourteen field-suppliers already exist and are proved; landing §8 is an
integration task requiring the same explicit-carrier instance pinning used in
§4–§6 so that the `adjacentAction` algebra (`simultaneousBaseChangeAlgebra`)
aligns definitionally with the structure's expected
`(semilocalStageMap i).toRingHom.toAlgebra`.
