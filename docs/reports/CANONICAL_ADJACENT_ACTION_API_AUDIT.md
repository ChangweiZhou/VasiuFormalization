# Canonical Adjacent Action API Audit (Prompt 2, §1)

Exact existing signatures relevant to constructing the base-changed adjacent
action.  These are verified against the current build (Lean 4.28.0 / Mathlib
v4.28.0).

## Global adjacent quotient action (`RequestProject/Verified/AdjacentQuotientAlgAction.lean`)

```lean
TwoGroupTower.adjacentQuotientAction_fixes_base
    (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    [hN : ((T.H (i+1)).subgroupOf (T.H i)).Normal]
    (q : AdjacentQuotient T i hi) (a : StageRing T i) :
    adjacentQuotientAction T hi q (adjacentHom T hi a) = adjacentHom T hi a

TwoGroupTower.adjacentQuotientAlgAction
    (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    [hN : ((T.H (i+1)).subgroupOf (T.H i)).Normal] :
    letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
    AdjacentQuotient T i hi →*
      (StageRing T (i+1) ≃ₐ[StageRing T i] StageRing T (i+1))

TwoGroupTower.adjacentQuotientAlgAction_apply  -- (@[simp]) underlying = adjacentQuotientAction
TwoGroupTower.adjacentQuotientAlgAction_mk     -- coset representative compatibility
```

Normality instance supplier:
```lean
TwoGroupTower.adjacentQuotient_normal (T) {i} : i < T.n →
    ((T.H (i+1)).subgroupOf (T.H i)).Normal
```

The key property for base-change linearity is
`adjacentQuotientAction_fixes_base`: the quotient action fixes the image of the
adjacent map.

## Completed / relative base-change action (`RequestProject/Conditional/CompletedInvariantBaseChange.lean`)

```lean
completedAdjacentAut (σ : B ≃ₐ[A] B) :
    CompletedBaseChange A R B ≃ₐ[R] CompletedBaseChange A R B

completedAdjacentAction (ρ : Q →* (B ≃ₐ[A] B)) :
    Q →* (CompletedBaseChange A R B ≃ₐ[R] CompletedBaseChange A R B)

completedAdjacentAction_tmul  -- (@[simp]) q (r ⊗ b) = r ⊗ ρ q b

isInvariant_baseChange_of_card_isUnit [Fintype Q] (ρ) (hInv) (hCard : IsUnit (card Q : R)) :
    Algebra.IsInvariant R (CompletedBaseChange A R B) Q

isInvariant_baseChange_orderTwo [Fintype Q] (ρ) (hInv)
    (hcard : Fintype.card Q = 2) (hTwo : IsUnit (2 : R)) :
    Algebra.IsInvariant R (CompletedBaseChange A R B) Q
```

Here `CompletedBaseChange A R B := TensorProduct A R B` (from
`CompletedBaseChange.lean`).

## Padded canonical quotient (`RequestProject/Conditional/CanonicalAdjacentQuotient.lean`)

```lean
CanonicalAdjacentQuotient T i := if hi : i < T.n then T.AdjacentQuotient i hi else PUnit
-- for hi : i < T.n,  CanonicalAdjacentQuotient T i = T.AdjacentQuotient i hi  (by dif_pos)
canonicalAdjacentGroup, canonicalAdjacentFintype   -- instances
canonicalAdjacentCardTwo (T) (i) (hi : i < T.n) : Fintype.card (CanonicalAdjacentQuotient T i) = 2
```

## Padded canonical stages / maps (`RequestProject/Conditional/GlobalCompletedTwoGroupTower.lean`)

```lean
canonicalStageIndex T i := min i T.n
CanonicalGlobalStage T i := T.StageRing (canonicalStageIndex T i)
CanonicalRawCompletedStage T p R i :=
    R ⊗_{A_p} (A_p ⊗_A T.StageRing (canonicalStageIndex T i))   -- A_p = Localization.AtPrime p
canonicalGlobalStageMap T i : CanonicalGlobalStage T i →ₐ[A] CanonicalGlobalStage T (i+1)
    -- adjacentAlgHom in range, congr-identity past the end
canonicalGlobalStageMap_coe : (canonicalGlobalStageMap T i x : B) = (x : B)
canonicalRawCompletedStageMap T p R i : CanonicalRawCompletedStage T p R i →ₐ[R] ... (i+1)
    -- double base change of canonicalGlobalStageMap; canonicalRawCompletedStageMap_tmul
stageCongrAlgHom T (h : a = b) : StageRing T a →ₐ[A] StageRing T b   -- index congruence
```

## Target field shapes (`RawCompletedTwoGroupStageSystem`, `RequestProject/Conditional/RelativeAdjacentBridge.lean`)

For `i < length`, with `SemilocalStage i := CanonicalRawCompletedStage T p R i` and
the lower-stage algebra structure `(semilocalStageMap i).toRingHom.toAlgebra`
(i.e. induced by `canonicalRawCompletedStageMap`):

```lean
adjacentAction i hi :
    AdjacentQuotient i →* (SemilocalStage (i+1) ≃ₐ[SemilocalStage i] SemilocalStage (i+1))
adjacentInvariant i hi :
    Algebra.IsInvariant (SemilocalStage i) (SemilocalStage (i+1)) (AdjacentQuotient i)
adjacentMapInjective i hi : Function.Injective (semilocalStageMap i)
adjacentFinite i hi : Module.Finite (SemilocalStage i) (SemilocalStage (i+1))
```

## Recommended construction route (no reimplementation of a quotient action)

1. `canonicalGlobalAdjacentAction`: transport `adjacentQuotientAlgAction T hi`
   across the proof-irrelevant identification
   `CanonicalAdjacentQuotient T i = T.AdjacentQuotient i hi` and the index
   congruences `canonicalStageIndex_of_lt`/`_succ_of_lt` (via `stageCongrAlgHom`
   packaged as `AlgEquiv`), landing on `CanonicalGlobalStage`.
2. Restrict scalars to `A` (`AlgEquiv.restrictScalars A`), then base change the
   automorphism to the exact carrier `CanonicalRawCompletedStage (i+1)` by the
   double `Algebra.TensorProduct.map` used in `canonicalRawCompletedStageMap`
   (this lands on the exact carrier — no tensor-associativity equiv needed).
3. Upgrade the resulting `≃ₐ[R]` automorphism to `≃ₐ[SemilocalStage i]` by
   proving its `commutes'` over `SemilocalStage i`, i.e. that it fixes the image
   of `canonicalRawCompletedStageMap`.  On pure tensors this reduces to
   `adjacentQuotientAction_fixes_base` (the global action fixes the adjacent
   image) via `canonicalGlobalStageMap_coe`.
4. Invariant identity: two applications of `isInvariant_baseChange_orderTwo`
   using `canonicalAdjacentCardTwo` and `IsUnit (2 : ·)`.
5. Injectivity: `canonicalRawCompletedStageMap` is a double flat base change of
   the injective global adjacent inclusion; use flatness of localization and of
   `Dbase.baseMap` (faithfully flat).
6. Finiteness: base-change module-finiteness of the global adjacent extension
   twice.
