# Canonical tower — endpoint and padded-index audit (new-prompt Round, Prompt 1)

This audit records the two interface decisions taken before assembling the
canonical completed raw two-group system.

## Why `Dquot : FiniteGroupQuotientData A B G` is required at stage zero (Issue A)

The verified tower supplies `TwoGroupTower.zeroEquiv : StageRing T 0 ≃+* B^G`,
which identifies the bottom stage with the invariant subring `B^G` — **not** with
the completed-base source `A`.  For the zero-endpoint comparison with the base we
must additionally know that `A` *is* the ring of invariants, i.e. `A ≃ B^G`.

`TwoGroupTower.zeroBaseAlgEquiv` therefore takes
`Dquot : FiniteGroupQuotientData A B G` and builds `A ≃ₐ[A] StageRing T 0` with:

* forward map = the canonical base algebra map `A → A_0`
  (`Algebra.ofId A (StageRing T 0)`, underlying `stageBaseHom T 0`);
* injectivity from `Dquot.algebraMap_injective`;
* surjectivity from `Dquot.isInvariant`: every element of
  `A_0 = B^{H_0} = B^{⊤}` is `G`-fixed, hence in the image of `A`.

We do **not** claim `T.zeroEquiv` alone gives the zero endpoint, and we use no
noncanonical arbitrary ring equivalence.

## Why the padded stage index is used (Issue B)

`RawCompletedStageSystem.semilocalStageMap` is required for **every** `i : ℕ`,
but the global adjacent invariant map `T.adjacentAlgHom hi` exists only for
`hi : i < T.n`.  Rather than a repository-wide refactor of the raw interface, we
pad the finite tower:

```
canonicalStageIndex T i := min i T.n
```

Stages `CanonicalGlobalStage T i = StageRing T (min i T.n)` and their base
changes are constant once `i ≥ T.n`; the transition maps beyond the last stage
(Prompt 2) will be identities.  The arithmetic is captured by
`canonicalStageIndex_of_le/of_lt/zero/length/succ_of_lt/succ_of_not_lt`.

## Why no map beyond `T.n` is invented

For `i ≥ T.n`, `canonicalStageIndex T (i+1) = canonicalStageIndex T i` (both are
`T.n`), so the source and target padded stages coincide.  The eventual
transition map on that range is the identity, not a fabricated adjacent invariant
map.  No adjacent group action, invariant identity, or inclusion is asserted past
the finite tower's end.

## Build status

`lake build` succeeds (files `RequestProject/Verified/TwoGroupTowerBaseEndpoints.lean`
and `RequestProject/Conditional/GlobalCompletedTwoGroupTower.lean` compile with no
`sorry`).
