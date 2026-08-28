# Away-Tensor Base-Change — completion report

## Summary

The three remaining executable `sorry`s were all instances of the single generic
fact *"away localization commutes with tensor-product base change"*.  That fact
is now proved once and used to close all three gaps.  The repository is
`sorry`-free.

## The generic equivalence and base-change theorem

File `RequestProject/Scratch/AwayTensorBaseChange.lean`.

* `awayAlgebra` — a `@[reducible] noncomputable` helper installing the away-map
  algebra `Localization.Away π → Localization.Away (algebraMap R E π)` over
  generic ring parameters.  Building it generically is what avoids the
  `OreLocalization` semiring diamond that blocks a direct ascription on the
  concrete term `TensorProduct A A' B`; because it is reducible it is
  definitionally the instance used by the predicate `EtaleAwayFromUniformizer`.
* `awayAlgebra_isScalarTower` — the corresponding scalar tower
  `R → R[1/π] → E[1/π]`.
* `EtaleAwayFromUniformizer.baseChange` — the decisive generic theorem:

  ```
  (s : A) (h : EtaleAwayFromUniformizer A B s) :
      EtaleAwayFromUniformizer A' (TensorProduct A A' B) (algebraMap A A' s)
  ```

  Proof: convert `h` to `Algebra.Etale A[1/s] B[1/s]`, base-change along
  `A[1/s] → A'[1/s]` with `Algebra.Etale.baseChange`, and transport across the
  comparison
  `A'[1/s] ⊗_{A[1/s]} B[1/s] ≃ₐ[A'[1/s]] (A' ⊗_A B)[1/s]`.
  The comparison is assembled from two localization pushouts
  (`Algebra.isPushout_of_isLocalization` / `Algebra.IsPushout.equiv`) glued by
  `Algebra.TensorProduct.congr` and two `Algebra.TensorProduct.cancelBaseChange`
  cancellations, then finished with `Algebra.Etale.of_equiv`.
* `etaleAway_baseChange_generic` — the same principle in fully abstract
  (pushout) form, kept as a reusable statement.
* `EtaleAwayFromUniformizer.of_algEquiv` — transport of étale-away across a
  whole-algebra `R`-equivalence of the targets, via
  `localization_pi_equiv_of_algEquiv` and `EtaleAwayFromUniformizer.of_equiv`
  (the `localizedTargetEquiv` route).

## Algebra-map / uniformizer identities used

* `algebraMap A (A' ⊗_A B) s = algebraMap A' (A' ⊗_A B) (algebraMap A A' s)`
  holds by `rfl` (the tensor's `A`-algebra structure factors through `A'`), which
  keeps `Ts` in a single description.
* `Algebra.algebraMapSubmonoid_powers` identifies `algebraMapSubmonoid E (powers s)`
  with `powers (algebraMap _ E s)`, exposing the `IsLocalization.Away` instances.
* `IsScalarTower.algebraMap_apply V A (Localization.AtPrime p) π` reconciles the
  vertical parameter `algebraMap V (AtPrime p) π` with
  `algebraMap A (AtPrime p) (algebraMap V A π)`.

## The two applications of generic base change

1. `rawLocalCover_etaleAway_of_globalGenericEtale`
   (`RequestProject/Verified/RawLocalCoverAtPrime.lean`):
   `etaleAway_of_genericallyEtale` gives global generic étaleness, then
   `EtaleAwayFromUniformizer.baseChange` along `A → A_p` yields generic étaleness
   of `RawLocalCoverAtPrime A B p = A_p ⊗_A B`, stated through the unified
   predicate.  `EtaleAwayForMap` and `rawLocalCoverMap` were removed.
2. `completedRaw_etaleAway_of_rawLocal_etaleAway`
   (`RequestProject/Conditional/CompletedRawTerminalComparison.lean`):
   a single application of `EtaleAwayFromUniformizer.baseChange` along `A_p → R`.

## Terminal transport

`finalRawEtaleAway_of_globalGenericEtale` chains the two applications above and
transports across `K.comparison` with `EtaleAwayFromUniformizer.of_algEquiv`.
The suspicious `letI := K.comparison` (installing an `AlgEquiv` as a typeclass
instance) was removed.

## Predicate unification

`EtaleAwayForMap` was deleted; the raw-local statement now uses the single
predicate `EtaleAwayFromUniformizer`.

## Source scan and axioms

```
rg -n '^\s*(sorry|admit)\b|\bunsafe\b|implemented_by' RequestProject   # no matches
rg -n '^axiom ' RequestProject                                          # no matches
```

`#print axioms` (via the verifier) for
`EtaleAwayFromUniformizer.baseChange`,
`rawLocalCover_etaleAway_of_globalGenericEtale`, and
`finalRawEtaleAway_of_globalGenericEtale`
each report exactly `propext, Classical.choice, Quot.sound`.

## Build

`lake build` succeeds (8111 jobs).
