# Away-localization / tensor base-change — pinned Mathlib API audit

Pinned to Mathlib `v4.28.0` (matching `lean-toolchain`).

## Search performed

```
rg -n "Localization.*Tensor|Tensor.*Localization|IsLocalization.*tensor" \
  .lake/packages/mathlib/Mathlib/RingTheory/Localization/BaseChange.lean
```

## Decisive declarations (exact signatures verified with `#check`)

* `IsLocalization.Away.tensor` (instance)
  ```
  (r : R) (A : Type*) [Algebra R A] [IsLocalization.Away r A] :
    IsLocalization.Away (algebraMap R S r) (S ⊗[R] A)
  ```
* `IsLocalization.Away.tensorEquiv`
  ```
  (S) (r : R) (A) [IsLocalization.Away r A] :
    S ⊗[R] A ≃ₐ[S] Localization.Away (algebraMap R S r)
  ```
* `IsLocalization.Away.tensorRight` (instance, needs
  `attribute [local instance] Algebra.TensorProduct.rightAlgebra`)
  ```
  (r : R) (A) [IsLocalization.Away r A] :
    IsLocalization.Away (algebraMap R S r) (A ⊗[R] S)
  ```
* `IsLocalization.Away.tensorRightEquiv`
  ```
  (S) (r : R) (A) [IsLocalization.Away r A] :
    A ⊗[R] S ≃ₐ[S] Localization.Away (algebraMap R S r)
  ```
* `Algebra.TensorProduct.cancelBaseChange`
  ```
  (R S T A B) [...] [Algebra T A] [IsScalarTower R T A] [Algebra S A]
    [IsScalarTower R S A] [Algebra S T] [IsScalarTower S T A] :
    A ⊗[S] (S ⊗[R] B) ≃ₐ[T] A ⊗[R] B
  ```
* `Algebra.Etale.baseChange` (instance) : `[Etale R A] → Etale B (B ⊗[R] A)`.
* `Algebra.Etale.of_equiv` : `[Etale R A] → (A ≃ₐ[R] B) → Etale R B`.
* `Localization.awayMap (f : R →+* P) (r : R) : Localization.Away r →+* Localization.Away (f r)`.

## Diamond note

Building an algebra instance by *ascription*
`(letI : Algebra (Localization.Away x) (Localization.Away (algebraMap A' (A' ⊗[A] B) x)) := (Localization.awayMap ..).toAlgebra)`
fails to elaborate on the concrete term `TensorProduct A A' B` (an
`OreLocalization.instSemiring` vs `CommSemiring.toSemiring` mismatch), while it
succeeds for a generic ring variable `T`.  The predicate
`EtaleAwayFromUniformizer` sidesteps this because it installs the algebra
abstractly (over its type parameter `E`) before `E` is instantiated to the
tensor product; therefore the *statement*
`EtaleAwayFromUniformizer A' (TensorProduct A A' B) (algebraMap A A' s)`
elaborates cleanly.  Consequently the generic base-change theorem is stated
through the predicate rather than via a hand-rolled standalone equivalence with
the concrete tensor product in its signature.
