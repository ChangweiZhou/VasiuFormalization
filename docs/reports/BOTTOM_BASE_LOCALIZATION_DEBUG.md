# Bottom-base localization API debug record

Pinned Mathlib signatures checked in `RequestProject/Scratch/LocalizationBaseRestriction.lean`:

```lean
IsLocalization.ringHom_ext
  (M : Submonoid R)
  (h : j.comp (algebraMap R S) = k.comp (algebraMap R S)) : j = k

Localization.induction_on
  (x : Localization S)
  (H : ∀ y : M × S, p (Localization.mk y.1 y.2)) : p x

AlgEquiv.ofRingEquiv
  {f : A₁ ≃+* A₂}
  (hf : ∀ x : R, f (algebraMap R A₁ x) = algebraMap R A₂ x) : A₁ ≃ₐ[R] A₂

AlgEquiv.restrictScalars (R) (f : A ≃ₐ[S] B) : A ≃ₐ[R] B

IsScalarTower.algebraMap_apply (R) (S) (A) (x : R) :
  algebraMap R A x = algebraMap S A (algebraMap R S x)

IsScalarTower.of_algebraMap_eq'
  (h : algebraMap R A = (algebraMap S A).comp (algebraMap R S)) :
  IsScalarTower R S A

Localization.awayMap (f : R →+* P) (r : R) :
  Localization.Away r →+* Localization.Away (f r)
```

`IsLocalization.ringHom_ext_iff` and `Localization.ringHom_ext` are not present in this pinned version.

The generic proof uses `IsLocalization.ringHom_ext (Submonoid.powers π)`, reducing equality of maps from `Localization.Away π` to equality after the base map from `R`. The scalar-tower identities and `e.commutes` then prove that equality. No induction on either upper localization is used.
