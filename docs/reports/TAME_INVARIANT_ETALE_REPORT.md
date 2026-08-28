# Tame finite étale invariants: the last invariant-theoretic package becomes a theorem

## What this round did

`VasiuICM.Conditional.TameFiniteEtaleInvariantPackage` was the project's named hypothesis
for the "standard invariant theory" input of §7 of
`Vasiu_integral_models_streamlined.tex` (Lemma `lem:free-quotient`, Proposition
`prop:downward-descent`):

> for a module-finite étale algebra `B` over a commutative ring `A`, acted on by a finite
> group `G` by `A`-algebra automorphisms with `|G|` invertible in `A`, the fixed subalgebra
> `B^G` is étale over `A`.

It is now a theorem, over an **arbitrary** commutative base ring, and the package is
discharged.

```text
VasiuICM.Verified.etale_fixedPoints_of_tame :
  [CommRing A] [CommRing B] [Algebra A B] [Group G] [Fintype G]
  [MulSemiringAction G B] [SMulCommClass G A B]
  [Module.Finite A B] [Algebra.Etale A B] ->
  IsUnit (Fintype.card G : A) -> Algebra.Etale A (FixedPoints.subalgebra A B G)

VasiuICM.Verified.tameFiniteEtaleInvariantPackage :
  VasiuICM.Conditional.TameFiniteEtaleInvariantPackage
```

## The argument

1. **Reynolds retraction** (`RequestProject/Verified/TameInvariantRetract.lean`).  With
   `u * |G| = 1` in `A`, the operator `b ↦ u • ∑_{g} g • b` is an `A`-linear retraction of
   `B` onto `B^G`.  Hence `B^G` is a module direct summand of `B`, giving
   * `flat_fixedPoints_of_isUnit_card` : `Module.Flat A B^G`,
   * `finite_fixedPoints_of_isUnit_card` : `Module.Finite A B^G`, and
   * `finitePresentation_fixedPoints_of_isUnit_card` : `Algebra.FinitePresentation A B^G`
     (the kernel of the retraction is the range of `id − ι ∘ r`, hence finitely generated,
     so `B^G` is a finitely presented module, hence — being module-finite — a finitely
     presented algebra).
2. **Invariants commute with base change**
   (`RequestProject/Verified/TameInvariantBaseChange.lean`).  For any `A`-algebra `A'`, the
   canonical map `A' ⊗[A] B^G → A' ⊗[A] B` is injective (`baseChangeMap_injective`) with
   image exactly the fixed part of the base-changed action
   (`range_baseChangeMap_eq_fixed`); the averaging operator `∑ g` on `A' ⊗ B` is
   `lTensor`-compatible with the one on `B`, which is what makes both statements work over
   an arbitrary base.
3. **Étale over a field passes to subalgebras**
   (`RequestProject/Verified/TameFiniteEtaleInvariantFieldBase.lean`).  If `L` is étale over
   a field `K` and `C ⊆ L` is a `K`-subalgebra, then `C` is étale over `K`
   (`etale_subalgebra_of_etale_over_field`); no tameness or finiteness hypothesis is
   needed.
4. **Every field fibre of `B^G` is étale**
   (`RequestProject/Verified/TameInvariantFieldFibre.lean`).  Steps 2 and 3 combine into
   `etale_baseChange_fixedPoints_over_field`: for every field `K` that is an `A`-algebra,
   `K ⊗[A] B^G` is étale over `K`.
5. **Fibrewise unramifiedness criterion**
   (`RequestProject/Verified/TameInvariantEtale.lean`).
   `formallyUnramified_of_residueField_fibres`: for a module-finite algebra `S` of finite
   type over `R`, `Ω[S⁄R]` is a finite `R`-module, so it vanishes iff its support is empty;
   the support is detected by `κ(p) ⊗[R] Ω[S⁄R]`, which base change of Kähler differentials
   identifies with `Ω[(κ(p) ⊗[R] S)⁄κ(p)]`.
6. **Conclusion.**  `B^G` is flat, finitely presented and (by steps 4 and 5) formally
   unramified over `A`; `Algebra.Etale.of_formallyUnramified_of_flat` finishes.

## Downstream effect

`RequestProject/Verified/SourceDerivedCompletedLocalTameFree.lean` restates the
completed-local `(2)`-group étaleness theorem of §7 without the `Ftame` argument:

```text
VasiuICM.Verified.sectioned_finite_twoGroup_completedCover_isEtale_tameFree
```

Its remaining hypotheses (strict-henselian étale local triviality, the finite-product
localization and étale-factor inputs, and the final raw stage input) are unchanged.

## Machine-checked guards

`RequestProject/Audit/TameInvariantEtaleGuards.lean` fails the build if

* any declaration of the round disappears;
* `etale_fixedPoints_of_tame` regains a `Field` hypothesis or the package;
* its proof stops going through the Reynolds results, the field-fibre theorem, the
  finite-presentation result, the fibrewise criterion, or
  `Algebra.Etale.of_formallyUnramified_of_flat`;
* `tameFiniteEtaleInvariantPackage` acquires any hypothesis;
* the downstream completed-local theorem regains the package;
* any declaration acquires `sorryAx` or a nonstandard axiom.

A **nontrivial** non-vacuity witness is included: the coordinate-permutation action of
`Equiv.Perm (Fin 2)` (order `2`, invertible in `ℚ`) on the étale `ℚ`-algebra `Fin 2 → ℚ`,
whose invariants are therefore étale over `ℚ`.

## Honest scope

This round removes one isolated input.  `CompletedLocalSmoothnessCriterionPackage` and the
crystalline-side gaps (effectivity of fppf descent for affine morphisms; descent of finite
presentation along a faithfully flat tower) remain assumed; see `MATHLIB_GAPS.md`.  Target
M — actual Shimura-theoretic instantiation — remains open, as recorded in
`PROJECT_STATUS.md`.
