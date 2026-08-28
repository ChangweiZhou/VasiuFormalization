# Audit: Stacks 02VM (local finite presentation is fppf local on the source)

Round **M-CRYS 6N**.  Pinned toolchain: Lean 4.28.0, Mathlib as pinned by
`lake-manifest.json`.

The target is the statement frozen in
`RequestProject/Crystalline/VectorExtensionContractedProductDescent.lean`:

```lean
def LocallyOfFinitePresentationIsFppfLocalOnSource : Prop :=
  ∀ {P Q T : Scheme.{u}} (c : P ⟶ Q) (g : Q ⟶ T), Flat c → Surjective c →
    LocallyOfFinitePresentation c → LocallyOfFinitePresentation (c ≫ g) →
    LocallyOfFinitePresentation g
```

## 1. What the pinned Mathlib actually contains

### 1.1 Descent of finite presentation along a faithfully flat **base change**

`Mathlib/RingTheory/Finiteness/Descent.lean`:

```text
Module.Finite.of_finite_tensorProduct_of_faithfullyFlat
Ideal.FG.of_FG_map_of_faithfullyFlat
Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat
Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat
RingHom.FiniteType.codescendsAlong_faithfullyFlat
RingHom.FinitePresentation.codescendsAlong_faithfullyFlat
RingHom.Finite.codescendsAlong_faithfullyFlat
```

All of these are of the shape

```text
T faithfully flat over R,  T ⊗_R S of finite presentation over T
  ⟹  S of finite presentation over R,
```

i.e. the faithfully flat ring is an algebra over the **bottom** ring `R` and the
descent is along a **base change**.

### 1.2 Scheme-level consequences: descent along base change (local on the *target*)

`Mathlib/AlgebraicGeometry/Morphisms/Descent.lean` and
`Mathlib/AlgebraicGeometry/Morphisms/FlatDescent.lean` turn ring-level
`RingHom.CodescendsAlong` statements into
`MorphismProperty.DescendsAlong` statements:

```text
AlgebraicGeometry.HasRingHomProperty.descendsAlong
AlgebraicGeometry.descendsAlong_universallyClosed_surjective_inf_flat_inf_quasicompact
AlgebraicGeometry.descendsAlong_isomorphisms_surjective_inf_flat_inf_quasicompact
…
```

`DescendsAlong P P'` says: if the *pullback* of `g` along a morphism satisfying `P'`
satisfies `P`, then `g` satisfies `P`.  This is descent along a cover of the
**target**, i.e. the fpqc-local-on-the-base statement.  Stacks 02VM is the
fppf-local-on-the-**source** statement: the cover `c : P ⟶ Q` sits over the source
`Q` of `g` and there is no cartesian square in sight.  The two statements are
genuinely different and Mathlib's `DescendsAlong` API does not apply.

### 1.3 What is *not* in the pinned Mathlib

* No `RingHom.FinitePresentation` descent in the **tower** configuration
  `A → B → C` with `B → C` faithfully flat (grep: no occurrence).
* No approximation theory for algebras (`EGA IV 8`): the file
  `Mathlib/AlgebraicGeometry/AffineTransitionLimit.lean` develops inverse limits of
  schemes with affine transition maps and morphism-level spreading out
  (`Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType`,
  `Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation`, Stacks 01ZC), but
  there is **no** object-level statement "a finitely presented algebra over a
  filtered colimit descends to a finite stage", and no spreading out of flatness
  (Stacks 05LZ).
* Consequently there is no route in the pinned library to the classical algebra
  lemma below.

## 2. The shortest available route to Stacks 02VM

The classical proof of 02VM (Stacks, *Descent*) has exactly two layers.

**Layer G (geometry).** Reduce the scheme statement to affine charts:

```text
A = Γ(T, W) → B = Γ(Q, V) → C = Γ(P, U')
```

with `Γ(Q, V) → Γ(P, U')` faithfully flat and of finite presentation, and
`Γ(T, W) → Γ(P, U')` of finite presentation.

**Layer A (algebra).** The tower descent statement

```text
A → B → C,  B → C faithfully flat and of finite presentation,
A → C of finite presentation  ⟹  A → B of finite presentation.
```

Layer G is **proved in this round**, unconditionally, in
`RequestProject/Crystalline/FinitePresentationFppfLocalOnSource.lean`:

```lean
AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_of_surjective_of_towerDescent
Va3.Dieudonne.Messing.locallyOfFinitePresentationIsFppfLocalOnSource_of_towerDescent
```

Layer A is isolated as the pure-algebra proposition

```lean
Va3.Dieudonne.Messing.FinitePresentationFaithfullyFlatTowerDescent
```

which mentions no schemes, no vector groups, no extensions and no pushouts, and
cannot be specialised to any statement of this project.  It is carried as an
explicit named hypothesis — never as an `axiom`.

## 3. Why the round's suggested stalkwise route cannot work

Round 6K proved Stacks 02VL (flatness) *stalkwise*: flatness is a stalk-local
property of a morphism (`AlgebraicGeometry.Flat.iff_flat_stalkMap`), and a flat local
homomorphism of local rings is automatically faithfully flat.

Local finite presentation is **not** stalk-local.  There is no analogue of
`Flat.iff_flat_stalkMap` for `LocallyOfFinitePresentation`, and none can exist:
finite presentation of every stalk map `O_{T,g(q)} → O_{Q,q}` does not imply that `g`
is locally of finite presentation (the stalks are local rings obtained as filtered
colimits of localisations, and finiteness conditions on them do not spread out to a
neighbourhood without further hypotheses).  Accordingly, the pinned Mathlib provides

```text
HasRingHomProperty.of_stalkMap  (hQ : OfLocalizationPrime Q) …
```

only for ring-hom properties that are `OfLocalizationPrime`, and
`RingHom.FinitePresentation` is not among them.

The correct route — and the one implemented — is by **affine charts**, with the
essential geometric input being that a flat, locally finitely presented morphism is
open (`AlgebraicGeometry.UniversallyOpen.of_flat`).  The step that the round's
sketch attributes to stalks is realised instead as:

* the image `c '' U` of an affine chart `U ∋ p` is open and contains `x = c p`;
* a basic open `V = Q.basicOpen r ⊆ c '' U` containing `x` is chosen inside the
  affine chart `V₀ ∋ x`;
* `U' = P.basicOpen (c.appLE V₀ U _ r) = U ⊓ c ⁻¹ᵁ V` is again affine and maps
  **onto** `V`;
* hence `Γ(Q, V) → Γ(P, U')` is flat with surjective spectrum map, i.e. faithfully
  flat, by
  `AlgebraicGeometry.Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine`
  transported along `AlgebraicGeometry.arrowResLEAppIso`.

This is the honest form of step 2 of the round brief ("`O_{Q,q} → O_{P,p}` is
faithfully flat"): the faithful flatness that the proof needs is that of an actual
chart-level ring map, not of a stalk map.

## 4. Effect on the contracted-product packaging

`RequestProject/Crystalline/FinitePresentationFppfLocalOnSource.lean` provides

```lean
Va3.Dieudonne.Messing.ContractedProductQuotient.Inputs.of_towerDescent
    (D : ContractedProductQuotient X φ) (hq : LocallyOfFinitePresentation D.q.left)
    (hVflat : Flat V.toGroup.hom) (hVlfp : LocallyOfFinitePresentation V.toGroup.hom)
    (h : FinitePresentationFaithfullyFlatTowerDescent.{u}) : D.Inputs
```

so that the caller of the general (non-split) contracted-product packaging supplies

* no scheme-theoretic descent statement at all for flatness (Stacks 02VL is the
  round-6K theorem `flatIsFppfLocalOnSource`), and
* for local finite presentation only the statement of commutative algebra above,
  in place of the former scheme-level hypothesis
  `LocallyOfFinitePresentationIsFppfLocalOnSource`.

The minimal structure `ContractedProductQuotient.Inputs` is unchanged: it still
contains exactly `proj_flat` and `proj_lfp`.  The older constructors
(`Inputs.of_fppfLocalOnSource`, `Inputs.of_lfpLocalOnSource`) are retained as
superseded adapters; on the split locus neither descent fact is needed at all
(round 6L).

## 5. Honest status

| Item | Status |
| --- | --- |
| Stacks 02VL (flatness, fppf local on the source) | **theorem** (round 6K) |
| Stacks 02VM, geometric content | **theorem** (this round) |
| Stacks 02VM, algebraic content (faithfully flat tower descent) | named hypothesis of pure commutative algebra |
| Effectivity of the non-split contracted product | still open (round 6O target) |

The acceptance criterion of round 6N asked for 02VM to become a theorem outright.
That has not been achieved and is not claimed: the classical proof of the residual
algebra lemma runs through Noetherian approximation and the spreading out of
flatness, neither of which is available in the pinned Mathlib, and building that
theory was out of reach in this round.  What *is* achieved is that no
scheme-theoretic descent statement is asked of any caller any more: the entire
geometry of 02VM is proved, and the boundary is now a single, sharply stated,
scheme-free proposition of commutative algebra.
