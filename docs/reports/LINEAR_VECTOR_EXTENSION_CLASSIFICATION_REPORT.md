# M-CRYS 6D — the classification of vector extensions in the source-correct (linear) category

This report closes round M-CRYS 6D.  Sections §§2–11 of the round were already
in the tree (the module docstrings name the section each file implements); this
report records the whole round and documents the pieces added to finish it
(§§12–14), together with the verdicts.

## What the round is about

Round M-CRYS 6C carried out the Mazur–Messing categorical reduction with the
morphism notion

```text
VectorGroupHom n m S = GroupSchemeHomOver (V(O_S^n)) (V(O_S^m)),
```

i.e. with *all* homomorphisms of the underlying additive group schemes.  That is
strictly larger than the Mazur–Messing category of vector groups and
`O_S`-**linear** maps.  The separation is a theorem of this project, not a
worry: `VasiuICM.VectorGroup.not_isLinear_frob`
(`RequestProject/Crystalline/VectorGroupFrobeniusTest.lean`) exhibits Frobenius
as an additive but non-linear endomorphism of `𝔾ₐ` in characteristic `p`.

Round 6D therefore rebuilds the objects, the morphisms and the whole reduction
in the source-correct category.

## Modules of the round

| module | content |
| --- | --- |
| `RequestProject/Crystalline/VectorGroupModule.lean` (§§2–4) | `VectorGroupSchemeOver` (a group scheme with an actual `O_S`-module structure), `LinearVectorGroupHomOver`, `LinearVectorGroupIsoOver`, with `id`, `comp`, `symm`, and linearity on generalised points |
| `RequestProject/Crystalline/VectorGroupModuleBaseChange.lean` (§4) | base change of vector groups and of linear morphisms |
| `RequestProject/Crystalline/VectorGroupFrobeniusTest.lean` (§6) | the hostile test: Frobenius is additive but not linear; no linearisation exists |
| `RequestProject/Crystalline/LinearVectorGroupPredicate.lean` (§7) | `IsLinearVectorGroup`, `IsLinearVectorGroupLocally`, and the one-way implication to the group-only predicates |
| `RequestProject/Crystalline/LinearMessingVectorExtension.lean` (§§8–10) | `LinearMessingVectorExtension` (module kernel), `LinearMessingExtensionHom`, `IsUniversalLinearMessingVectorExtension`, uniqueness of the universal object, and the existence boundary `LinearMessingUniversalVectorExtensionExistsStatement` |
| `RequestProject/Crystalline/LinearVectorExtensionClassification.lean` (§11) | `LinearVectorExtensionBy`, `IsLinearMorphismOver`, `LinearIsoBy`, `LinearExtVecClass`, `IsLinearExtensionPushout`, `linExtVecMap` with the functor laws, `LinearExtVecRepresentation`, and both implications relating representability to the linear universal property |
| `RequestProject/Crystalline/LinearVectorExtensionRepresentability.lean` (§§12–14, **new**) | the hostile tests of the round, the remaining classical theorem, and the comparison with the group-only boundary |
| `RequestProject/Audit/LinearVectorExtensionGuards.lean` (§12, **new**) | type-level, textual and dependency-closure guards for the round |

## §12 Hostile tests (all proved)

| test | formal statement | status |
| --- | --- | --- |
| the representing kernel is determined | `linear_representing_kernels_iso`: two representing kernels are isomorphic **as `O_S`-modules** (mutually inverse *linear* maps) | proved |
| an arbitrary extension with the right kernel does not represent | `linear_isIso_of_pushout_represents`: if `U` and `ψ_*U` both represent, `ψ` is invertible | proved |
| same rank is insufficient | same statement with `ψ` an endomorphism: the pushout has a kernel of the same rank but represents only if `ψ` is invertible | proved |
| representability is not vacuous | `linearExtVecClass_subsingleton_of_empty_representing_kernel`: a trivial representing kernel collapses every `LinearExtVecClass A m` | proved (via `subsingleton_linearVectorGroupHom_of_isEmpty`) |
| the linear category is really used | guards: kernel identifications are `LinearVectorGroupIsoOver`, the classifying functor quantifies over `LinearVectorGroupHom`, `linExtVecMap` cannot be formed without the pushout hypothesis | guards live, verified to fire (two guard failures were produced and repaired while writing them) |
| the Frobenius separation stays live | guard: `VasiuICM.VectorGroup.not_isLinear_frob` must remain in the environment | guard live |
| no dual-abelian / `Hom`-into-Witt / `ω_{A^∨}` data | dependency-closure guard on the linear layer | guard live |

## §13 The remaining classical theorem, exactly

```text
MazurMessingLinearRepresentabilityTheorem A :
  ∃ (H : LinearVectorExtensionPushoutRepresentability A) (k : Type u) (_ : Finite k)
    (U : LinearVectorExtensionBy A k),
      LinearExtVecRepresentation H U ∧
        VectorExtensionHomRigidity U.toLinearMessingVectorExtension.toMessingVectorExtension
```

i.e. (i) pushouts of vector extensions along **linear** maps of vector groups
exist, (ii) some finite free vector group `V(O_S^k)` carries an extension `U`
with an actual `O_S`-module kernel whose pushouts biject with all classes, and
(iii) `U` admits no non-trivial homomorphism to a vector group.

Proved from it:

```text
linearMessingUniversalVectorExtensionExists_of_representability :
  LocallyFreeLinearVectorGroupsAreFree S → MazurMessingLinearRepresentabilityTheorem A →
    LinearMessingUniversalVectorExtensionExistsStatement A
```

and, in the converse direction,
`linearVectorExtensionFunctorRepresentedBy_of_universal` (a universal linear
extension with a globally free kernel represents the functor, given pushouts and
the linear short five lemma `LinearExtensionShortFiveLemma`).

## §14 Comparison with the group-only boundary of rounds 6A/6B

The source-facing existence statements of rounds M-CRYS 6A/6B are phrased with
the group-only property `IsUniversalMessingVectorExtension`, which quantifies
over *all* Messing extensions and over all homomorphisms of the total spaces,
imposing no linearity on the induced maps of kernels.  Because the group-only
category is strictly larger (Frobenius), linear universality does **not**
formally imply the group-only one.  The exact difference is isolated in two
statements, neither of which is assumed anywhere:

```text
MessingVectorExtensionsAreLinear A :
  ∀ Y : MessingVectorExtension A, ∃ Y' : LinearMessingVectorExtension A,
    Y'.toMessingVectorExtension = Y

KernelMapsOfLinearExtensionsAreLinear A :
  ∀ (X Y : LinearMessingVectorExtension A) (f : X.E.overObj ⟶ Y.E.overObj),
    IsMonHom f → f ≫ Y.proj = X.proj →
      ∃ L : LinearVectorGroupHomOver X.ker Y.ker,
        L.toGroupSchemeHom.overHom ≫ Y.incl = X.incl ≫ f
```

From them, `isUniversalMessingVectorExtension_of_linear` is **proved**, and with
it

```text
messingUniversalVectorExtensionExists_of_linearRepresentability
abelianSchemeUniversalVectorExtensionExists_of_linearRepresentability
```

which reach the round-6B boundary `AbelianSchemeUniversalVectorExtensionExists A`
for an actual abelian scheme over `Spec R` from the linear theorem plus the
three carried statements.  A guard fails the build if any of those hypotheses is
dropped from those two theorems.

## §15 An unconditional case of the pushout boundary (proved)

The pushout boundary is scheme-theoretic because in general `φ_*X` must be built
as a quotient `(X.E ×_A V(O^m))/V(O^n)`.  For an **isomorphism** of vector groups
no quotient is needed, and this case is now proved outright:

* `linTransport X e` — the same extension with its kernel identification
  composed with the linear isomorphism `e`;
* `isLinearExtensionPushout_linTransport` — **proved with no hypothesis**: the
  transport, with the identity of the total space, satisfies the universal
  property of the pushout along `e`.  So
  `LinearVectorExtensionPushoutRepresentability` is known to hold on the whole
  subgroupoid of isomorphisms;
* `linExtClassTransport` — the induced action on isomorphism classes, defined
  without any boundary hypothesis, and
  `linExtClassTransport_bijective` — **proved**: it is a bijection, with
  transport along the inverse isomorphism as two-sided inverse.  Linearly
  isomorphic vector groups therefore classify the same extensions;
* `linExtVecRepresentation_linTransport` — **proved**: representability is
  invariant under a linear isomorphism of the representing vector group, which
  together with `linear_representing_kernels_iso` pins the representing object
  down to exactly a linear-isomorphism class.

## Verdicts

```text
source-correct category built:        YES (module objects, linear morphisms, linear
                                      kernel identifications; the Frobenius test proves
                                      the distinction from the group-only category is real)
classification redone linearly:       YES (groupoid, quotient, pushout, functor laws,
                                      both directions of representability ↔ universality)
hostile tests:                        4 proved, guards live and verified to fire
pushout boundary, isomorphism case:   PROVED unconditionally (§15), together with the
                                      resulting bijection of classification sets
remaining boundaries (none assumed):  LinearVectorExtensionPushoutRepresentability,
                                      LinearExtensionShortFiveLemma,
                                      VectorExtensionHomRigidity,
                                      LocallyFreeLinearVectorGroupsAreFree,
                                      MessingVectorExtensionsAreLinear,
                                      KernelMapsOfLinearExtensionsAreLinear
```

The next mountain is unchanged from round 6C, and is now needed in its linear
form: the quotient of a scheme by a free action of a vector group,
`(X.E ×_A V(O^m))/V(O^n)`, together with the fppf descent showing that the
quotient is again an extension — this discharges
`LinearVectorExtensionPushoutRepresentability`.  Only after that (and the fppf
short five lemma and rigidity) does the genuinely cohomological input, the
construction of the representing vector group `V((R¹f_*O_A)^∨)`, become the
obstruction.

```text
SHOULD NEXT ROUND BUILD PICARD/COHERENT COHOMOLOGY: NO
```

## Verification

`RequestProject/Crystalline/LinearVectorExtensionRepresentability.lean` and
`RequestProject/Audit/LinearVectorExtensionGuards.lean` build; they contain no
`sorry`, `admit`, `axiom`, `@[implemented_by]` or `native_decide`, and
`#print axioms` on every theorem of the new module returns only `propext`,
`Classical.choice`, `Quot.sound`.
