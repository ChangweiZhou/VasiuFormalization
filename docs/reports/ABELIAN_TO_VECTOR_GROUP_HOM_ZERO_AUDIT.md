# `Hom(A, V) = 0` — audit and exact residual boundary (M-CRYS 6F, §7)

**Question.** Can the statement

> every homomorphism of group schemes from an abelian scheme `A` over `S` into a finite
> locally free vector group `V` over `S` is zero

be proved inside the pinned library (Lean 4.28.0, Mathlib `v4.28.0`), or must it remain
an explicit input?

**Verdict: Case B.**  It remains an input, but a *tiny and precisely typed* one, and its
group-theoretic content has been removed: what is left is a purely geometric constancy
statement.  No coherent cohomology, no `R¹f_*O_A`, and no `H¹` machinery was started, as
instructed.

## 1. The two statements in the repository

| Lean name | File | Content |
|---|---|---|
| `Va3.Dieudonne.Messing.AbelianToLocallyFreeVectorGroupHomZero A` | `RequestProject/Crystalline/VectorExtensionDifferenceDescent.lean` | `∀ V (h : A.overObj ⟶ V.toGroup.overObj), IsMonHom h → h = 1` |
| `Va3.Dieudonne.Messing.ProperConstancyIntoVectorGroups A` | `RequestProject/Crystalline/AbelianHomVectorGroupZero.lean` | `∀ V (h : A.overObj ⟶ V.toGroup.overObj), ∃ σ : 𝟙_ (Over S) ⟶ V.toGroup.overObj, h = toUnit _ ≫ σ` |

and the **proved** implication

```text
abelianToLocallyFreeVectorGroupHomZero_of_constancy :
  ProperConstancyIntoVectorGroups A → AbelianToLocallyFreeVectorGroupHomZero A
```

(compose with the identity section: a homomorphism sends it to the zero section, which
pins the constant `σ` to `0`; that is the "Route A" endgame below, and it is formalized).

So the residual input is the *group-free* statement: **every `S`-morphism from `A` to a
finite locally free vector group factors through the base.**

Both statements are indexed by the actual `A` and by the actual locally free vector
groups.  Neither mentions an extension, a total space `E`, a pushout or a universal
property — mechanically checked in
`RequestProject/Audit/VectorExtensionDifferenceDescentGuards.lean`.  In particular this
is **strictly weaker** than the round-6D blanket rigidity
`VectorExtensionHomRigidityLocallyFree U`, which asserts `Hom(E, V) = 0` for the total
space of the extension: by §8 of this round the latter is equivalent to the former
*plus* the uniqueness conclusion it was invoked to prove.

## 2. Audit of the pinned library

Searched: `Mathlib/AlgebraicGeometry/**`, `Mathlib/CategoryTheory/**`, and the whole
repository.

### Present

* `AlgebraicGeometry.IsProper`, `UniversallyClosed`, `Separated`, `IsProper.of_comp`
  (`Mathlib/AlgebraicGeometry/Morphisms/Proper.lean`).
* `AlgebraicGeometry.isIntegral_appTop_of_universallyClosed`: for `f : X ⟶ Y`
  universally closed with `Y` affine, `Γ(X, O_X)` is integral over `Γ(Y, O_Y)`.
* `AlgebraicGeometry.isField_of_universallyClosed`,
  `AlgebraicGeometry.finite_appTop_of_universallyClosed`: over a field `K`, for
  `X ⟶ Spec K` universally closed (with the appropriate integrality/nonemptiness
  hypotheses), `Γ(X, O_X)` is a field, resp. finite over `K`.
* `AlgebraicGeometry.GeometricallyIntegral`, `GeometricallyReduced`,
  `GeometricallyIrreducible` and their fibrewise characterisations
  (`Mathlib/AlgebraicGeometry/Geometrically/*.lean`).
* Flat descent of morphisms and of the property `isomorphisms`, used elsewhere in this
  round.

### Absent

* No `f_*O_X = O_S` for a proper flat morphism with geometrically integral fibres and a
  section (no Stein factorisation, no "cohomology and base change", no semicontinuity).
* No higher direct images `Rⁱf_*` of quasi-coherent sheaves at all; no `H¹`.
* No abelian scheme / abelian variety theory: searching for `AbelianVariety`,
  `AbelianScheme` or "abelian scheme" in Mathlib returns nothing.
* No rigidity lemma for morphisms out of proper schemes (no "a morphism from a proper
  connected scheme to an affine scheme is constant").

## 3. The three routes, as instructed

### Route A — existing proper-to-affine rigidity  ❌ (unavailable), endgame ✅ (formalized)

The intended argument is: `A → S` is proper, flat, of finite presentation with
geometrically connected and reduced fibres, and `V → S` is affine; hence every
`S`-morphism `A → V` is constant, and evaluating on the identity section shows the
constant is `0`.

The *endgame* — constancy plus the identity section gives zero — is fully formalized
here as `abelianToLocallyFreeVectorGroupHomZero_of_constancy`.  The constancy input
itself is not available: it needs `f_*O_A = O_S`, which requires the theorem on
cohomology and base change (or at least `H⁰` base change plus properness), and the
pinned Mathlib has no direct images of quasi-coherent sheaves.

Partial coverage exists only over a *field* base: `isField_of_universallyClosed` and
`finite_appTop_of_universallyClosed` give `Γ(A_s, O) = k(s)` for a proper geometrically
integral fibre with a rational point.  Turning this fibrewise statement into a statement
over the base `S` is exactly the missing base-change theorem, so this does not close the
gap for a relative abelian scheme.

### Route B — global functions  ❌ (unavailable in the pinned library)

A group morphism `A → V` with `V` locally free of rank `n` amounts, Zariski-locally on
`S`, to `n` additive global sections of `O_A`, i.e. to `n` elements of
`Γ(A, O_A) = Γ(S, O_S)` (again `f_*O_A = O_S`) that are additive, hence zero.  This is
the same missing ingredient as Route A, dressed differently; there is no `f_*` of
quasi-coherent sheaves in the pinned Mathlib to state it with.

### Route C — narrowly typed external theorem  ✅ (adopted)

The residual boundary is therefore kept, but in its **weakest** form:

```lean
ProperConstancyIntoVectorGroups A
```

— a statement about morphisms of `S`-schemes only, with no group structure, no
extension, no total space, and indexed by the actual `A` and the actual finite locally
free vector groups.  The derived, group-theoretic form
`AbelianToLocallyFreeVectorGroupHomZero A` is *proved* from it.

**Exact classical source of the input.**  For `f : A → S` proper, flat, of finite
presentation with geometrically integral fibres and admitting a section (an abelian
scheme), one has `f_*O_A = O_S`; consequently, for any scheme `V` affine over `S`, the
natural map `V(S) → Hom_S(A, V)` is bijective, i.e. every `S`-morphism `A → V` is
constant.  This is the standard consequence of the theorem on cohomology and base change
(EGA III 7.8; Mumford, *Abelian Varieties*, §II.4 and the rigidity lemma; Mumford–Fogarty–Kirwan,
*GIT*, Ch. 6, for the relative statement).  It is the only classical geometric statement
about `A` that the forward direction of the round-6F classification still consumes.

## 4. What this buys the round

With this input the forward direction is complete and rigidity-free:

```text
pushout existence (proved, 6E)
+ ExtVecRepresentationLocallyFree
+ ProperConstancyIntoVectorGroups A
⟹ IsUniversalMessingVectorExtension
```

formalized as
`Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree_of_constancy`
(and, in the equivalent group-theoretic packaging,
`isUniversal_of_extVecRepresentationLocallyFree'`).

## 5. Why Case C is *not* the situation

Case C would mean that a residual rigidity statement about the total space `E` is
genuinely needed.  It is not: §§3–6 of this round replace it by

* equality of the induced kernel maps (from the *injectivity* of the representation),
* the actual difference morphism `d : E → V`,
* the descent of `d` through the actual fppf quotient `E → A`,

so that only `Hom(A, V) = 0` remains — a statement in which `E` does not occur.  The
guards in `RequestProject/Audit/VectorExtensionDifferenceDescentGuards.lean` fail the
build if `VectorExtensionHomRigidityLocallyFree` ever re-enters the dependency closure
of the corrected forward theorem.
