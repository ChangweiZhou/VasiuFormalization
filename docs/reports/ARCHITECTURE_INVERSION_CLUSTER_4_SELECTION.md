# Cluster-4 selection — audit of the remaining *type-level* source defects

Date: 2026-08-08.  **Audit only.**  Nothing in this document was implemented in
the run that produced it, and nothing here is a claim about mathematics that has
been formalized.

> **Superseded in part (2026-08-09).**  This document's recommendation of an
> *opaque* `QAlgebraicGroup` / `QGroupHom` / `RationalPoints` interface has been
> re-examined against the pinned Mathlib in
> `Q_ALGEBRAIC_GROUP_CARRIER_FEASIBILITY.md`, which found that commutative Hopf
> algebras (`HopfAlgebra`, `BialgHom`, `BialgEquiv`, the tensor-product and
> base-change instances, `Algebra.FiniteType`) are all present.  A **concrete**
> Hopf-algebra carrier is therefore selected instead, with the opaque interface
> retained only for the individual predicates it cannot reach (reductivity,
> adjointness, derivedness).  The analysis of *why* points-level proxies are
> wrong — including the `SL₂ → PGL₂` counterexample — is unaffected and still
> stands.

## 0. Why this audit exists, and the two questions

Clusters 1–3 showed that "can Mathlib formalize this?" is the *wrong* first
question.  Cluster 2 (good lattices) was not blocked on missing theory: the
blueprint field

```lean
IsGoodLatticeAt : {M : Type u} → [AddCommGroup M] → Submodule ℤ M → ℕ → Prop
```

could not even *state* Vasiu's definition, because its argument list mentioned
neither `f`, nor `G`, nor `ψ`.  That is a defect of the type, repairable
immediately, and independent of whether the predicate can ever be discharged.

Every notion below is therefore audited against **two separate questions**:

```text
A. Can its intended mathematics be implemented now (in the pinned Mathlib)?
B. Is its current blueprint TYPE already faithful enough?
```

A notion can be **blocked on A** and still **require immediate repair on B**.
Those are exactly the cluster-4 candidates.

## 1. The algebraic-group identity of `G`

### 1.1 What the repository has

The source-facing good-lattice context (`VasiuICM.GoodLatticeSourceContext`,
`RequestProject/Concrete/GoodLattice.lean`) is indexed by

```lean
(p : ℕ) (hp : p.Prime) (G : Type u) [Group G]
```

and carries `f : G →* similitudeGroup ψ` with `f_injective`.  So `G` is an
abstract group and `f` an abstract group homomorphism.

### 1.2 What the source has

Vasiu `math/0307098` §5.8.3 has an injective map of Shimura pairs
`f : (G,X) ↪ (GSp(W,ψ),S)` in which `G` is a **reductive group over `ℚ`** and
`f` is a **homomorphism of `ℚ`-groups**.  Explicitly recorded: an abstract group
homomorphism between the groups of rational points does **not** by itself
determine

* the algebraic group `G` (many non-isomorphic `ℚ`-groups can have isomorphic
  abstract rational-point groups, and the functor of points on all `ℚ`-algebras
  is simply absent);
* the morphism of `ℚ`-groups (a map on `ℚ`-points need not be algebraic);
* the **Zariski closure of `G` in `GSp(L,ψ)` over `ℤ_(p)`** — a closure operation
  on rational points has no access to the scheme-theoretic closure, which is
  what §5.8.3(2) is about;
* the derived group `G^der` and the adjoint group `G^ad` **as group schemes**
  (the abstract commutator subgroup and the quotient by the abstract centre are
  not the rational points of `G^der`, `G^ad` in general).

### 1.3 The question this poses

Should the blueprint introduce an *opaque but correctly indexed* pair

```text
QAlgebraicGroup            -- an opaque type of ℚ-group objects
RationalPoints : QAlgebraicGroup → Type, with a Group instance
```

so that the abstract `Group` appears only as `RationalPoints 𝒢`, and every
predicate that the source states about the algebraic group is indexed by `𝒢`
rather than by its points?

Assessment: **yes, this is the shape a faithful blueprint needs.**  It costs
nothing mathematically (the type stays opaque), it makes the source indexing
honest, and it means an eventual group-scheme instantiation — replacing the
opaque type by an actual category of affine `ℚ`-group schemes — is a
*substitution*, not another complete type redesign of every downstream
structure.  The present typing would require exactly such a redesign.

Not implemented here, by instruction.  Cost estimate: it touches
`GoodLatticeSourceContext`, `SymplecticEmbeddingContext`, `HodgeCoverTheory`,
`AdjointAbelianShimuraDatumAtPrime`, `GoodHodgeCoverData` and both models — the
largest inversion attempted so far, and the reason it needs its own cluster.

### 1.4 Answers

```text
A (implement the real object now?)  NO — the pinned Mathlib has no affine
   group schemes over a base, no reductive group schemes and no relative root
   data (see MATHLIB_GAPS.md, "Reductive group schemes over a base").
B (is the current TYPE faithful?)   NO — `G : Type u` with `[Group G]` is an
   abstract points group, and every algebraic-group notion indexed by it is
   under-indexed.
```

**Verdict: blocked on A, requires repair on B. Primary cluster-4 candidate.**

## 2. `AdjointGroup` and `DerivedGroup`

Current signature (`VasiuICM.HodgeCoverTheory`):

```lean
AdjointGroup : (G : Type u) → [Group G] → Type u
adjointGroup : {G : Type u} → [Group G] → Group (AdjointGroup G)
DerivedGroup : (G : Type u) → [Group G] → Type u
derivedGroup : {G : Type u} → [Group G] → Group (DerivedGroup G)
```

They return abstract groups, built from an abstract group.  In the source,
`G^ad` and `G^der` are algebraic-group constructions: `G^der` is the derived
group scheme, `G^ad = G/Z(G)` as a quotient of `ℚ`-groups; `G^ad` is
semisimple of adjoint type, `G^der` is semisimple simply connected in the
relevant cases, and Vasiu uses properties (root data, isogeny type, simple
factors) that live on the algebraic group, not on its points.

Classification requested by the prompt:

| aspect | classification |
| --- | --- |
| argument | **typed too weakly** — takes an abstract group, not a `ℚ`-group |
| codomain | **typed too weakly** — returns an abstract group, not a `ℚ`-group |
| implementability | **blocked on absent algebraic-group infrastructure** |

Note that the *current* typing is not vacuous — it is an operation on groups,
and the toy model instantiates it by `G ⧸ Subgroup.center G` and `commutator G`
— but those toy values are precisely the ones the source does **not** mean.

```text
A: NO.   B: NO.  ⇒ cluster-4 candidate, together with §1 (they must move together:
their argument and codomain are the object of §1).
```

## 3. `IsReductiveZariskiClosureWithRespectTo`

Current signature:

```lean
IsReductiveZariskiClosureWithRespectTo :
  {G : Type u} → [Group G] → {p : ℕ} → {hp : p.Prime} →
  GoodLatticeSourceContext p hp G → Prop
```

Cluster 2 correctly moved this from a caller-chosen proposition to a predicate
indexed by the *whole* source context `(G, f, W, ψ, L, p)`.  That was a real
repair and it is not withdrawn.

But the honest classification of the **present** state is:

```text
SOURCE_INDEXED_BUT_ALGEBRAIC_STRUCTURE_MISSING
```

Reason: the context it is indexed by contains only abstract group points.  The
proposition "the Zariski closure of `G` in `GSp(L,ψ)` is a reductive group
scheme over `ℤ_(p)`" is a statement about

* the `ℚ`-group `G` and the algebraic morphism `f` (to have a scheme-theoretic
  image at all),
* the `ℤ_(p)`-group scheme `GSp(L,ψ)` (present here only as a similitude group
  of module automorphisms),
* flat/schematic closure inside it,
* reductivity of that closure as a group scheme over `ℤ_(p)`.

None of these is determined by the current context, so even an *intended*
instantiation cannot be written down: there is nothing in the context to
instantiate it from.  It must therefore not be described as fully source-typed.
It is source-*indexed*: it mentions every letter of the source definition, and
that is a strictly weaker property.

```text
A: NO (no group schemes over ℤ_(p) in the pinned Mathlib).
B: NO — repairing §1 is a precondition for B here; this predicate inherits
   its faithfulness from the object it is indexed by.
```

## 4. `IsIsogeny` and `IsCentralExtension`

Current signatures:

```lean
IsIsogeny         : {G H : Type u} → [Group G] → [Group H] → (G →* H) → Prop
IsCentralExtension: {G H : Type u} → [Group G] → [Group H] → (G →* H) → Prop
```

### 4.1 The previous conclusion is preserved

`ARCHITECTURE_INVERSION_CLUSTER_3_SELECTION.md` rejected replacing these by
abstract-group proxies ("surjective with finite kernel", "surjective with
central kernel").  That conclusion stands and is repeated here: the proxy is
**wrong in both directions** for `ℚ`-groups.

* An isogeny of `ℚ`-groups need not be surjective on `ℚ`-points: `SL₂ → PGL₂`
  is a central isogeny, but `PGL₂(ℚ)/image` is `ℚ*/(ℚ*)²`, which is infinite.
  So "surjective on points" **fails** for genuine isogenies.
* Conversely, an abstract surjection with finite central kernel between
  rational-point groups carries no information that the map is algebraic, so
  the proxy is also satisfiable by maps that are not isogenies of `ℚ`-groups.

Therefore: **do not replace by abstract-group surjectivity + finite/central
kernel.**

### 4.2 Minimal correctly typed opaque interface

What would suffice to *state* them faithfully, without implementing group
schemes, is the §1.3 interface plus two opaque notions on it:

```text
QAlgebraicGroup                                   -- opaque
QGroupHom      : QAlgebraicGroup → QAlgebraicGroup → Type   -- opaque morphisms
RationalPoints : QAlgebraicGroup → Type + Group instance
pointsMap      : QGroupHom 𝒢 ℋ → (RationalPoints 𝒢 →* RationalPoints ℋ)
Kernel         : QGroupHom 𝒢 ℋ → QAlgebraicGroup            -- opaque
IsFiniteQGroup : QAlgebraicGroup → Prop
IsCentralIn    : QAlgebraicGroup → QAlgebraicGroup → Prop
IsFaithfullyFlatSurjection : QGroupHom 𝒢 ℋ → Prop           -- fppf surjectivity
```

Then

```text
IsIsogeny φ           := IsFaithfullyFlatSurjection φ ∧ IsFiniteQGroup (Kernel φ)
IsCentralExtension φ  := IsFaithfullyFlatSurjection φ ∧ IsCentralIn (Kernel φ) (source φ)
```

which is the source statement, with each *unavailable* ingredient named as an
opaque constant rather than silently replaced by a false points-level proxy.
The point of the exercise is that the opaque constants are then indexed by
algebraic groups and morphisms, so the *shape* of the statement is right and
only the interpretations are outstanding.

```text
A: NO.  B: NO — and unlike §3, the defect here is visible in the signature
   itself (`(G →* H)` is a points-level morphism).
```

## 5. Notions with no cluster-4 action

| notion | A: implementable now? | B: type faithful enough? | action |
| --- | --- | --- | --- |
| `IsHodgeDatum` | no (needs `X`, `𝕊`, Hodge structures) | no — indexed by an abstract `Group` and an abstract `ShimuraDatum` | deferred: depends on §1 *and* on a Shimura-datum cluster |
| `ShimuraDatum` / `DatumProduct` | no | no — a bare `Type u` with a caller-chosen binary operation | deferred; it is the second-largest defect after §1, but it cannot be repaired before the group object exists |
| `IntegralModel` / `IsIntegralModel` / `IsUnramified` | no | partially — indexed by `(G, p)`, which is the right *index set*, but `G` is again a points group | follows §1 |
| `HyperspecialLevel` / `IsLevelCompatible` | no | partially — same remark; hyperspecial subgroups are subgroups of `G(ℚ_p)`, which is not present at all | follows §1 |
| `IsGoodEmbeddingWithRespectTo` | no | source-indexed (cluster 2), same caveat as §3 | follows §1 |
| reflex fields | codomain and compositum: **done** (cluster 3); values: no | codomain/compositum exact; values external and honestly typed | none |
| perfect alternating forms, `ℤ_(p)`-lattice condition, rational symplectic space | **yes, done** (clusters 1–2) | yes | none |

## 6. Recommendation

Cluster 4 should be **the algebraic-group identity of `G`** (§1), carrying with
it §2 (`AdjointGroup`, `DerivedGroup`) and re-indexing §3 and §4.  It is the
unique remaining notion for which

* the mathematics is *not* implementable now (A: no), yet
* the blueprint type is wrong in a way that is repairable now (B: no), and
* leaving it wrong forces a second complete type redesign later.

Explicitly out of scope for cluster 4: constructing any group scheme, any
reductive closure, any Shimura datum, or any value of `E(G,X)`.  Cluster 4, if
run, is again an *inversion of the architecture*, not an addition of
mathematics, and it must not change the classification of any Moonen endpoint —
all of which remain blueprint.
