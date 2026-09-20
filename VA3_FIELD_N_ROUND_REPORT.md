# Round report: Va3 6.2.3's field `N` — the normal-flat generic-clopen extension

Date: 2026-09-13 (following the `K`/`Q` round recorded in
`VA3_FIELD_K_Q_ROUND_REPORT.md`).

## What the frontier asked for

`CURRENT_FRONTIER.md` (revision 5.23) listed, as the available route after `H`
was set aside:

> `N` (normal-flat generic-clopen extension for the smooth test class, which
> needs the "normal locally noetherian scheme = disjoint union of integral
> schemes" infrastructure that pinned Mathlib lacks).

## What this round closed

### 1. The missing scheme-theoretic infrastructure

New module `RequestProject/Foundations/NormalSchemeComponents.lean`.  Starting
from the repository's own
`AlgebraicGeometry.isOpen_irreducibleComponent_of_isDomain_stalk`
(`RequestProject/External/FLT/OpenImmersion/`), it proves, for a locally
noetherian scheme `X` **all of whose stalks are domains** — the form in which
normality (in particular regularity) is consumed:

* `isClopen_irreducibleComponent` — the irreducible components are clopen;
* `irreducibleComponents_pairwiseDisjoint` — distinct components are disjoint,
  so the components partition the space;
* `irreducibleComponent_eq_connectedComponent` — components are exactly the
  connected components;
* `irreducibleComponentOpen`, `irreducibleComponentOpen_isOpenCover`,
  `irreducibleComponentOpen_disjoint_or_eq`, `irreducibleComponentOpen_isIntegral`
  — the components, as open subschemes, are **integral** and form a pairwise
  disjoint open cover: *a locally noetherian scheme with domain stalks is the
  disjoint union of integral schemes*;
* `isReduced_of_isDomain_stalk`, `irreducibleSpace_of_connectedSpace`,
  `isIntegral_of_connectedSpace` — the connected case: such a scheme is integral.

### 2. Grouping the components along a generic clopen decomposition

New module `RequestProject/Foundations/GenericClopenGrouping.lean`.  For a
coproduct of schemes `∐ X`:

* `exists_mem_summandRange`, `summandRange_disjoint`, `isOpen_summandRange` — the
  summand images are open, pairwise disjoint and cover the coproduct;
* `exists_index_of_isPreconnected` — hence a nonempty preconnected subset of the
  source is carried into exactly one summand;
* `componentPreimage_nonempty`, `componentPreimage_isPreconnected` — along an
  open immersion with dense image, the preimage of an irreducible component is
  nonempty (density) and preconnected (irreducibility of the component);
* `GenericGroupingData` and its API (`groupIndex`, `groupIndex_spec`,
  `groupIndex_unique`, `groupIndex_eq_of_mem_irreducibleComponent`, `groupOpen`,
  `groupOpen_isOpenCover`, `groupOpen_disjoint`, `groupOpen_generic_mem_range`) —
  every irreducible component of the ambient scheme receives a **well-defined
  summand index**, the components of a given index assemble into an open subset,
  those opens are pairwise disjoint and cover, and over the `i`-th one the given
  morphism lands in the `i`-th summand.

### 3. Field `N` itself

New module `RequestProject/Conditional/Va3NormalFlatClopenExtensionFromInputs.lean`.

* `normalFlatGenericClopenExtension_of_inputs` — **Va3 6.2.3's field `N` is now a
  theorem** for any healthy regular test class satisfying four separately stated
  source-level inputs:
  1. the generic point of the arithmetic base is open;
  2. healthy regular test schemes are locally noetherian;
  3. their stalks are domains (regularity ⇒ normality);
  4. their generic fibres are dense (flatness);
  plus stability of the test class under passing to open subschemes.
  The geometric content — the clopen integral decomposition and the grouping —
  is proved, not assumed.
* `genericInclusion_isOpenImmersion` — input 1 is **discharged** for the
  arithmetic bases of Va3 3.2.3: over a discrete valuation ring the fraction
  field is the localization away from a uniformizer, so `Spec K ⟶ Spec O` is an
  open immersion.
* `normalFlatGenericClopenExtension_smoothTestClass` — for the smooth test class
  over such a base, inputs 1, 2 and the open-subscheme stability are all
  discharged (smooth morphisms are locally of finite type, and the base is
  noetherian; open immersions are smooth and smooth morphisms compose).  Only
  two geometric inputs remain: domain stalks and density of the generic fibre.

### 4. The affine core of the remaining flatness input

New module `RequestProject/Foundations/FlatGenericDensity.lean` proves the affine
form of "flatness rules out vertical components":

* `isSMulRegular_pow_of_flat` — powers of a nonzerodivisor of the base act
  injectively on a flat algebra;
* `not_isNilpotent_mul_algebraMap_of_flat`;
* `dense_basicOpen_algebraMap_of_flat` — for a flat `O`-algebra `A` and a
  nonzerodivisor `ϖ` of `O`, the locus `D(ϖ) ⊆ Spec A` is **dense**.

For a discrete valuation ring with uniformizer `ϖ` this is exactly the density of
the generic fibre on affines; globalising it to the `DenseRange` hypothesis of
`normalFlatGenericClopenExtension_smoothTestClass` (affine-local transfer of the
`Flat` morphism property and of `Scheme.basicOpen`) is left to a later round.

**Why the last two inputs are not discharged.**  Both require theory that pinned
Mathlib does not have: regular local rings (hence "regular ⇒ normal ⇒ domain
stalks"; `rg "RegularLocalRing"` finds nothing in the pinned Mathlib, as recorded
in `MATHLIB_GAPS.md`) and the globalisation of the affine density statement proved
in item 4 above to arbitrary (non-affine) test schemes.  They are now
isolated as two named hypotheses about smooth morphisms, rather than being hidden
inside an opaque field.

## Soundness

All new endpoints depend only on `propext`, `Classical.choice` and `Quot.sound`
(checked with `#print axioms` in the new `Conditional` module).  The new modules
contain no `sorry`, no `admit`, no custom axiom and no unsafe declaration, and
the whole library still builds.
