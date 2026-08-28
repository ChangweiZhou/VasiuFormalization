# ABELIAN FIELD INTEGRALITY COMPLETION AUDIT — round M-CRYS 6R

Scope: eliminate the caller-supplied hypothesis `[IsIntegral A.carrier]` from the
field-base results

```
VasiuICM.AbelianSchemeCore.properConstancyIntoVectorGroups_over_field
VasiuICM.AbelianSchemeCore.abelianToLocallyFreeVectorGroupHomZero_over_field
Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule_over_field
```

for `A : VasiuICM.AbelianSchemeCore (Spec (CommRingCat.of K))`, `K` a field.
`StructureSheafConstancy` over a general base is **out of scope** for this round,
and no `H¹` machinery is begun.

---

## 1. The hypotheses actually available

`VasiuICM.AbelianSchemeCore S` (in `RequestProject/Crystalline/AbelianSchemeCore.lean`)
is a `CommGroupSchemeOver S` together with the *actual* fields

| field | content |
| --- | --- |
| `smooth_hom` | `AlgebraicGeometry.Smooth A.hom` |
| `isProper_hom` | `AlgebraicGeometry.IsProper A.hom` |
| `connected_fibres` | `VasiuICM.HasGeometricallyConnectedFibres A.hom` |
| (from `CommGroupSchemeOver`) `one`, `one_hom` | the identity section `Spec K ⟶ A` with `one ≫ hom = 𝟙` |

Consequences over a field base `S = Spec K` that Mathlib supplies directly:

* `IsProper f → UniversallyClosed f` (instance);
* `IsProper f → IsSeparated f`, `→ QuasiCompact f`, `→ LocallyOfFiniteType f`;
* `Smooth f → LocallyOfFinitePresentation f`, `→ Flat f`
  (`AlgebraicGeometry/Morphisms/Smooth.lean:113`, and
  `Mathlib/RingTheory/Smooth/Flat.lean` `Algebra.Smooth.flat`);
* `HasGeometricallyConnectedFibres` is a project-local predicate (Mathlib has no
  geometric-connectedness class for morphisms — see §2).

---

## 2. Mathlib audit

Checked against the pinned Mathlib (`v4.28.0`, commit
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`).

| required step | present in Mathlib? | evidence |
| --- | --- | --- |
| smooth ⇒ flat | **yes** | `Algebra.Smooth.flat` (`Mathlib/RingTheory/Smooth/Flat.lean:58`), `instance (priority := low) [Smooth f] : Flat f` (`Mathlib/AlgebraicGeometry/Morphisms/Smooth.lean:113`) |
| smooth ⇒ (geometrically) reduced | **no** | `rg "Smooth" Mathlib/AlgebraicGeometry/Geometrically/*.lean Mathlib/RingTheory/Nilpotent/GeometricallyReduced.lean` returns nothing; `Mathlib/RingTheory/Smooth/*.lean` never mentions `IsReduced`. The only reduced/smooth interaction is the *converse-flavoured* `Scheme.Hom.dense_smoothLocus_of_perfectField` (`Morphisms/Smooth.lean:360`), which assumes `[IsReduced X]`. |
| smooth ⇒ regular | **no** | there is no `RegularLocalRing` / `IsRegularLocalRing` anywhere in the pinned Mathlib (`rg "RegularLocalRing"` → no files). Regular-local-ring theory, and hence "regular ⇒ normal ⇒ locally irreducible", is entirely absent. |
| regular scheme ⇒ locally irreducible | **no** | consequence of the previous line. |
| connected + locally irreducible ⇒ irreducible | **no** (as such) | Mathlib has `PreirreducibleSpace`, `IrreducibleSpace`, `connectedComponent`, `irreducibleComponents`, but no "locally irreducible" predicate and no such gluing lemma. It would have to be written from scratch. |
| irreducible + reduced ⇒ integral | **yes** | `AlgebraicGeometry.IsIntegral` is by definition `IrreducibleSpace` + `IsReduced` (`AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced`-style constructors exist). |
| base change of smoothness | **yes** | `MorphismProperty.IsStableUnderBaseChange @Smooth` |
| geometric connectedness of morphisms | **no** | `Mathlib/AlgebraicGeometry/Geometrically/` contains `Reduced.lean`, `Irreducible.lean`, `Integral.lean` — but **no** `Connected.lean`. This is why the project keeps `VasiuICM.HasGeometricallyConnectedFibres`. |
| geometric reducedness / irreducibility / integrality of morphisms | **yes, as classes** | `AlgebraicGeometry.GeometricallyReduced`, `GeometricallyIrreducible`, `GeometricallyIntegral`, all stable under base change |
| descent of reducedness / irreducibility / integrality to the total space | **partially** | `GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian`, `instance [GeometricallyReduced f] [Flat f] [IsReduced Y] [IsLocallyNoetherian Y] : IsReduced X`, `GeometricallyIntegral.isIntegral_of_isLocallyNoetherian`, `instance [GeometricallyIntegral f] [Flat f] [UniversallyOpen f] [IsIntegral Y] : IsIntegral X`. **But** these take *geometric reducedness / integrality of the morphism* as input, and nothing in Mathlib produces `GeometricallyReduced f` or `GeometricallyIntegral f` from `Smooth f` + connected fibres. |
| `Γ(X, O_X)` integral over the base ring for a universally closed morphism | **yes, and with no hypothesis on `X`** | `AlgebraicGeometry.isIntegral_appTop_of_universallyClosed : (f : X ⟶ Y) [UniversallyClosed f] [IsAffine Y] → (f.appTop).hom.IsIntegral` |
| `Γ(X, O_X)` a field for `X` **integral** and universally closed over a field | yes | `AlgebraicGeometry.isField_of_universallyClosed` — this is the lemma round 6M used, and the *only* reason `[IsIntegral A.carrier]` was there |
| étale algebra over a field = finite product of separable field extensions | **yes** | `Algebra.Etale.iff_exists_algEquiv_prod` |
| Artinian + reduced + local ⇒ field | yes | `IsArtinianRing.isField_of_isReduced_of_isLocalRing` (not needed in the end) |

### Verdict on the two routes

* **Route A (geometric integrality).**  Requires "smooth ⇒ regular / locally
  irreducible" and "connected + locally irreducible ⇒ irreducible".  Both the
  regular-local-ring theory and the local-irreducibility API are *completely
  absent* from the pinned Mathlib, and the first is a large development
  (Auslander–Buchsbaum-free but still: regular sequences, dimension theory,
  `Ω¹` and the Jacobian criterion).  Rejected as disproportionate.

* **Route B (direct `H⁰`).**  Requires only:
  1. `isIntegral_appTop_of_universallyClosed` — **already in Mathlib**, and
     crucially it needs **no** hypothesis on `X`;
  2. `Smooth f → IsReduced X` — *missing*, but provable by an elementary
     argument with no dimension theory (see §3);
  3. connectedness of `X` from `HasGeometricallyConnectedFibres` — small;
  4. connected + reduced ⇒ no nontrivial idempotents in `Γ(X, O_X)` — small;
  5. integral + reduced + trivial idempotents ⇒ field — small, elementary.

  **Route B was chosen.**

---

## 3. What was actually built

### `RequestProject/Verified/SmoothOverFieldReduced.lean`

*A smooth algebra / scheme over a field is reduced*, with **no** dimension
theory and **no** regular local rings.

`VasiuICM.SmoothReduced.isReduced_of_isStandardSmooth`,
`…isReduced_of_smooth`, `…isReduced_of_smooth_over_field`.

Argument: a standard smooth presentation `K[σ]/I` with relations indexed by
`P.rels ⊆ σ` is, after splitting the variables as `σ = P.map(rels) ⊕ τ`, a
*standard smooth of relative dimension `0`* — i.e. **étale** — algebra over
`K[τ]`.  An algebra étale over a domain embeds by flatness into its generic
fibre, which is étale over the fraction field, hence (by
`Algebra.Etale.iff_exists_algEquiv_prod`) a finite product of finite separable
field extensions, hence reduced.  Smoothness is standard-smooth locally on the
source, and reducedness is local, so the general case follows; the scheme
statement follows on an affine cover via `IsReduced.of_openCover`.

Supporting lemmas proved on the way: `sumAlgEquiv_pderiv`, `aeval_sumAlgEquiv`,
`splitGens`/`splitPres`/`splitPreSub` and their `jacobian` compatibility,
`isReduced_of_etale_of_isDomain`.

### `RequestProject/Verified/ConnectedReducedGlobalSectionsField.lean`

* `isField_of_isIntegral_of_trivialIdempotents` — an integral, reduced,
  nontrivial `K`-algebra whose only idempotents are `0`, `1` is a field.
  Elementary proof: factor a monic annihilating polynomial as `f = X ^ m * g`
  with `X ∤ g`; reducedness gives `x · g(x) = 0`; Bézout `u·X + v·g = 1` makes
  `e := u(x)·x` idempotent; `e = 1` gives `x` invertible, `e = 0` gives `x = 0`.
* `nontrivial_globalSections` — a nonempty scheme has nontrivial `Γ`.
* `eq_zero_or_one_of_isIdempotentElem` — a **connected reduced** scheme has only
  trivial idempotent global sections (`X.basicOpen e` is clopen; reducedness turns
  an empty basic open into a zero section).
* `isField_globalSections_of_universallyClosed` — the `H⁰` theorem:
  `f : X ⟶ Spec K` universally closed, `X` reduced and connected ⇒
  `IsField Γ(X, ⊤)`.
* `surjective_specMap_algebraMap`, `connectedSpace_of_connected_geometric_fibre` —
  connectedness of `X` from connectedness of the geometric fibre, using that
  `Surjective` is stable under base change.

### `RequestProject/Crystalline/AbelianConstancyProperFieldBase.lean` (updated)

New, **unconditional** declarations in `VasiuICM.AbelianSchemeCore`:

```lean
instance isReduced_carrier      (A : AbelianSchemeCore (Spec (CommRingCat.of K))) : IsReduced A.carrier
instance connectedSpace_carrier (A : AbelianSchemeCore (Spec (CommRingCat.of K))) : ConnectedSpace A.carrier
theorem  isIso_appTop           (A : AbelianSchemeCore (Spec (CommRingCat.of K))) : IsIso A.hom.appTop
theorem  properConstancyIntoVectorGroups_over_field       (A : …) : ProperConstancyIntoVectorGroups A.toCommGroupSchemeOver
theorem  abelianToLocallyFreeVectorGroupHomZero_over_field (A : …) : AbelianToLocallyFreeVectorGroupHomZero A.toCommGroupSchemeOver
```

and, in `Va3.Dieudonne.Messing`,

```lean
theorem abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule_over_field
    (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
    (D : RelativeH1ProjectiveModuleDatum A.toCommGroupSchemeOver) :
    AbelianSchemeUniversalVectorExtensionExists A
```

**None** of these carries `[IsIntegral A.carrier]`, `ContractedProductQuotients`,
or any other caller-supplied stand-in.  The round-6M results with
`[IsIntegral A.carrier]` at the `CommGroupSchemeOver` level
(`…_of_universallyClosed`) are retained unchanged: they are strictly more
general in the group-scheme direction (no smoothness, no connected fibres) and
are still used for the trivial-group-scheme non-vacuity witness and for
`structureSheafConstancy_of_universallyClosed`.

---

## 4. HOSTILE NOTE — the false shortcut

> **`ConnectedSpace X` + `IsReduced X` does NOT imply `IrreducibleSpace X`.**

Counterexample: `Spec (k[x,y]/(xy))`, the union of the two coordinate axes.  It
is reduced (the ideal `(xy)` is radical) and connected (the two axes meet at the
origin), but reducible.  Consequently **no** step of this round may derive
`IsIntegral A.carrier`, `IrreducibleSpace A.carrier`, or
`IsDomain Γ(A, O_A)` from the reducedness and connectedness that it establishes.

What the round establishes instead is the *weaker but sufficient* statement that
`Γ(A, O_A)` has no idempotents besides `0` and `1`; this, plus integrality over
`K` and reducedness, is already enough for `Γ(A, O_A)` to be a field.  The
load-bearing extra input over "connected + reduced" is precisely the *integrality
of the ring map* coming from universal closedness — not local irreducibility.

This note is duplicated as a module-level docstring in
`RequestProject/Verified/ConnectedReducedGlobalSectionsField.lean` and is
enforced mechanically by
`RequestProject/Audit/AbelianFieldIntegralityCompletionGuards.lean`, which fails
the build if

* any of the five public declarations above regains a mention of `IsIntegral`,
  `IrreducibleSpace`, `ContractedProductQuotients` or `StructureSheafConstancy`
  in its **type**, or
* the dependency cone of `VasiuICM.AbelianSchemeCore.isIso_appTop` acquires
  `AlgebraicGeometry.isField_of_universallyClosed` (the integrality-based route)
  or `AlgebraicGeometry.IsIntegral`, or
* any of them depends on a nonstandard axiom.

---

## 5. Forbidden shortcuts that were **not** used

The round explicitly forbids re-introducing integrality under another name.  The
following names do **not** occur anywhere in the project:

```
AbelianSchemeTotalSpaceIntegral
SmoothConnectedImpliesIntegral
GeometricallyIntegralAbelianFibres
```

and no `[IsReduced A.carrier]`, `[ConnectedSpace A.carrier]` or
`[IrreducibleSpace A.carrier]` instance hypothesis appears on any of the public
statements: reducedness and connectedness are *derived instances*
(`isReduced_carrier`, `connectedSpace_carrier`) obtained from the actual fields
`smooth_hom` and `connected_fibres` of `AbelianSchemeCore`.

---

## 6. Scope discipline

* No claim is made about `StructureSheafConstancy A` over a general base; the
  existing field-base theorem `structureSheafConstancy_of_universallyClosed`
  (integral + universally closed `CommGroupSchemeOver`) is untouched.
* No coherent-`H¹` machinery is begun.  The only remaining serious input to the
  field-base universal vector extension is the `H¹`/Ext representability datum
  `RelativeH1ProjectiveModuleDatum`.

## 7. Status

All new files build with `lake build`; no `sorry`, no new axioms (only
`propext`, `Classical.choice`, `Quot.sound`).
