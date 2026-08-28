# M-CRYS 6D — the classification in the actual (finite locally free) vector-group category

New module

* `RequestProject/Crystalline/LocallyFreeVectorExtensionClassification.lean`
  (§§1–10 below).

Changed modules

* `RequestProject/Crystalline/AbelianVectorExtensionRepresentability.lean` —
  the **corrected** abelian bridge and its converse; the round-6C bridge is kept
  but explicitly retracted as the final existence theorem.
* `RequestProject/Audit/LocallyFreeVectorExtensionGuards.lean` — new guards.

All modules build (focused builds and the whole-project `lake build`), contain
no `sorry` / `admit` / `axiom` / `@[implemented_by]` / `native_decide` /
`unsafe`, and `#print axioms` on every headline declaration returns only
`propext`, `Classical.choice`, `Quot.sound` (listed in §11).

---

## §0 The defect being repaired (Correction A of the round brief)

Round 6C indexed the classification by the finite **free** vector groups
`V(O_S^n)`.  Messing's source category is the finite **locally free** one,
`VasiuICM.IsVectorGroupLocally` — exactly the class in which the kernel of a
`MessingVectorExtension` lives.  Round 6C bridged the gap with

```lean
LocallyFreeVectorGroupsAreFree S : ∀ G, IsVectorGroupLocally G → IsVectorGroup G
```

which is false over a general base scheme, and consumed it in

```text
isUniversal_of_extVecRepresentation
messingUniversalVectorExtensionExists_of_representability
abelianSchemeUniversalVectorExtensionExists_of_representability.
```

This round removes that bridge instead of proving it.  The corrected
source-facing theorem
`abelianSchemeUniversalVectorExtensionExists_of_representabilityLocallyFree`
does not mention it, and a guard fails the build if it ever reappears there.

A general symmetric-algebra construction `P ↦ V(P)` was **not** built: it is not
needed, because the objects used are the group schemes the project already has.

---

## §1 The source category, as actual objects

```lean
structure LocallyFreeVectorGroup (S : Scheme) where
  toGroup : CommGroupSchemeOver S
  isVectorGroupLocally : IsVectorGroupLocally toGroup

abbrev LocallyFreeVectorGroupHom (K V : LocallyFreeVectorGroup S) :=
  GroupSchemeHomOver K.toGroup V.toGroup
```

Morphisms are actual homomorphisms of group schemes over `S` — not matrices, not
module homomorphisms.  Guards check both facts at type level.

## §2 Extensions with a fixed locally free kernel

```lean
structure VectorExtensionByGroup (A : CommGroupSchemeOver S)
    (K : LocallyFreeVectorGroup S) where
  toMessingVectorExtension : MessingVectorExtension A
  kerIso : GroupSchemeIsoOver toMessingVectorExtension.ker K.toGroup
```

Actual group-scheme data, never an equality of ranks.

The key structural consequence, and the reason the freeness bridge disappears:

```lean
MessingVectorExtension.toByGroup (Y : MessingVectorExtension A) :
  VectorExtensionByGroup A ⟨Y.ker, Y.ker_isVectorGroupLocally⟩
```

Every Messing extension is *already* an object of the corrected classification,
through its own kernel.

## §3 Groupoid and classes (generalised, proofs reused)

`IsMorphismOverLF`, `IsMorphismOverLF.comp`, `isMorphismOverLF_id`,
`IsMorphismOverLF.congr_hom`, `IsMorphismOverLF.inv_of_isIso`, `IsoByLF` with
proved reflexivity / symmetry / transitivity, `extensionSetoidLF`,
`ExtVecClassLF A K = Quotient (extensionSetoidLF A K)`, `extClassLF`,
`extClassLF_eq_iff`.  There is no supplied `ExtensionClass` type.

## §4 Pushout boundary in the correct category

`IsExtensionPushoutLF φ X Y u` quantifies over

```text
L : LocallyFreeVectorGroup S,  χ : Hom(V, L),  Z : VectorExtensionByGroup A L,
```

so the boundary is now stated for actual locally free `K`, `V`, `φ`, `X`.
Proved in this category: `isExtensionPushoutLF_id`, `IsExtensionPushoutLF.comp`
(pasting), `IsExtensionPushoutLF.unique`, `IsExtensionPushoutLF.congr_source`
(independence of the representative).

Existence remains isolated as the single statement

```lean
VectorExtensionPushoutRepresentabilityLocallyFree A
```

and was the deliverable of round M-CRYS 6E (contracted product / associated
torsor `E ×^K V`).  Nothing in the project assumes it.

**Status after round 6E.**  It is now a *theorem*, conditional only on the
effectivity input isolated in that round:

```lean
theorem Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentabilityLocallyFree
    {A : CommGroupSchemeOver S} (hQ : ContractedProductQuotients A) :
    VectorExtensionPushoutRepresentabilityLocallyFree A
```

in `RequestProject/Crystalline/VectorExtensionContractedProductDescent.lean`,
where `ContractedProductQuotients A` asserts only that the actual prequotient
`E ×_S V` admits an actual quotient scheme by the actual free antidiagonal
`K`-action, with the quotient map an affine faithfully flat cover (plus the two
general Stacks 02VL/02VM fppf-local-on-source facts absent from the pinned
Mathlib).  Everything else — the descended commutative group law, the
projection to `A`, the inclusion of `V`, the identification of the kernel with
`V`, the canonical map `u : E → E ×^K V` and the full `IsExtensionPushoutLF`
universal property — is proved.  See
`VECTOR_EXTENSION_CONTRACTED_PRODUCT_AUDIT.md`.

## §5 The Ext functor

`extVecMapLF H φ : ExtVecClassLF A K → ExtVecClassLF A V`, with `extVecMapLF_id`
and `extVecMapLF_comp` **proved**.

## §6 Representability in the correct category

```lean
ExtVecRepresentationLocallyFree H U :
  ∀ V : LocallyFreeVectorGroup S,
    Function.Bijective fun φ : LocallyFreeVectorGroupHom K V =>
      extVecMapLF H φ (extClassLF U)
```

quantified over **all** locally free vector groups, not over `V(O^n)`.
`VectorExtensionFunctorRepresentedByLocallyFree H K` is its existential form.

Direction (A) is proved:
`extVecRepresentationLocallyFree_of_isUniversal` (injectivity from the
uniqueness half of Messing's universal property; surjectivity from the pushout
hypothesis and `ExtensionShortFiveLemmaLocallyFree`).

## §7 Representability → universality, with no global-freeness bridge

```lean
theorem isUniversal_of_extVecRepresentationLocallyFree
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    {K : LocallyFreeVectorGroup S} {U : VectorExtensionByGroup A K}
    (hrep : ExtVecRepresentationLocallyFree H U)
    (hR : VectorExtensionHomRigidityLocallyFree U.toMessingVectorExtension) :
    IsUniversalMessingVectorExtension U.toMessingVectorExtension
```

An arbitrary Messing extension `Y` enters through `Y.ker` and
`Y.ker_isVectorGroupLocally`; there is **no** step
`obtain ⟨n, _, ker ≅ V(O^n)⟩ := hfree …`.

*Intermediate status.*  The rigidity hypothesis
`VectorExtensionHomRigidityLocallyFree` (`Hom(U.E, V) = 0` for every locally free
vector group `V`) is retained **temporarily**, exactly as the round brief
permits; Correction C is the business of round M-CRYS 6F, which must decide
whether the smaller inputs (short five lemma, `Hom(A,V) = 0`, fppf descent of a
difference morphism) suffice.

## §8 The corrected remaining classical theorem

```lean
MazurMessingRepresentabilityTheoremLocallyFree A :
  ∃ (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    (K : LocallyFreeVectorGroup S) (U : VectorExtensionByGroup A K),
    ExtVecRepresentationLocallyFree H U ∧
      VectorExtensionHomRigidityLocallyFree U.toMessingVectorExtension
```

with the proved payoffs

```lean
messingUniversalVectorExtensionExists_of_representabilityLocallyFree :
  MazurMessingRepresentabilityTheoremLocallyFree A →
    MessingUniversalVectorExtensionExistsStatement A

abelianSchemeUniversalVectorExtensionExists_of_representabilityLocallyFree :
  MazurMessingRepresentabilityTheoremLocallyFree A.toCommGroupSchemeOver →
    AbelianSchemeUniversalVectorExtensionExists A
```

and the converse

```lean
vectorExtensionFunctorRepresentedByLocallyFree_of_abelianUVE :
  E(A) exists → pushouts → short five →
    the functor is represented by ⟨ker E(A), …⟩
```

which — unlike the round-6C converse — needs **no** identification of `ker E(A)`
with a free vector group.

## §9 The finite free development is retained, as a specialization

Nothing of round 6C was deleted.  Proved adapters:

| adapter | statement |
| --- | --- |
| `freeLocallyFreeVectorGroup n S` | `V(O_S^n)` is an object of the source category |
| `VectorExtensionBy.toByGroup` / `VectorExtensionByGroup.toFinFree` | mutually inverse (`rfl`) |
| `isMorphismOverLF_iff_isMorphismOver`, `isoByLF_iff_isoBy` | the two morphism/groupoid notions agree on the free part |
| `extClassEquivLF` | `ExtVecClass A n ≃ ExtVecClassLF A (freeLocallyFreeVectorGroup n S)` |
| `extClassToLF_extVecMap` | the equivalence intertwines `extVecMap` with `extVecMapLF` |
| `VectorExtensionPushoutRepresentabilityLocallyFree.toFinFree` | LF pushouts ⇒ finite free pushouts |
| `ExtensionShortFiveLemmaLocallyFree.toFinFree`, `VectorExtensionHomRigidityLocallyFree.toFinFree` | the LF boundaries imply the finite free ones |
| `extVecRepresentation_of_locallyFree` | LF representability ⇒ round-6C representability |

The converse of the last row is **false in general**; that asymmetry is the
whole content of the correction.

## §10 What is explicitly retracted

The wording of `VECTOR_EXTENSION_REPRESENTABILITY_REPORT.md` §§9, 13, according
to which the exact remaining classical theorem is

```text
LocallyFreeVectorGroupsAreFree S  +  finite-free MazurMessingRepresentabilityTheorem
```

is **withdrawn**.  The finite free development is mathematically valid but its
category is too small for the general source theorem.  The corrected statement
is §8 above.

## §11 Axioms of the headline declarations

`#print axioms` returns `[propext, Classical.choice, Quot.sound]` for

```text
abelianSchemeUniversalVectorExtensionExists_of_representabilityLocallyFree
messingUniversalVectorExtensionExists_of_representabilityLocallyFree
isUniversal_of_extVecRepresentationLocallyFree
extVecRepresentationLocallyFree_of_isUniversal
vectorExtensionFunctorRepresentedByLocallyFree_of_abelianUVE
extVecMapLF_id, extVecMapLF_comp
extVecRepresentation_of_locallyFree
```

## §12 Guards (round brief §8)

`RequestProject/Audit/LocallyFreeVectorExtensionGuards.lean`:

1. neither the type nor the project-restricted dependency closure of the
   corrected path may mention `LocallyFreeVectorGroupsAreFree` — a hostile
   declaration reintroducing `hfree : LocallyFreeVectorGroupsAreFree S` into the
   new bridge makes the build fail (the guard predicate was verified to fire on
   the superseded round-6C bridge, which does carry that hypothesis);
2. the corrected representability statement must keep quantifying over actual
   `LocallyFreeVectorGroup` objects, whose field is an actual
   `IsVectorGroupLocally` proof;
3. the corrected statements may not be indexed by `vectorGroupOn` /
   `affineSpaceGroup`, i.e. the finite free category may not be silently
   relabelled as the full one;
4. `extVecMapLF` must keep taking the pushout hypothesis explicitly;
5. no dual-abelian datum, `Hom`-into-Witt candidate or `ω_{A^∨}` comparison in
   the dependency closure.

## §13 Dependency chain after 6D

```text
actual finite locally free vector groups     LocallyFreeVectorGroup
        ↓
actual extensions                            VectorExtensionByGroup
        ↓
actual pushout boundary                      IsExtensionPushoutLF (+ 6E existence)
        ↓
actual Ext-class functor                     ExtVecClassLF / extVecMapLF
        ↓
representability                             ExtVecRepresentationLocallyFree
        ↓
universality                                 IsUniversalMessingVectorExtension
```

with **no** global-freeness bridge.  Remaining inputs, all isolated:
`ContractedProductQuotients` — the round-6E effectivity input that now replaces
`VectorExtensionPushoutRepresentabilityLocallyFree`, which is a theorem given it —
`ExtensionShortFiveLemmaLocallyFree` and
`VectorExtensionHomRigidityLocallyFree` (round 6F), and the construction of the
representing vector group (round 6G, not started).

Nothing about `Pic⁰`, Poincaré bundles, dual abelian schemes, higher direct
images or coherent cohomology was introduced in this round.
