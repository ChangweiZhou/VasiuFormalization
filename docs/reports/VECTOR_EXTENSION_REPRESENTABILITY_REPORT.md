# M-CRYS 6C — vector-extension classification functor and universal-extension representability

New modules

* `RequestProject/Crystalline/VectorExtensionClassification.lean` — the whole
  categorical reduction (§§1–12 below).
* `RequestProject/Crystalline/AbelianVectorExtensionRepresentability.lean` —
  transport of the reduction to the round-6B abelian-scheme boundary.
* `RequestProject/Audit/VectorExtensionRepresentabilityGuards.lean` — guards
  (type-level examples, textual checks and dependency-closure checks).

All three build (focused builds), contain no `sorry`/`admit`/`axiom`/
`@[implemented_by]`/`native_decide`, and `#print axioms` on every principal
declaration returns only `propext`, `Classical.choice`, `Quot.sound`.

---

## Dependency diagram (as actually formalised)

```text
actual vector extensions            VectorExtensionBy A n
   (Messing extension  +               = MessingVectorExtension A
    actual kernel iso to V(O^n))         + GroupSchemeIsoOver ker (V(O^n))
        ↓                             IsMorphismOver φ X Y f   (morphisms over a linear map)
        ↓                             IsoBy / extensionSetoid / ExtVecClass A n
pushout                             IsExtensionPushout φ X Y u   (universal property)
        ↓                             uniqueness + independence of representative: PROVED
        ↓                             existence: VectorExtensionPushoutRepresentability (BOUNDARY)
extension class functor ExtVec_A    extVecMap H φ : ExtVecClass A n → ExtVecClass A m
        ↓                             extVecMap_id, extVecMap_comp: PROVED
representability by K               ExtVecRepresentation H U,
        ↓                             VectorExtensionFunctorRepresentedBy H k
        ↓                             (A) extVecRepresentation_of_isUniversal: PROVED
        ↓                             (B) isUniversal_of_extVecRepresentation: PROVED
universal extension E(A)            MessingUniversalVectorExtensionExistsStatement A
                                      = AbelianSchemeUniversalVectorExtensionExists A
```

---

## §1 The classical category, frozen

Read off Mazur–Messing I (universal extensions and one-dimensional crystalline
cohomology) and Messing LNM 264 Ch. I/IV:

| classical notion | formalised as | variance |
| --- | --- | --- |
| object: vector extension of `A` by `V(M)` | `VectorExtensionBy A n` (Messing extension + actual kernel isomorphism to `V(O_S^n)`) | — |
| morphism of extensions over `f : V(M) → V(N)` | `IsMorphismOver φ X Y f` | — |
| isomorphism of extensions | `IsoBy` (morphism over the identity, iso on total spaces) | — |
| pushout `f_*X` | `IsExtensionPushout φ X Y u` | **covariant** in the vector group |
| classifying functor `M ↦ Ext(A, V(M))` | `n ↦ ExtVecClass A n`, action `extVecMap H φ` | **covariant** |
| Baer sum | *not built* (see §6) | — |

Compatibility with the kernel is not an axiom of a morphism in the informal
source and it is not one here either: `MessingVectorExtension.kerMap` (round
5D) produces the induced map of kernels, and this round adds
`MessingVectorExtension.kerMap_id`, `kerMap_comp`, `mono_incl` and
`isMonHom_kerMap` (the induced kernel map is a homomorphism of group schemes).
A morphism of extensions over `φ` is a total-space homomorphism over `A` whose
induced kernel map *is* `φ` under the two identifications.

## §2 Vector groups from modules — which module category?

The only vector groups the project constructs are
`VasiuICM.VectorGroup.affineSpaceGroup n S = 𝔸(n; S) = V(O_S^n)` for an index
type `n`; for `n` finite these are the vector groups of finite **free**
modules.  That is the category used (`vectorGroupOn`, `VectorGroupHom`), and it
is the smallest one in which the classification can be stated with actual
objects.

* No `V(M)` for a general finite projective / finite locally free module exists
  in the project, so the finite-projective category could not be used without
  first constructing `V(M)` — which is not done and is not claimed.
* Finite locally free is **not** silently replaced by finite free: the
  source-facing kernel class remains `IsVectorGroupLocally`, and the unproved
  statement measuring the difference, `LocallyFreeVectorGroupsAreFree S`,
  appears as an **explicit hypothesis** of the only theorem that needs it
  (direction (B), `isUniversal_of_extVecRepresentation`).
* The morphisms are actual group-scheme homomorphisms `V(O^n) ⟶ V(O^m)`
  (`GroupSchemeHomOver`), not a matrix surrogate.

## §3 Extensions with fixed kernel module

`VectorExtensionBy A n` carries the actual Messing extension plus a
`GroupSchemeIsoOver` between its kernel and `V(O_S^n)` — actual group-scheme
data, not equality of ranks.  Morphisms commute with the projection to `A`, and
their kernel behaviour is pinned by the identifications.

## §4 Isomorphism classes

Worked at groupoid level first (`IsoBy`, with reflexivity, symmetry and
transitivity **proved**; symmetry needed the new lemma
`IsMorphismOver.inv_of_isIso`).  The quotient is then a real one:
`extensionSetoid A n` and `ExtVecClass A n = Quotient (extensionSetoid A n)`.
There is **no** supplied `ExtensionClass : Type`.

## §5 Pushout along a linear map

`IsExtensionPushout φ X Y u` states the universal property in the fibered form:
every morphism `X → Z` over a composite `φ ≫ χ` factors uniquely through `u` by
a morphism over `χ`.  Proved from it:

* `isExtensionPushout_id` — an extension is its own pushout along the identity;
* `IsExtensionPushout.comp` — pushouts compose (the pasting law);
* `IsExtensionPushout.unique` — two pushouts of the same extension along the
  same map are isomorphic as extensions;
* `IsExtensionPushout.congr_source` — isomorphic extensions have isomorphic
  pushouts (independence of the representative).

Existence is **not** assumed wholesale: it is isolated as the single
scheme-theoretic statement

```text
VectorExtensionPushoutRepresentability A :
  ∀ n m (φ : V(O^n) ⟶ V(O^m)) (X : VectorExtensionBy A n),
    ∃ Y u, IsExtensionPushout φ X Y u
```

Search for reusable machinery: the project's finite-group/quotient/descent
files (`TorsionScheme`, `KernelGroupObject`, `AbelianIsogeny`, the fppf
material in `MessingVectorExtension`) provide kernels, torsion subschemes and
fppf-cover stability, but **no quotient of a scheme by a group-scheme action**
and no fpqc descent of such quotients.  That single missing construction —
`(X.E ×_A V(O^m))/V(O^n)` — is exactly what the boundary above names.

## §6 Baer sum

Not built.  The formalised route (pushout + universal property) never uses the
abelian-group structure on `Ext(A, V)`, so constructing the Baer sum would be
unused scaffolding.  This is recorded in the module itself.

## §7 Classifying functor

`extVecMap H φ : ExtVecClass A n → ExtVecClass A m`, defined by pushout on
representatives with independence proved, and

* `extVecMap_id` — identity law, **proved**;
* `extVecMap_comp` — composition law, **proved**.

## §8 Representability ↔ universal vector extension

`ExtVecRepresentation H U` says that `φ ↦ φ_*[U]` is a **bijection**
`Hom(V(O^k), V(O^m)) ≃ ExtVecClass A m` for every finite `m`;
`VectorExtensionFunctorRepresentedBy H k` says such a `U` exists.

* **(A)** `extVecRepresentation_of_isUniversal` — **proved**: a universal
  Messing extension with kernel identified with `V(O^k)` represents the
  functor.  Injectivity uses only the uniqueness half of Messing's universal
  property; surjectivity uses the pushout hypothesis and one further isolated
  statement, `ExtensionShortFiveLemma A` (a morphism of extensions by the same
  vector group that is the identity on kernel and base is an isomorphism —
  the fppf short five lemma, absent from the pinned Mathlib).
* **(B)** `isUniversal_of_extVecRepresentation` — **proved**: a representing
  and *rigid* `U` is a universal Messing extension, given
  `LocallyFreeVectorGroupsAreFree S`.  Rigidity is the classical
  `Hom(E, vector group) = 0` (`VectorExtensionHomRigidity`); the bridge from
  rigidity to the `∃!` form of the universal property
  (`hom_unique_of_rigidity`) is proved here, using the group structure on
  hom-sets into a group object, the factorisation through the categorical
  kernel, and the new lemma `isMonHom_of_comp_incl`.

## §9 The remaining classical theorem, exactly

```text
MazurMessingRepresentabilityTheorem A :
  ∃ (H : VectorExtensionPushoutRepresentability A) (k : Type u) (_ : Finite k)
    (U : VectorExtensionBy A k),
      ExtVecRepresentation H U ∧ VectorExtensionHomRigidity U.toMessingVectorExtension
```

and, proved from it,

```text
messingUniversalVectorExtensionExists_of_representability :
  LocallyFreeVectorGroupsAreFree S → MazurMessingRepresentabilityTheorem A →
    MessingUniversalVectorExtensionExistsStatement A
abelianSchemeUniversalVectorExtensionExists_of_representability :
  LocallyFreeVectorGroupsAreFree (Spec R) →
    MazurMessingRepresentabilityTheorem A.toCommGroupSchemeOver →
      AbelianSchemeUniversalVectorExtensionExists A
```

The converse transport is also proved
(`vectorExtensionFunctorRepresentedBy_of_abelianUVE`): if `E(A)` exists and its
kernel is identified with a finite free vector group, the functor is
represented by that vector group.

## §10 Optional identification only

`RepresentingVectorGroupComparison k Dual` records, as a *future* comparison,
that the representing vector group should be `V(ω_{A^∨}) ≅ V((R¹f_*O_A)^∨)`.
It is stated parametrically in whatever `Dual` a later duality theory produces,
it is proved nowhere, and a guard checks that it does **not** occur in the
dependency closure of any representability statement.

## §11 No Picard mega-project

Nothing about `Pic⁰`, the Poincaré bundle, higher direct images, line bundles
or coherent cohomology was introduced.

## §12 Hostile tests

| test | formal statement | status |
| --- | --- | --- |
| an arbitrary vector extension does not represent | `isIso_of_pushout_represents`: if `U` represents and `ψ_*U` represents, then `ψ` is invertible — so pushing `U` forward along a non-invertible map gives a non-representing extension | proved |
| a wrong kernel `K` does not represent automatically | `representing_kernels_iso`: two representing kernels are isomorphic vector groups | proved |
| same rank is insufficient | same as the first row: `ψ_*U` has kernel `V(O^k)` of the *same* rank when `ψ` is an endomorphism, yet represents only if `ψ` is invertible | proved |
| representability is not vacuous | `extVecClass_subsingleton_of_empty_representing_kernel`: a trivial representing kernel forces every `ExtVecClass A m` to be a single class | proved |
| no `DualAbelianSchemeCandidate` in the representability statement | textual + dependency-closure guards on `VectorExtensionBy`, `ExtVecClass`, `IsExtensionPushout`, `extVecMap`, `ExtVecRepresentation`, `MazurMessingRepresentabilityTheorem` and the abelian bridge | guards live, verified to fire on a hostile declaration |
| `Hom`-into-Witt quarantined | same closure guard forbids `Va3.Dieudonne.homWittCandidateModule` | guard live |
| pushouts not assumed silently | arity guard: `extVecMap` must take `VectorExtensionPushoutRepresentability` | guard live |

## §13 Verdicts

```text
pushout actual:                     YES (universal property, uniqueness, pasting and
                                    independence all proved; EXISTENCE is one isolated
                                    boundary, VectorExtensionPushoutRepresentability)
ExtVec functor actual:              YES (actual quotient of the actual groupoid;
                                    identity and composition laws proved)
representability ↔ UVE proved:      YES (both directions proved:
                                    extVecRepresentation_of_isUniversal and
                                    isUniversal_of_extVecRepresentation)
```

**Remaining classical theorem (exact statement).**  For a commutative group
scheme `A` over `S` (in particular for an abelian scheme over `Spec R`):

```text
∃ (H : VectorExtensionPushoutRepresentability A) (k : Type u) (_ : Finite k)
  (U : VectorExtensionBy A k),
    ExtVecRepresentation H U ∧ VectorExtensionHomRigidity U.toMessingVectorExtension
```

i.e. (i) pushouts of vector extensions along linear maps of vector groups
exist, (ii) some finite free vector group `V(O^k)` carries an extension `U`
whose pushouts biject with all extension classes, and (iii) `U` admits no
non-trivial homomorphism to a vector group.  Two further statements are used
only where indicated and are likewise isolated: `ExtensionShortFiveLemma A`
(needed for direction (A) only) and `LocallyFreeVectorGroupsAreFree S` (needed
for direction (B) only, i.e. to re-enter the locally free source category).

```text
SHOULD NEXT ROUND BUILD PICARD/COHERENT COHOMOLOGY: NO
```

The next mountain is **not** Picard or coherent cohomology; it is the
scheme-theoretic quotient underlying the pushout.  Minimal missing objects, in
the order they are needed:

1. the quotient of a scheme by a free action of a vector group — concretely
   `(X.E ×_A V(O^m))/V(O^n)` — together with the fppf descent showing that the
   quotient is a scheme and that the induced sequence is again fppf-exact
   (this discharges `VectorExtensionPushoutRepresentability`);
2. the fppf short five lemma for group schemes (`ExtensionShortFiveLemma`);
3. rigidity `Hom(E, 𝔾ₐ) = 0` for the candidate extension
   (`VectorExtensionHomRigidity`);
4. only then the genuinely cohomological input — the construction of the
   representing vector group itself, which classically is
   `V((R¹f_*O_A)^∨)` — for which coherent cohomology *would* be needed.  That
   is the point at which a Picard/coherent-cohomology project becomes
   unavoidable; the identification of the representing module with `ω_{A^∨}`
   remains a separate comparison statement (§10) and never enters the
   construction.

---

## §14 RETRACTION (round M-CRYS 6D)

The status language of §§2, 8, 9 and 13 above is **withdrawn** in one respect.

This report describes the classification functor indexed by the finite **free**
vector groups `V(O_S^n)`.  That development is mathematically valid, but its
category is **too small** for Messing's source theorem, whose vector groups are
the finite **locally free** ones (`VasiuICM.IsVectorGroupLocally`).  In
particular it is **no longer claimed** that the exact final existence theorem is

```text
LocallyFreeVectorGroupsAreFree S
+ finite-free MazurMessingRepresentabilityTheorem A.
```

`LocallyFreeVectorGroupsAreFree S` is false over a general base scheme, so it
may not occur in a final abelian-scheme existence theorem.

The corrected statement, and the corrected source-facing bridge, are

```text
MazurMessingRepresentabilityTheoremLocallyFree A
abelianSchemeUniversalVectorExtensionExists_of_representabilityLocallyFree
```

in `RequestProject/Crystalline/LocallyFreeVectorExtensionClassification.lean`
and `RequestProject/Crystalline/AbelianVectorExtensionRepresentability.lean`;
see `LOCALLY_FREE_VECTOR_EXTENSION_CLASSIFICATION_REPORT.md`.  The finite free
theorems of this report survive as a **specialization** of the corrected ones
(`extVecRepresentation_of_locallyFree`,
`VectorExtensionPushoutRepresentabilityLocallyFree.toFinFree`,
`ExtensionShortFiveLemmaLocallyFree.toFinFree`,
`VectorExtensionHomRigidityLocallyFree.toFinFree`), and only as that.

Two further items of §13 are corrected:

* the pushout to be constructed is the **contracted product** `E ×^K V` — the
  `V`-torsor over `A` associated with the `K`-torsor `E → A` through `φ` — and
  **not** an unexamined quotient written `(X.E ×_A V)/K`;
* the rigidity input `Hom(E, V) = 0` is **not** yet known to be the minimal
  uniqueness input; round M-CRYS 6F must decide whether the short five lemma,
  `Hom(A, V) = 0` and fppf descent already suffice.

## §15 Round M-CRYS 6E: the pushout is constructed (contracted product)

The first of the two items above is now executed.  The pushout is built as the
**contracted product** `E ×^K V`, i.e. the quotient of the actual prequotient
`E ×_S V` by the actual free antidiagonal action
`k · (e, v) = (e + i(k), v − φ(k))`.  No object of the form `E ×_A V` is used
anywhere.

New modules:

* `RequestProject/Crystalline/OverSchemeDescent.lean` —
  `VasiuICM.IsOverCover` (affine, flat, surjective morphism of `Over S`) with
  `epi`, `eq_of_comp_eq`, `descend` (from the repository's general-target fpqc
  morphism descent), `baseChange`, `comp`, `tensor`, `id`.
* `RequestProject/Crystalline/VectorExtensionContractedProduct.lean` —
  the torsor difference `torsorDiff` with its additivity, the comparison
  isomorphism `E ×_A E ≅ K ×_S E`, the `V`-valued cocycle `cocycleV` with the
  cocycle identity **proved**, the prequotient and the antidiagonal action with
  its freeness.
* `RequestProject/Crystalline/VectorExtensionContractedProductDescent.lean` —
  the descended commutative group scheme, `projQ`, `inclV`, `u`, the kernel
  identification `existsUnique_liftV`, the packaged
  `VectorExtensionByGroup A V`, the proof of `IsExtensionPushoutLF φ X · u`,
  and the boundary discharge
  `vectorExtensionPushoutRepresentabilityLocallyFree`.
* `RequestProject/Audit/VectorExtensionContractedProductGuards.lean` — the
  eight hostile-audit guards of the round.

**Exact achieved status.**  The pushout-existence boundary of the locally-free
path is *reduced*, not removed.  What remains is the single effectivity input

```lean
Va3.Dieudonne.Messing.ContractedProductQuotients A
```

(existence of the quotient scheme of `E ×_S V` by the free antidiagonal
`K`-action as an affine faithfully flat cover), together with the two general
Stacks 02VL/02VM fppf-local-on-source statements carried in
`ContractedProductQuotient.Inputs`.  Given that input, everything the round
asked for is a theorem: group law, projection, inclusion, kernel identification
`ker(E_φ → A) ≅ V`, canonical map `u : E → E_φ`, and the extension pushout
universal property.  The finite-free theory is obtained by specialization
(`vectorExtensionPushoutRepresentability_of_contractedProduct`), not by a second
geometric construction.  See
`VECTOR_EXTENSION_CONTRACTED_PRODUCT_AUDIT.md`.

No `sorry`, no new `axiom`; the headline theorems depend only on `propext`,
`Classical.choice` and `Quot.sound`.
