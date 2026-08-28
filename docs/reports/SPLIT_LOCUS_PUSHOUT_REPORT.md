# Round M-CRYS 6H-2 — pushouts on the split locus, and the triviality criterion

**Files.**

* `RequestProject/Crystalline/SplitVectorExtensionsPushout.lean` (mathematics)
* `RequestProject/Audit/SplitVectorExtensionsPushoutGuards.lean` (hostile-audit
  guards)

**Informal sources.** Mazur–Messing, *Universal extensions and one dimensional
crystalline cohomology*, LNM 370, Ch. I (the pushout `φ_*X` as the contracted
product `E ×^K V`; the zero class of `Ext(A, K)`); Messing, *The crystals
associated to Barsotti–Tate groups*, LNM 264, Ch. I (`E → A` as an fppf
`K`-torsor, trivialised on a cover).

## 1. What the round does

Round 6E reduced the whole pushout construction to a single geometric input,
`Va3.Dieudonne.Messing.ContractedProductQuotients A`.  Round 6H *constructed* the
contracted-product quotient for every extension whose projection admits a
section.  This round joins the two and, separately, settles the exact relation
between "split" and "trivial".

### 1.1 The split locus

```text
SplitVectorExtensions A :=
  ∀ K (X : VectorExtensionByGroup A K), Nonempty X.Splitting
```

— a *bare scheme-theoretic* section of the projection, i.e. triviality of the
underlying `K`-torsor.  From it:

| Theorem | Conclusion |
|---|---|
| `contractedProductQuotients_of_split` | the round-6E input `ContractedProductQuotients A` |
| `vectorExtensionPushoutRepresentabilityLocallyFree_of_split` | the round-6D pushout boundary |
| `vectorExtensionPushoutRepresentability_of_split` | the round-6C finite-free pushout boundary |

The only hypotheses beyond splitness are the two *general* facts of Stacks 02VL
(flatness is fppf-local on the source) and 02VM (local finite presentation is
fppf-local on the source), which are absent from the pinned Mathlib and were
already carried by round 6E.  They are explicit named hypotheses, never axioms.

Non-vacuity: `VectorExtensionByGroup.trivialExtension_isSplit`.

The split locus is moreover **stable under pushout**: the descended projection of
the split contracted product is proved to be the actual first projection
(`Splitting.projQ_eq`), so the zero section `a ↦ (a, 0)` splits it
(`Splitting.extensionSplitting`).

### 1.2 Homomorphic splittings and the zero class

`HomSplitting X` is a splitting whose section is a homomorphism of group
schemes.  For such a splitting the morphism

```text
toIso : A ×_S K ⟶ E,   (a, k) ↦ s(a) + i(k)
```

is proved to be a homomorphism, to lie over `A`, to restrict to the identity on
the kernels, and to be an isomorphism with the explicit two-sided inverse
`e ↦ (proj e, e − s(proj e))` built from the round-6H retraction.  Hence

```text
HomSplitting.isoByLF_trivialExtension : IsoByLF (trivialExtension A K) X
HomSplitting.extClassLF_eq            : extClassLF X = extClassLF (trivialExtension A K)
```

and, conversely, transporting the zero section `a ↦ (a, 0)` along an
isomorphism of extensions gives `nonempty_homSplitting_of_isoByLF`.  Together:

```text
extClassLF_eq_trivial_iff_nonempty_homSplitting :
  extClassLF X = extClassLF (trivialExtension A K) ↔ Nonempty X.HomSplitting
```

This is exactly the classical statement that the zero element of `Ext(A, K)` is
the class of the extensions admitting a homomorphic section.

### 1.3 The precise gap between "split" and "trivial"

`splitVectorExtensions_of_extClassLF_trivial` shows that if *every* extension of
`A` is trivial then the split-locus hypothesis holds.  The converse is not
claimed and is false in general: `Splitting` forgets the group structure of the
section, which is precisely why round 6H could use it to build the contracted
product without knowing anything about `Ext(A, K)`.

## 2. Honest scope

* The **general (non-split) case** of the round-6E input remains open.  It needs
  effectivity of fppf descent for affine morphisms (Stacks 0246 / 02L5), absent
  from the pinned Mathlib.  Nothing in this round narrows that gap.
* Stacks 02VL and 02VM remain hypotheses.
* Nothing here touches rounds 6I (`Hom(A, V) = 0`, i.e.
  `ProperConstancyIntoVectorGroups`) or 6J (the genuine relative-`H¹`
  classification): both need direct images of quasi-coherent sheaves, which the
  pinned Mathlib does not have.  See
  `ABELIAN_TO_VECTOR_GROUP_HOM_ZERO_AUDIT.md`.

## 3. Verification

* `lake build` of the two new modules: clean.
* No `sorry`, no `admit`, no `axiom`, no `native_decide`, no
  `@[implemented_by]`; `python3 scripts/check_source_hygiene.py` passes.
* The guard file mechanically checks, against the environment, that the
  triviality criterion does not depend on `ContractedProductQuotient(s)`, on the
  two fppf-local-on-source statements, or on `LocallyFreeVectorGroupsAreFree`;
  that the split-locus pushout theorem really goes through the round-6H
  construction; and that the headline cone uses only
  `propext`, `Classical.choice`, `Quot.sound`.
