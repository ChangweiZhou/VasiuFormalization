# Universal vector extension of an abelian scheme

**Round M-CRYS 6A — 17 August 2026.**
Run after M-CRYS 5D reported `SAFE TO ATTACK UVE EXISTENCE: YES`.

New Lean material:

* `RequestProject/Crystalline/AbelianUniversalVectorExtension.lean`
* `RequestProject/Audit/AbelianUVEGuards.lean`
* `scripts/check_abelian_uve.sh`

Focused builds of both modules succeed; both are free of `sorry`, `admit`,
`axiom`, `@[implemented_by]` and `native_decide`, and `#print axioms` on the
principal declarations returns only `propext`, `Classical.choice`, `Quot.sound`.

---

## Required table

| item | status |
|---|---|
| dual abelian scheme | **boundary** (`DualAbelianSchemeDatum`, `DualAbelianSchemeExists`) |
| canonical vector kernel | **actual** module `ω_{A^∨} = Lie(A^∨)^∨`, built from the dual datum (`canonicalVectorKernelModule`, `HasCanonicalVectorKernel`) |
| extension existence | **boundary** — one statement, `AbelianSchemeUniversalVectorExtensionExists` |
| fppf exactness | **derived** — inherited from `MessingVectorExtension`; `isFppfCover_proj_universalVectorExtension` is proved from the produced object |
| universality | **actual** (given the existence boundary): `isUniversal_universalVectorExtension`, proved |
| base change | **boundary** for `E(A)_{R'} ≅ E(A_{R'})` (`UniversalVectorExtensionBaseChangeStatement`); the carrier statement `D_Messing(A) ⊗_R R' ≅ D_Messing(A_{R'})` is **derived** (`dMessingAbelianUVE_baseChange`, proved) |
| `D_Messing(A)` | **conditional** — actual object `dMessingAbelianUVE A D h`, defined under the single existence theorem, with independence of presentation proved |

---

## 0. Strategic choice

The **abelian-scheme route** was taken, as instructed. No BT-level universal
extension was formalised: the `p`-divisible group of `A` exists in the project
only as its finite-level tower, and that tower is quarantined
(`Va3.Dieudonne.Messing.Quarantine`), so no honest universal extension can be
attached to it yet. The guard module checks that the quarantined tower stays out
of the dependency closure of everything built in this round.

## 1. The classical theorem, frozen

Source: Vasiu `Va3_src/Va3_2003.tex` §5.2.2 ("the dual of the Lie algebra of the
universal vector extension of the abelian scheme `A`"); Mazur–Messing, *Universal
extensions and one dimensional crystalline cohomology*, LNM 370, Ch. I §1.9;
Messing, LNM 264, Ch. I §1.10 and Ch. IV.

Frozen content (reproduced in the module docstring of
`AbelianUniversalVectorExtension.lean`, §1):

* **Base hypotheses on `S`.** None beyond `A/S` being an abelian scheme: the
  universal extension of an abelian scheme exists over an arbitrary base scheme.
  (Only the BT-group version needs `p` locally nilpotent on the base — one more
  reason the abelian route is the correct first target.) In this project the base
  is `Spec R`, since the intrinsic `Lie` is built from `R`-dual numbers.
* **Exact sequence.** `0 → V(A) → E(A) → A → 0`, exact as fppf sheaves: the
  projection is faithfully flat and locally of finite presentation. This is
  exactly the strengthening `MessingVectorExtension` carries over the categorical
  extension notion (round M-CRYS 5C).
* **Exact kernel vector group — the dual is *not* guessed.** The kernel is the
  vector group of

  ```text
  ω_{A^∨} = e^*Ω¹_{A^∨/S} = Lie(A^∨)^∨ = (R¹f_*O_A)^∨ .
  ```

  Derivation of the convention: extensions of `A` by the vector group with sheaf
  of sections `𝓔` are classified by `𝓔 ⊗ R¹f_*O_A`, while linear maps of vector
  groups `V(𝓥) → V(𝓔)` are `Hom(𝓥, 𝓔)`; universality forces
  `𝓥 = (R¹f_*O_A)^∨`, and `Lie(A^∨) ≅ R¹f_*O_A` gives `𝓥 = Lie(A^∨)^∨ = ω_{A^∨}`.
  So among the four candidates listed in the round instructions the correct one
  is `ω_{A^∨}`, which coincides with `(R¹f_*O_A)^∨`, and is **not** `Lie(A^∨)`
  and **not** `ω_A`.
* **Universal property.** `E(A)` is initial among vector extensions of `A`;
  equivalently every vector extension is a pushout of `E(A)` along a unique
  linear map of kernels. The project's formalised form is
  `IsUniversalMessingVectorExtension` (unique homomorphism of total spaces over
  `A`), which is equivalent because a morphism over `A` induces a unique map of
  kernels — proved in round M-CRYS 5D as `existsUnique_kerMap`.
* **Base change.** Formation of `E(A)` commutes with arbitrary base change,
  since `ω_{A^∨}` and `R¹f_*O_A` do.
* **Relation to `H¹_dR`.** `Lie(E(A^∨)) ≅ H¹_dR(A/S)`, equivalently
  `Lie(E(A)) ≅ H¹_dR(A^∨/S)`; dualising the Lie sequence of `E(A)` gives
  `0 → ω_A → Lie(E(A))^∨ → Lie(A^∨) → 0`, the Hodge sequence.

## 2. The smallest theorem actually needed — no blind fppf `Ext¹`

No fppf `Ext¹` machinery was built. What Vasiu needs is one existence statement
producing an actual object; it is

```lean
def AbelianSchemeUniversalVectorExtensionExists (A : AbelianSchemeCore (Spec R))
    (D : DualAbelianSchemeDatum A) : Prop :=
  ∃ X : MessingVectorExtension A.toCommGroupSchemeOver,
    IsUniversalMessingVectorExtension X ∧ HasCanonicalVectorKernel D X
```

It is sharp in all three senses demanded by the round:

* it cannot return an arbitrary **extension**: the output is a
  `MessingVectorExtension`, i.e. fppf-exact with a finite locally free kernel and
  no class parameter `Vec`;
* it cannot return an arbitrary **kernel**: `HasCanonicalVectorKernel D X`
  requires `Lie(ker X) ≃ₗ ω_{A^∨}`;
* it cannot return an arbitrary **Lie module**: the carrier is *computed* from
  the produced object as `Lie(E)^∨`, never supplied.

Machine-checked guards enforce the last two (the existence statement must mention
both `DualAbelianSchemeDatum` and `HasCanonicalVectorKernel`).

## 3. Canonical vector kernel; duality not hidden

`Va3.Lie.omegaTangent R G := Module.Dual R (LieTangent R G)` is the intrinsic
`ω_G`; the canonical kernel module is
`canonicalVectorKernelModule D = omegaTangent R D.dual`.

The dual abelian scheme is its **own** boundary, `DualAbelianSchemeDatum` /
`DualAbelianSchemeExists`, and the guard module checks it is visible in the type
of the existence statement (duality may not migrate inside it).

Honest limitation, stated in the Lean docstring as well: the *characterising*
property of `A^∨` — representability of `Pic⁰_{A/S}`, equivalently the Poincaré
bundle — is not expressible in the pinned Mathlib (no relative Picard functor, no
line bundles relative to a base, no quasi-coherent machinery for schemes to state
it with). The datum therefore records only what is expressible: an actual abelian
scheme over the same base plus `dim A^∨ = dim A` (as an equality of the ranks of
the intrinsic Lie modules). It is consumed only through `ω_{A^∨}`.

## 4. The `R¹f_*O_A` route — Mathlib audit

Audit of the pinned Mathlib (`Mathlib/AlgebraicGeometry`):

* `Mathlib/AlgebraicGeometry/Modules/` contains only `Presheaf.lean`,
  `Sheaf.lean`, `Tilde.lean`: no quasi-coherent cohomology, no higher direct
  images of modules on schemes, no coherence or base-change theorems.
* There is no sheaf of relative differentials `Ω¹_{X/S}` for schemes (only the
  module-level `Mathlib/RingTheory/Kaehler`), hence no `e^*Ω¹`.
* There is no relative Picard functor and no `Pic⁰`.

Conclusion: the `R¹f_*O_A` construction is unavailable, and no sheaf-cohomology
project was started (as instructed). The canonical module is instead carried by
the classically equal description `Lie(A^∨)^∨`, which the project *can* express
because `Lie` is intrinsic and needs no affineness. The equality of the two
descriptions is a classical identification recorded in the docstring, not a
Lean-level claim.

## 5. Existence of the actual extension

```lean
universalVectorExtension (A) (D) (h) : MessingVectorExtension A.toCommGroupSchemeOver
isUniversal_universalVectorExtension            -- proved
canonicalKernel_universalVectorExtension        -- proved
isVectorGroupLocally_ker_universalVectorExtension -- proved
isFppfCover_proj_universalVectorExtension       -- proved
messingCarrierExists_of_abelianUVE              -- proved (6A boundary ⇒ 5D boundary)
```

`E(A)` is an actual object as soon as the single representability statement of §2
holds; no arbitrary `Vec` was reintroduced, and the fppf exactness of `E(A) → A`
is derived from the produced object rather than assumed alongside it.

## 6. No affineness

There is no `IsAffine` hypothesis anywhere in this round. Three layers of
protection:

* the source itself contains no `IsAffine` (checked textually by
  `scripts/check_abelian_uve.sh`);
* `RequestProject/Audit/AbelianUVEGuards.lean` fails the build if the *type* of
  any of the thirteen round-6A declarations mentions `IsAffine`;
* the same module fails the build if the retracted predicate
  `UniversalVectorExtensionTotalSpaceAffine`, or the affine coordinate-ring
  `Lie`, enters the transitive dependency closure of the round-6A layer.

Both mechanisms were verified to actually fire on a hostile variant of the
existence statement carrying `[IsAffine A.carrier]` and an unconstrained kernel.

## 7. Actual `D_Messing(A)`

```lean
abbrev dMessingAbelianUVE (A) (D) (h) : Type u := dMessing (universalVectorExtension A D h)
```

i.e. `D_Messing(A) = Lie(E(A))^∨`, an actual `R`-module, formed under the single
existence theorem and under nothing else. Independence of presentation is proved
from the already-formalised universal property:

* `dMessingAbelianUVE_unique` — independent of the dual datum and of the proof of
  existence;
* `dMessingAbelianUVE_eq_of_isUniversal` — isomorphic to the carrier of *any*
  universal Messing extension of `A`.

## 8. Base change

Isolated boundary (not folded into existence; a guard checks the separation):

```lean
UniversalVectorExtensionBaseChangeStatement phi A D h D' h' :
  Nonempty (GroupSchemeIsoOver (E(A).baseChange (Spec.map phi)) E(A_{R'}))
```

Derived from it (**proved**), together with the round-5D Lie base-change
statement and finite freeness of `Lie(E(A))`:

```lean
dMessingAbelianUVE_baseChange :
  R' ⊗_R D_Messing(A)  ≃ₗ[R']  D_Messing(A_{R'})
```

This is the compatibility Va3 §5.2.2.1 uses to form `(M_0, φ_0) = (M, Φ_M) ⊗_{R_e} V_0`.

## 9. Comparison with abelian Lie / Hodge data

No de Rham cohomology was built. What is typed — and, given one further isolated
statement, *derived* — is the exact sequence Grothendieck–Messing will use:

```text
0 ⟶ ω_A ⟶ D_Messing(A) ⟶ Lie(A^∨) ⟶ 0 .
```

* `LieOfExtensionExactStatement X` — the isolated statement that `Lie` is exact
  on Messing's sequence `0 → V → E → A → 0` (Messing LNM 264 Ch. I; needs an
  infinitesimal-lifting criterion Mathlib does not have).
* `dualMap_surjective_of_exact`, `exact_dualMap_of_exact` — general, **proved**
  linear algebra: a short exact sequence with projective cokernel dualises to a
  short exact sequence.
* `dual_shortExact_of_lieExact` — **proved**: the dual Lie sequence of a Messing
  extension is short exact.
* `hodgeSequence_of_abelianUVE` — **proved**: with the canonical kernel and
  reflexivity of `Lie(A^∨)`, the displayed Hodge sequence exists, with `ω_A` on
  the left and `Lie(A^∨)` on the right.

After the (still absent) de Rham comparison `M/F¹(R_e)M = H¹_dR(A/V)` this is
precisely Vasiu's `F¹(M) ⊆ M`.

---

## Verdicts

**ACTUAL UNIVERSAL VECTOR EXTENSION E(A): NO** — the object
`universalVectorExtension A D h` is actual and fully typed, with universality,
fppf exactness and the canonical kernel `ω_{A^∨}` all attached, but it is
produced from the single unproved representability statement
`AbelianSchemeUniversalVectorExtensionExists A D`; no unconditional construction
exists in the project.

**ACTUAL D_MESSING(A): NO (conditional, actual given exactly one theorem)** —
`dMessingAbelianUVE A D h = Lie(E(A))^∨` is an actual `R`-module, independent of
all presentations, but conditional on the same single statement.

**SMALLEST REMAINING THEOREM:**

```lean
∀ {R : CommRingCat} (A : VasiuICM.AbelianSchemeCore (Spec R))
    (D : Va3.Dieudonne.Messing.DualAbelianSchemeDatum A),
  ∃ X : Va3.Dieudonne.Messing.MessingVectorExtension A.toCommGroupSchemeOver,
    Va3.Dieudonne.Messing.IsUniversalMessingVectorExtension X ∧
      Va3.Dieudonne.Messing.HasCanonicalVectorKernel D X
```

(that is: `Va3.Dieudonne.Messing.AbelianSchemeUniversalVectorExtensionExists A D`
for every `A` and every dual datum `D` — Mazur–Messing I.1.9.)

STOP.
