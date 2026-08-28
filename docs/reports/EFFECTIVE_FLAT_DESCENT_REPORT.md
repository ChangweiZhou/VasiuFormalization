# Round M-CRYS 6Q — effective flat descent: what was proved, and what the round asked for

This report is deliberately blunt about scope.  Round 6Q asked for the complete
fpqc-descent construction of the general contracted product `E ×^K V`, in twelve
sections, ending in an actual `ContractedProductQuotient` and an actual
`VectorExtensionByGroup A V` with no quotient-effectivity and no 02VM
hypothesis.  **That acceptance criterion is not met.**  What was done instead is
the one step on which every later section of the brief rests, and which no
previous round had: *effectivity of descent itself*, proved from scratch.

---

## 1. Audit: what the pinned library actually has

The round's §§4–5 instruct: "audit and reuse the existing faithfully-flat
machinery".  The audit result is short.

| ingredient | pinned Mathlib | this project (before 6Q) |
| --- | --- | --- |
| faithfully flat **descent of properties** of ring maps (injective/surjective/bijective) | `RingHom.FaithfullyFlat.codescendsAlong_*` | — |
| fpqc **descent of properties** of morphisms of schemes (universally closed/open/injective, isomorphisms, open immersions) | `AlgebraicGeometry.descendsAlong_*` in `Morphisms/FlatDescent.lean` | — |
| the **Amitsur equalizer** `R → S ⇉ S ⊗_R S` for a faithfully flat `R → S` | absent | `VasiuICM.FaithfullyFlatAmitsur` (descent of *morphisms*) |
| **comonadicity** of extension of scalars along a faithfully flat map | `comonadicExtendScalars` | — |
| **effective** descent of modules (the descended module itself) | **absent** — the module docstring of `Mathlib/Algebra/Category/ModuleCat/Descent.lean` records it as a `TODO` | absent |
| effective descent of algebras / affine schemes | **absent** | absent |
| descent of **affineness** along an fpqc cover (Stacks 0246) | **absent** | absent |
| relative `Spec` of a quasi-coherent algebra | **absent** | absent |

So the entire geometric programme of §§1–12 sits on top of a hole: *nothing in
scope produced a descended object at all*.  §1 (affineness of `E → A`) is not a
cheap prerequisite either — the classical proof that a torsor under an affine
group scheme is an affine morphism is descent of affineness along an fpqc cover,
i.e. Stacks 0246, which itself needs effective descent of quasi-coherent
algebras.  There is no shortcut around effectivity.

## 2. What was proved this round

### `RequestProject/Verified/FlatModuleDescent.lean`

*Effective flat descent for modules.*  For a ring map `R → S` a **descent
datum** on an `S`-module `N` is an `S`-linear coaction

```text
γ : N →ₗ[S] S ⊗[R] N
```

(the `S`-action on the left tensor factor) satisfying the counit law
`ε ∘ γ = id`, `ε (s ⊗ₜ n) = s • n`, and the cocycle law
`(id_S ⊗ γ) ∘ γ = (id_S ⊗ η) ∘ γ`, `η n = 1 ⊗ₜ n`.  This is a coalgebra for the
comonad `S ⊗[R] −`, i.e. the module-theoretic fpqc descent datum along
`Spec S → Spec R`.

* `VasiuICM.FlatDescent.DescentDatum.desc` — the descended `R`-module, the
  **actual equalizer** `{n : N | γ n = 1 ⊗ₜ n}` (a `Submodule R N`), not an
  abstract object produced by an equivalence of categories.
* `VasiuICM.FlatDescent.DescentDatum.equiv` — **the theorem**: if `S` is flat
  over `R`, the canonical `S`-linear map

  ```text
  S ⊗[R] desc → N ,   s ⊗ₜ m ↦ s • m
  ```

  is an isomorphism.  Every descent datum is therefore effective.

  The proof is short and does not use faithful flatness.  Flatness identifies
  `S ⊗[R] desc` with the kernel of `id_S ⊗ (γ − η)` inside `S ⊗[R] N`; the
  cocycle law says exactly that `γ n` lies in that kernel, so `γ` corestricts to
  a map `γ̃ : N → S ⊗[R] desc`; the counit law gives `compare ∘ γ̃ = id`, and
  `S`-linearity of `γ` gives `γ̃ ∘ compare = id` on pure tensors.  (Faithful
  flatness is what makes the descent *functor* fully faithful — a separate
  statement, not needed for effectivity.  This is the Beck picture: preservation
  of the equalizer is flatness; reflection of isomorphisms is faithful
  flatness.)

* `VasiuICM.FlatDescent.cofree` — the cofree datum on `S ⊗[R] M`; the
  non-vacuity witness.

*Effective flat descent for commutative algebras.*  If `C` is a commutative
`S`-algebra and the coaction is an `S`-algebra homomorphism
`γ : C →ₐ[S] S ⊗[R] C`, then

* `AlgebraDescentDatum.descAlg` — the equalizer is an **`R`-subalgebra** of `C`
  (immediate from multiplicativity of `γ`), and
* `AlgebraDescentDatum.algEquiv` — `S ⊗[R] descAlg ≃ₐ[S] C`.

*Functoriality.*  `IsDescentHom`, `descAlgHom` and `descAlgHom_naturality`: a
morphism of descent data descends to an `R`-algebra homomorphism whose base
change is the given one.

### `RequestProject/Crystalline/AffineEffectiveDescent.lean`

The scheme-level payoff, over an **affine** base:

* `AlgebraDescentDatum.descendedScheme` — the actual scheme `Spec (descAlg)`;
* `AlgebraDescentDatum.descendedHom` with instance
  `descendedHom_isAffineHom` — an actual affine morphism to `Spec R`;
* `AlgebraDescentDatum.baseChangeIso` — the **actual base-change isomorphism**
  `Spec S ×_{Spec R} Spec (descAlg) ≅ Spec C`, not an existential;
* `AlgebraDescentDatum.baseChangeIso_inv_fst` — that isomorphism is an
  isomorphism *over* `Spec S`.

### `RequestProject/Audit/FlatDescentEffectivityGuards.lean`

Hostile guards, in the spirit of §13.  The build fails if any round declaration
disappears; if the *type* or the project-internal dependency closure of any of
them acquires vector-extension / contracted-product / abelian-scheme
vocabulary (so the theorem cannot degenerate into a restatement of the
geometric problem); if effectivity acquires a `Module.FaithfullyFlat`
hypothesis; if the descended module stops being the actual `LinearMap.ker`
equalizer; if effectivity is weakened from an isomorphism to an existential; if
the geometric corollary stops going through the algebra theorem or stops
producing an actual `Scheme`; if the cofree non-vacuity witnesses disappear; or
if any declaration acquires a nonstandard axiom.

Every declaration of the round uses only `propext`, `Classical.choice`,
`Quot.sound`.  There is no `sorry`, `admit`, `axiom`, `unsafe`,
`native_decide` or `@[implemented_by]` in the new material, and
`RequestProject/MinimalCore.lean` was not touched.

## 3. What was *not* done, honestly

Sections 1, 2, 3, 6, 7, 8, 9, 10, 11 and 12 of the round brief are **not**
delivered.  The blocking gaps, in dependency order:

1. **Effective affine descent over a non-affine base.**  §2 gives the affine-base
   case.  The general statement (a base scheme `X`, an affine flat surjective
   cover `c : U → X`, a descent datum on an affine `U`-scheme) additionally
   requires gluing the local descended affine schemes over an affine open cover
   of `X`, using morphism descent and its uniqueness to build the transition
   isomorphisms and their cocycle.  The pinned Mathlib has `Scheme.GlueData` and
   `AlgebraicGeometry.RelativeGluing`, so this is a finite amount of work, but it
   is not a corollary of anything proved here.
2. **Descent of affineness (Stacks 0246), hence §1** (`IsAffineHom X.proj.left`
   for a vector extension).  Mathlib's `DescendsAlong` library does *not* contain
   `IsAffineHom`, and the classical proof runs through effective descent of
   quasi-coherent algebras plus relative `Spec`, neither of which exists in the
   pinned library.  Without §1 the principal cover `E → A` of the whole
   construction is not known to be affine, so even the affine-base machinery of
   §2 above cannot be applied chart by chart.
3. Consequently §§2–3 (the canonical descent datum on the *pushed-out* local
   extension and its cocycle law), §§6–7 (the descended `Q` and its group
   structure), §8 (flatness and local finite presentation of `Q → A` by descent
   along the target cover), §§9–10 (the global quotient map and the torsor
   comparison) and §§11–12 (`D.Inputs` and the unconditional
   `contractedProductQuotients`) remain untouched.  The old conditional wrappers
   are unchanged and still ask their callers for `ContractedProductQuotients A`.

Nothing in this round weakens or restates any existing statement, and nothing
new was introduced as a hypothesis: the two new modules are unconditional
theorems.

## 4. Independent library gaps, unchanged

* `Va3.Dieudonne.Messing.FinitePresentationFaithfullyFlatTowerDescent` (Stacks
  02VM's algebraic layer) — untouched, and, as the round instructs, it is **not**
  in the dependency cone of anything proved here.
* `LocallyOfFinitePresentationIsFppfLocalOnSource` — likewise absent from the new
  cone.
* Relative `Spec` of a quasi-coherent algebra; descent of quasi-coherent sheaves
  in the sheaf-theoretic form; descent of affineness.
