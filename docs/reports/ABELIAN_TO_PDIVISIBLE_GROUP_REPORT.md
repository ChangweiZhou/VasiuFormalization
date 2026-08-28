# M-CRYS 2 — Abelian scheme → actual `p`-divisible group

**Final required statement (see §9 below):**

> arbitrary `AbelianSchemeCore` → actual `PDivisibleGroup`: **NO** — one classical
> theorem remains, namely *multiplication by `p` on an abelian scheme is flat and
> locally quasi-finite* (the isogeny theorem), typed on the actual morphism
> `A.mulByN p : A.carrier ⟶ A.carrier`.

Everything else in the bridge is now an actual construction or an actual proof.
No axiom, `sorry`, `native_decide`, `unsafe` or `@[implemented_by]` is used
anywhere; all new declarations depend only on `propext`, `Classical.choice`,
`Quot.sound`.

---

## 1. Source and standard theorem audit

Va3 §5.2.2 uses "the `p`-divisible group `A[p^∞]` of the abelian scheme `A`".
The classical inputs behind that phrase, in the exact shape needed here, are:

| classical statement | status in this project |
|---|---|
| `[n] : A ⟶ A` is proper | **proved** (`isProper_mulByN`) |
| `[n] : A ⟶ A` is locally of finite presentation | **proved** (`locallyOfFinitePresentation_mulByN`, via Stacks 01TS proved here) |
| proper + locally quasi-finite ⇒ finite | **Mathlib** (`IsFinite.of_isProper_of_locallyQuasiFinite`, Zariski's main theorem) |
| `A[n] ⟶ S` is the base change of `[n]` along `e` | **proved by construction** (the torsion scheme *is* the fibre product) |
| finiteness/flatness/finite presentation are stable under base change | **Mathlib** instances |
| `ker([p^n] on A[p^{n+1}]) = A[p^n]` | **proved** as an actual isomorphism of the actual schemes (`torsionTorsionIso`) |
| `[n]` is flat and locally quasi-finite (an isogeny) | **not available** — the single remaining boundary |

A Mathlib audit of the pinned version confirms: there is no theory of abelian
schemes, no fibrewise criterion of flatness, no "miracle flatness", and no
statement that the kernel of `[n]` on an abelian variety is finite.  Those are
precisely the ingredients of the last line.

## 2. Decomposition of finite local freeness

The old broad statement

```lean
AbelianSchemeTorsionFiniteFlatTheorem A p :
  p.Prime → ∀ n, IsFiniteLocallyFreeMorphism (A.torsion (p ^ n)).hom
```

is **no longer a boundary**.  It is decomposed as follows
(`RequestProject/Crystalline/AbelianIsogeny.lean`):

* `VasiuICM.locallyOfFinitePresentation_of_comp` — Stacks 01TS at the level of
  schemes (`f ≫ g` locally of finite presentation and `g` locally of finite type
  imply `f` locally of finite presentation).  Absent from the pinned Mathlib; it
  is proved here by the standard Zariski-local reduction to
  `RingHom.FinitePresentation.of_comp_finiteType`.
* `AbelianSchemeCore.isProper_mulByN` — `[n]` is proper (`IsProper.of_comp`,
  using that the structure morphism of an abelian scheme is proper hence
  separated).
* `AbelianSchemeCore.locallyOfFinitePresentation_mulByN` — `[n]` is locally of
  finite presentation (previous two items, plus smoothness of `A ⟶ S`).
* `AbelianSchemeCore.isFinite_mulByN_of_locallyQuasiFinite` — `[n]` is **finite**
  as soon as it is locally quasi-finite (Zariski's main theorem in Mathlib).
* `AbelianSchemeCore.isFiniteLocallyFreeMorphism_torsion_of_isogeny` — the actual
  torsion scheme `A[n] ⟶ S` is finite locally free.  This is actual base-change
  mathematics: `A[n] = A ×_{[n], A, e} S` and its structure morphism *is* the
  second projection, i.e. the base change of `[n]` along the identity section.
* `AbelianSchemeCore.torsionFiniteFlat_of_isogeny` — the old broad statement is
  now a theorem, given the sharp input for `[p]` only.

The sharp input is

```lean
def AbelianSchemeCore.IsogenyTheorem (A : AbelianSchemeCore S) (n : ℕ) : Prop :=
  Flat (A.toCommGroupSchemeOver.mulByN n) ∧
    LocallyQuasiFinite (A.toCommGroupSchemeOver.mulByN n)
```

— a statement about the **actual** morphism `[n]`, using Mathlib's own morphism
classes.  It is never assumed: it is an explicit hypothesis of every declaration
that needs it, and it is **proved** for the trivial abelian scheme
(`Examples.trivialAbelianScheme_isogenyTheorem`), so it is not vacuous.  It is
needed only for `n = p`: `IsogenyTheorem.pow` propagates it to all powers `p^k`,
because `[p^k]` is the actual `k`-fold composite of `[p]`.

## 3. Barsotti–Tate torsion identity

`RequestProject/Crystalline/TorsionOfTorsion.lean` constructs, for `m ∣ m'`, the
actual morphism

```lean
CommGroupSchemeOver.torsionTorsionHom : G[m] ⟶ (G[m'])[m]
```

from the universal property of the actual fibre products, and proves that it is
an isomorphism (`torsionTorsionIso`), with explicit inverse
`torsionTorsionInv`.  In the Barsotti–Tate case this is

```lean
AbelianSchemeCore.pTorsionIso : A[p^n] ≅ (A[p^(n+1)])[p^n].
```

No abstract exactness predicate is used: this is an equality-of-subobjects
statement about the actually constructed schemes.

The two group-theoretic facts it rests on are proved in
`RequestProject/Crystalline/TorsionHom.lean`, again without new assumptions:

* the actual inclusion `G[n] ⟶ G` is a **homomorphism of group schemes**
  (`isMonHom_torsionInclOver`), via the new Yoneda criterion
  `isMonHom_of_kernel_representableBy` for representable kernels;
* consequently `[k]` on `G[n]` is the restriction of `[k]` on `G`
  (`torsion_mulByN_comp_torsionIncl`), the identity section of `G[n]` is that of
  `G` (`torsion_one_comp_torsionIncl`), the inclusion is a monomorphism
  (`mono_torsionIncl`, the identity section being a split mono), and therefore
  `n` kills `G[n]` **as a group scheme**: `torsion_mulByN_self`, which is exactly
  the `killed_by` field of `PDivisibleGroup`.

## 4. Transition compatibility

`torsionTorsionIso_hom_comp_incl` (and its `p`-power form
`pTorsionIso_hom_comp_incl`) says

```text
(A[p^n] ≅ A[p^{n+1}][p^n]) ≫ (inclusion A[p^{n+1}][p^n] ⟶ A[p^{n+1}])
  = the actual transition A[p^n] ⟶ A[p^{n+1}],
```

which is literally the field `PDivisibleGroup.torsionIso_comp_incl`.

## 5. Surjectivity / fppf exactness

The `PDivisibleGroup` carrier of this project expresses exactness by the actual
isomorphisms `G_n ≅ G_{n+1}[p^n]` (§3–§4), so **no fppf surjectivity statement is
required** and none was introduced.  In particular no predicate `IsPDivisible`
exists anywhere in the project.  Should a later round need epimorphy of `[p]` in
the fppf topology, it will have to be isolated then; it is not a hidden
assumption now.

## 6. Main target

```lean
def AbelianSchemeCore.pDivisibleGroup_of_isogeny
    (A : AbelianSchemeCore S) (p : ℕ) (h : A.IsogenyTheorem p) : PDivisibleGroup S p
```

with

| field | filled by |
|---|---|
| `stage n` | `A.torsionStage p n` = the actual `A[p^n]` |
| `finiteLocallyFree` | `isFiniteLocallyFreeMorphism_torsion_of_isogeny (h.pow n)` |
| `transition` | `A.torsionTransition p n` |
| `transition_hom`, `transition_isClosedImmersion` | proved in `PDivisibleTower` |
| `killed_by` | `torsion_mulByN_self` |
| `torsionIso` | `pTorsionIso` |
| `torsionIso_comp_incl` | `pTorsionIso_hom_comp_incl` |

`pDivisibleGroup_of_isogeny_toTorsionTowerData` records that the underlying tower
is *definitionally* the actual `pDivisibleTorsionTower`.

Two remarks:

* **primality of `p` is not used** anywhere in the construction, so it is not a
  hypothesis (the requested `hp : p.Prime` argument would be dead weight);
* the construction is unconditional apart from `h`, and `h` is proved for the
  trivial abelian scheme, giving the actual object
  `Examples.trivialAbelianSchemePDivisibleGroup`.

## 7. Base change

`RequestProject/Crystalline/TorsionBaseChange.lean`:

* `CommGroupSchemeOver.torsionBaseChangeIso : (G ×_S T)[n] ≅ G[n] ×_S T`, an
  actual isomorphism of actual schemes whose forward map is the canonical
  comparison morphism `torsionBaseChange` already present in the project (so
  `isIso_torsionBaseChangeLift`);
* `torsionBaseChangeIso_comp_transition`: the isomorphism commutes with the
  actual transitions `G[m] ⟶ G[m']`, i.e. it is an isomorphism of towers.

`RequestProject/Crystalline/AbelianBaseChange.lean`:

* `CommGroupSchemeOver.isPullback_mulByN_baseChange`: the square

  ```text
  A ×_S T --[n]--> A ×_S T
     |                 |
     A    --[n]-->     A
  ```

  is an actual pullback square, whence `flat_mulByN_baseChange` and
  `locallyQuasiFinite_mulByN_baseChange`;
* `AbelianSchemeCore.baseChange`: `A ×_S T` is an actual abelian scheme over `T`
  (smoothness and properness from Mathlib's base-change stability; connectedness
  of the geometric fibres transported along the actual isomorphism
  `(A ×_S T) ×_T Spec K ≅ A ×_S Spec K`);
* `IsogenyTheorem.baseChange`: the single classical input base changes;
* `pDivisibleGroup_baseChange` and `pDivisibleGroup_baseChange_stageIso`:
  `(A ×_S T)[p^∞]` exists and its `n`-th stage is actually isomorphic to the base
  change `A[p^n] ×_S T` of the `n`-th stage of `A[p^∞]`.

This is the form of §5.3–§5.4 compatibility supported by the current
`PDivisibleGroup` API (stagewise, compatible with transitions); no morphism type
between `PDivisibleGroup`s exists yet in the API, so the statement is given stage
by stage.

## 8. Status / guards

`RequestProject/Audit/AbelianToPDivisibleGuards.lean` (new) fails the build if

1. any load-bearing declaration of the bridge disappears;
2. the constructed `p`-divisible group stops using the actual torsion stages, the
   actual transitions, the actual Barsotti–Tate isomorphism, the actual
   `killed_by` theorem or the actual finite-local-freeness theorem — checked on
   the *transitive* closure of the definition inside the project namespace, so it
   cannot regress to arbitrary supplied stage data;
3. the bridge ever depends again on `AbelianSchemeTorsionFiniteFlatTheorem`
   (the broad finite-flat predicate);
4. `IsogenyTheorem` stops being stated with `AlgebraicGeometry.Flat`,
   `AlgebraicGeometry.LocallyQuasiFinite` and the actual `mulByN`;
5. finiteness stops being derived from Mathlib's Zariski main theorem;
6. any of them acquires a nonstandard axiom.

The earlier `CrystallineFoundationGuards` still passes unchanged.  Only focused
module builds were run (the eleven modules of the two rounds); no global audit.

## 9. Report — required final statement

**arbitrary `AbelianSchemeCore` → actual `PDivisibleGroup`: NO.**

Exactly one classical theorem remains, on the actual `A`/`[p]` data:

```lean
theorem mulByP_flat_and_locallyQuasiFinite
    {S : Scheme.{u}} (A : VasiuICM.AbelianSchemeCore S) (p : ℕ) :
    AlgebraicGeometry.Flat (A.toCommGroupSchemeOver.mulByN p) ∧
      AlgebraicGeometry.LocallyQuasiFinite (A.toCommGroupSchemeOver.mulByN p)
```

i.e. `VasiuICM.AbelianSchemeCore.IsogenyTheorem A p`: *multiplication by `p` on an
abelian scheme is flat with quasi-finite fibres* (equivalently, given the
properness proved here, `[p]` is finite locally free — an isogeny).  Given this
single input, `AbelianSchemeCore.pDivisibleGroup_of_isogeny` produces the actual
`PDivisibleGroup S p`, and it also base changes.

Not started, as instructed: Witt vectors, Dieudonné theory, crystalline
cohomology, Grothendieck–Messing.
