# Architecture inversion, cluster 2: “good lattice with respect to `f`”

Scope: repair the *semantic type* of the good-lattice notion in the Hodge-cover
blueprint so that it can state Vasiu's actual definition.  This round does
**not** attempt to prove the reductive-Zariski-closure condition, and it does
not add any new Moonen mathematical endpoint.

---

## 1. Exact source text

Vasiu, *Integral canonical models of Shimura varieties of preabelian type*
(`arXiv:math/0307098v1`), §5.8.3, Definition:

> Let `f : (G,X) ↪ (GSp(W,ψ),S)` be an injective map and let `p` be a prime
> such that `G` is unramified over `ℚ_p`.  A `ℤ_(p)`-lattice `L` of `W` is
> called **good with respect to `f`** if `ψ` induces a perfect form
> `ψ : L ⊗ L → ℤ_(p)` and if the Zariski closure of `G` in `GSp(L,ψ)` is a
> reductive group over `ℤ_(p)`.

§5.8.1 defines a **different** notion, *good (very good) embedding with respect
to `p`*: a property of the injective map `f` and the prime `p` alone (the
hypotheses of §5.1, resp. §5.7.1, hold), mentioning **no lattice**.  §5.8.4 and
§5.8.6 relate the two (a good lattice for almost all `p`, and goodness of the
embedding for `p` large), but they are not the same notion.  Both are preserved
here and kept distinct.

---

## 2. Old type and why it was insufficient

The blueprint field was

```lean
IsGoodLatticeAt : {M : Type u} → [AddCommGroup M] → Submodule ℤ M → ℕ → Prop
```

together with a companion `IsGoodEmbeddingAt`.  Four independent defects:

1. **Missing arguments.**  Goodness in §5.8.3 depends on `f`, on `G`, on `ψ`
   and on `L`.  The old predicate saw only `L` and `p`.  It was therefore
   incapable of *stating* the definition, not merely uninstantiated.
2. **Caller-selected meaning.**  Because the field was an arbitrary predicate
   of `(L, p)` supplied by the model, the meaning of “good” was chosen by the
   caller.  Any model could interpret it as anything (including `True`), and
   the blueprint could not detect that.
3. **Wrong base ring.**  Vasiu's `L` is a `ℤ_(p)`-lattice of the `ℚ`-vector
   space `W`.  A `Submodule ℤ M` for an unrelated `M` is not that.
4. **Conflation with §5.8.1.**  `IsGoodLatticeAt` and `IsGoodEmbeddingAt` were
   two caller-selected predicates with no recorded relation to the two distinct
   source notions.

---

## 3. New types

New module `RequestProject/Concrete/GoodLattice.lean` (with
`RequestProject/Concrete/LocalizedIntegers.lean` and
`RequestProject/Concrete/SymplecticSimilitude.lean`):

```lean
structure SymplecticSpaceContext (p : ℕ) (hp : p.Prime) where
  W : Type u
  [addCommGroupW : AddCommGroup W]
  [moduleQW : Module ℚ W]
  [finiteDimensionalQW : FiniteDimensional ℚ W]
  [moduleZpW : Module (IntLocalizedAt p hp) W]
  [towerW : IsScalarTower (IntLocalizedAt p hp) ℚ W]
  psi : LinearMap.BilinForm ℚ W
  psi_perfectAlternating : IsPerfectAlternating psi

structure SymplecticSpaceContext.IsLattice (S) (L : Submodule (IntLocalizedAt p hp) S.W) : Prop where
  fg : L.FG
  spans : Submodule.span ℚ (L : Set S.W) = ⊤

def SymplecticSpaceContext.InducesPerfectFormOn (S) (L) : Prop :=
  ∃ psiL : LinearMap.BilinForm (IntLocalizedAt p hp) L,
    IsPerfectAlternating psiL ∧
      ∀ x y : L, algebraMap (IntLocalizedAt p hp) ℚ (psiL x y) = S.psi x y

structure SymplecticEmbeddingContext (p : ℕ) (hp : p.Prime) (G : Type u) [Group G] where
  space : SymplecticSpaceContext.{u} p hp
  f : G →* similitudeGroup space.psi
  f_injective : Function.Injective f

structure GoodLatticeSourceContext (p : ℕ) (hp : p.Prime) (G : Type u) [Group G] where
  embedding : SymplecticEmbeddingContext.{u} p hp G
  lattice : Submodule (IntLocalizedAt p hp) embedding.space.W
  lattice_isLattice : embedding.space.IsLattice lattice
```

and in `RequestProject/Conditional/HodgeCoverTheory.lean`:

```lean
def HodgeCoverTheory.IsGoodLatticeWithRespectTo (T : HodgeCoverTheory.{u})
    {p : ℕ} {hp : p.Prime} {G : Type u} [Group G]
    (ctx : GoodLatticeSourceContext p hp G) : Prop :=
  ctx.InducesPerfectFormOnLattice ∧ T.IsReductiveZariskiClosureWithRespectTo ctx
```

where the only remaining blueprint field is

```lean
IsReductiveZariskiClosureWithRespectTo :
  {G : Type u} → [Group G] → {p : ℕ} → {hp : p.Prime} →
  GoodLatticeSourceContext p hp G → Prop
```

indexed by the whole context — hence by `G`, `f`, `ψ`, `L` and `p` — and

```lean
IsGoodEmbeddingWithRespectTo :
  {G : Type u} → [Group G] → {p : ℕ} → {hp : p.Prime} →
  SymplecticEmbeddingContext p hp G → Prop
```

for the lattice-free §5.8.1 notion.

The decisive change is that the **meaning of “good lattice” is no longer chosen
by the caller**: condition (1) is fixed, mathematical and proved-about;
only condition (2), the genuinely unavailable group-scheme statement, is
external, and even that is now tied to the actual construction data.

---

## 4. What is now concrete

* `ℤ_(p)` is the actual localization of `ℤ` at the prime ideal `(p)`:
  `IntLocalizedAt p hp := Localization (intPrimeCompl p hp)`, with the injective
  structure map to `ℚ` (`intLocalizedAt_algebraMap_injective`).
* `GSp(W,ψ)` is the actual group of symplectic similitudes,
  `similitudeGroup psi : Subgroup (W ≃ₗ[ℚ] W)`, defined from
  `IsSimilitudeWithFactor psi g c ↔ ∀ x y, psi (g x) (g y) = c • psi x y`.
* `f` is an actual injective group homomorphism `G →* similitudeGroup psi`.
* `L` is an actual finitely generated `ℤ_(p)`-submodule of `W` spanning `W`
  over `ℚ`.
* Condition (1) of §5.8.3 is an actual mathematical statement built on the
  globally defined `VasiuICM.IsPerfectAlternating` (the cluster-1 repair), and
  it is *proved* stable under the Segre/direct-sum construction:
  `SymplecticSpaceContext.InducesPerfectFormOn.prod` and
  `InducesPerfectFormOnLattice.segre`.
* The Segre assembly of two embeddings into `GSp(W₁ ⊕ W₂, ψ₁ ⊕ ψ₂)` is an
  actual construction (`SymplecticEmbeddingContext.segre`), conditional on the
  explicit hypothesis `SegreCompatible` that the two similitude characters
  agree pointwise along `P ≃* G₁ × G₂`.
* Consequently `HodgeCoverTheory.isGoodLatticeWithRespectTo_segre` proves half
  of the Segre stability outright and reduces the other half to the single
  blueprint field `reductiveZariskiClosure_segre`.

---

## 5. What remains external

* **Condition (2)**: reductivity over `ℤ_(p)` of the Zariski closure of `G`
  inside `GSp(L,ψ)`.  This needs affine group schemes over `ℤ_(p)`, their
  Zariski closures, and reductivity of a group scheme over a base — none of
  which the present library expresses.  It remains the predicate
  `IsReductiveZariskiClosureWithRespectTo`.
* **The Shimura pairs** `(G,X)` and `(GSp(W,ψ),S)`: the context carries only
  the group side `G` and the homomorphism `f`; the hermitian symmetric domains
  are not represented.
* **Unramifiedness of `G` over `ℚ_p`**: not represented.
* **§5.8.1 goodness of the embedding**: `IsGoodEmbeddingWithRespectTo` remains
  an external predicate, but is now indexed by the honest lattice-free context
  `SymplecticEmbeddingContext`, so the §5.8.1/§5.8.3 distinction is visible in
  the types.

---

## 6. Localized `ℤ_(p)` semantics: actual or abstract?

**Actual.**  `IntLocalizedAt p hp` is `Localization (intPrimeCompl p hp)`, the
genuine localization of `ℤ` away from the prime ideal `(p)`, not a placeholder.
The scalar tower `ℤ_(p) → ℚ → W` is an instance field of
`SymplecticSpaceContext`, so “`L` is a `ℤ_(p)`-lattice of the `ℚ`-vector space
`W`” is stated over the correct base ring, and “`ψ` takes `ℤ_(p)`-values on
`L`” is stated via the actual structure map `ℤ_(p) → ℚ`.

No `Submodule ℤ M` is called source-faithful anywhere in this cluster.

---

## 6b. The rational symplectic target is now a genuine symplectic space

Added after the first cluster-2 round (2026-08-08).

The original cluster-2 `SymplecticSpaceContext` required only
`psi_isAlt : ∀ x, psi x x = 0` while calling `(W,ψ)` a symplectic space.  That
is weaker than Vasiu §2.1, which asks for a free module of finite rank together
with a **perfect** alternating form (one inducing an isomorphism `M → M*`).
The zero form on a nonzero space satisfies alternation and is not perfect, so
the old field admitted objects the source excludes.

The context now carries, over the base `ℚ`:

* `[finiteDimensionalQW : FiniteDimensional ℚ W]` — "free of finite rank";
* `psi_perfectAlternating : IsPerfectAlternating psi` — perfect alternating,
  in the global cluster-1 sense.

`psi_isAlt` and `psi_pairing_bijective` are now **theorems** derived from that
field, together with `psi_neg_swap`, `eq_zero_of_forall_psi_eq_zero`,
`eq_zero_of_psi_eq_zero` and `psi_ne_zero_of_nontrivial`.

Consequences checked in Lean:

* the product constructor `SymplecticSpaceContext.prod` produces a genuine
  rational symplectic space: perfectness of `ψ₁ ⊕ ψ₂` is discharged by the
  already verified `IsPerfectAlternating.directSum`, after the bridging lemma
  `directSumBilin_eq_directSumAlternatingForm`;
* `SymplecticEmbeddingContext` — the lattice-free §5.8.1 datum — therefore
  itself describes a finite-dimensional symplectic space *before* any lattice
  is attached;
* `GSp(W,ψ)` in the source sense is the abbreviation
  `VasiuICM.SymplecticSpaceContext.GSp S = similitudeGroup S.psi`; the generic
  `similitudeGroup b` for an arbitrary bilinear form is general algebra and is
  documented as *not* being Vasiu's group;
* condition (1) of §5.8.3 is consistent with the ambient form:
  `InducesPerfectFormOn.eq_zero_of_forall_psi_eq_zero` and
  `InducesPerfectFormOn.ambient_consistent`.  Ambient perfectness is *not*
  added as a hypothesis of the good-lattice condition; it belongs to the
  symplectic-space context;
* the models were repaired rather than weakened: the trivial model keeps
  `W = PUnit` (the zero form on the zero space *is* perfect), and the toy model
  now uses the standard rank-two rational symplectic space `ℚ²` with
  `ψ(x,y) = x₀y₁ − x₁y₀` and the lattice `ℤ_(p)²`, because a one-dimensional
  space cannot carry a perfect alternating form;
* regression: `Moonenv.Fixtures.zeroFormOnRatSquare_not_perfectAlternating` and
  `Moonenv.Fixtures.noSymplecticSpaceContextWithZeroFormOnRatSquare` witness
  that an alternating but degenerate form cannot inhabit the context, and the
  cluster-2 environment guard fails the build if `psi_perfectAlternating` or
  `finiteDimensionalQW` is removed, or if `psi_isAlt` becomes a field again.

Stated precisely:

```text
cluster 2 now models the rational symplectic target with perfect alternating ψ;
the Shimura-domain side X,S, unramifiedness of G/Q_p, and reductive integral
Zariski closure remain external.
```

---

## 7. Status and the toy proxy

Cluster status: **`SOURCE_TYPED_BLUEPRINT`**, not `EXACT_MATCH`.  The type now
carries every datum the source definition mentions, the rational target is a
genuine finite-dimensional symplectic space with a perfect alternating form,
and condition (1) is a real statement — but condition (2) is still an
interface, and the Shimura-datum side of `f : (G,X) ↪ (GSp(W,ψ),S)` is not
formalized.

`ToyIsGoodLatticeAt` (the `p`-saturation proxy) **remains confined to the toy
module**.  It does not appear in `HodgeCoverTheory` or in any blueprint field,
and `p`-saturation is not identified with Vasiu's notion anywhere.  The toy
model instead interprets `IsReductiveZariskiClosureWithRespectTo` by a
separating (nontrivial, non-`True`) predicate on the context, and supplies
witnesses on both sides.

---

## 8. Gate regression

`RequestProject/Audit/GateTests.lean` now contains:

* a failing fixture `ReintroducedGoodLatticeAtField` carrying a
  `Submodule ℤ M → ℕ → Prop` good-lattice field, expected to be rejected;
* a cluster-2 environment guard that fails the build if
  `VasiuICM.HodgeCoverTheory.IsGoodLatticeAt` or `…IsGoodEmbeddingAt` is
  reintroduced, and that requires
  `VasiuICM.HodgeCoverTheory.IsReductiveZariskiClosureWithRespectTo` and
  `…IsGoodEmbeddingWithRespectTo` to be present.

`SEMANTIC_DEFINITION_SOURCE_FIDELITY.md` records, for the good-lattice notion,
that a source-faithful good-lattice predicate **must depend on the
embedding/form/group context**, and that a predicate of `(L, p)` alone is a
source-type defect.

---

## 9. Downstream migration

* `GoodHodgeCoverData` now carries `goodLatticeContext`, `goodLatticeAtP`,
  `goodEmbeddingAtP` in place of the previous eleven carrier/form/lattice
  fields; the perfectness of the induced form is now a *projection theorem*
  (`GoodHodgeCoverData.inducesPerfectFormOnLattice`,
  `lattice_form_perfect`, `symplecticEmbedding_injective`) rather than an
  assumed field.
* `goodHodgeCover_product` builds the Segre context and takes the explicit
  `segreCompatible` hypothesis; the finite-product interfaces and the
  `MoonenGoodHodgeCoverReductionCore` endpoint were threaded accordingly.
* The trivial-model certificate and the nontrivial toy model were both
  re-instantiated against the new fields and still compile.

Full `lake build` is green; no `sorry` outside `RequestProject/Scratch`.
