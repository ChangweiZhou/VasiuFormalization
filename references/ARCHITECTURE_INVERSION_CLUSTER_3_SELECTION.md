# Architecture-inversion cluster 3 — selection only

Date: 2026-08-08.

**This document selects the next cluster.  It does not implement it.**  No
Lean file is changed by this round of work, and no Moonen endpoint is added.

The two previous inversions are recorded in
`ARCHITECTURE_INVERSION_CLUSTER_1_REPORT.md` and
`ARCHITECTURE_INVERSION_CLUSTER_2_GOOD_LATTICE_REPORT.md`.  The pattern they
established, and the one applied below, is:

> An external predicate is acceptable.  An external predicate whose *argument
> type* does not mention the data of the source definition is a source-type
> defect.  Inversion means making the index type concrete and source-typed,
> even when the predicate itself must stay external.

Cluster 2 did exactly this for §5.8.3: `IsGoodLatticeAt : L → p → Prop` became
`IsReductiveZariskiClosureWithRespectTo : GoodLatticeSourceContext p hp G →
Prop`, and half of "good" (condition (1)) turned into an actual theorem.

---

## 1. The remaining semantic fields of `HodgeCoverTheory`

`RequestProject/Conditional/HodgeCoverTheory.lean` still carries these
caller-selected fields:

```lean
IsHodgeDatum      : (G : Type u) → [Group G] → ShimuraDatum → Prop
IsIsogeny         : {G H : Type u} → [Group G] → [Group H] → (G →* H) → Prop
IsCentralExtension: {G H : Type u} → [Group G] → [Group H] → (G →* H) → Prop
IsIntegralModel   : {G : Type u} → [Group G] → (p : ℕ) → IntegralModel G p → Prop
IsUnramified      : {G : Type u} → [Group G] → (p : ℕ) → IntegralModel G p → Prop
IsLevelCompatible : … HyperspecialLevel G p → HyperspecialLevel H p → Prop
ReflexFieldObject : Type u
ReflexField       : ShimuraDatum → ReflexFieldObject
ReflexComposite   : ReflexFieldObject → ReflexFieldObject → ReflexFieldObject
ToricReflexField  : ShimuraDatum → ReflexFieldObject
```

Each is audited below against the five required questions.

---

## 2. Candidate `IsIsogeny`

1. **What does Vasiu mean?**  Proposition 5.9.5 / §6.5–6.6 and the ledger entry
   `prop:good-cover` (2) speak of a **central isogeny of the derived groups
   `G₁^der → G^der` of connected reductive groups over `ℚ`**: a surjective
   homomorphism of *algebraic groups over `ℚ`* whose (scheme-theoretic) kernel
   is a finite central group scheme.  Over `ℚ` (characteristic `0`) the kernel
   is étale, but it is still a `ℚ`-group scheme with Galois action, and it is
   this kernel — `μ₂`, `μ₄`, `μ₂ × μ₂`, … — that decides the case analysis of
   §6.5–6.6.
2. **Is the current argument type source-faithful?**  No.  `(G →* H)` for
   `[Group G] [Group H]` is a homomorphism of *abstract* groups.  It carries no
   base field, no Galois action, no scheme-theoretic kernel and no derived-group
   structure.  It is not even the `ℚ`-points functor of anything.
3. **Can Mathlib express the intended object?**  No.  Mathlib has affine group
   schemes only in rudimentary form and has no reductive group schemes, no
   derived subgroup scheme, and no isogeny theory.
4. **Would an abstract-group notion lose essential content?**  Yes, decisively.
   `Function.Surjective f ∧ Finite f.ker` on abstract groups (the existing
   `ToyIsIsogeny`) is *not* equivalent to central isogeny of `ℚ`-groups in
   either direction: `G(ℚ) → H(ℚ)` is typically **not** surjective for a
   central isogeny (that is the whole point of the Galois cohomology obstruction
   `H¹(ℚ, ker)`), and conversely a finite-kernel surjection of abstract groups
   says nothing about algebraicity.  Migrating this would install a *false*
   source claim, which is strictly worse than an honest external predicate.
5. **Residual external interface if migrated?**  Everything: the entire notion.

**Verdict: do not migrate.**  This is precisely the case the standing
instruction warns about.

---

## 3. Candidate `IsCentralExtension`

1. **What does Vasiu mean?**  §6.6.5.2 (and the corresponding Moonen §5 step)
   uses a central extension of *reductive groups over `ℚ`*, i.e. a surjection
   of `ℚ`-groups whose kernel is a central `ℚ`-subgroup scheme; it is used to
   move a Hodge-type datum along a `ℚ`-rational central quotient.
2. **Is the current argument type source-faithful?**  No, for the same reason
   as `IsIsogeny`.
3. **Can Mathlib express it?**  No.
4. **Would an abstract-group notion lose essential content?**  Yes — identical
   analysis to §2, including the failure of surjectivity on `ℚ`-points.
5. **Residual external interface?**  Everything.

**Verdict: do not migrate.**

---

## 4. Candidate `IsHodgeDatum`

1. **What does Vasiu mean?**  §2.1–§2.5: a pair `(G,X)` with `G` connected
   reductive over `ℚ` and `X` a `G(ℝ)`-conjugacy class of morphisms
   `h : 𝕊 = Res_{ℂ/ℝ}𝔾_m → G_ℝ` satisfying Deligne's axioms, together (for
   *Hodge type*) with an injective map into a Siegel modular datum
   `(GSp(W,ψ), S)`.
2. **Is the current argument type source-faithful?**  Partially.  `ShimuraDatum`
   is an opaque `Type u`, so `IsHodgeDatum G D` cannot mention `X`, `h`, `𝕊` or
   Deligne's axioms.  Cluster 2 already produced *half* of the Hodge-type
   datum honestly: `SymplecticEmbeddingContext` now carries a genuine
   finite-dimensional rational symplectic space `(W,ψ)` with perfect
   alternating `ψ` and an injective `f : G → GSp(W,ψ)`.  What is missing is the
   **Shimura-domain side** `X` and the axioms on `h`.
3. **Can Mathlib express the intended object?**  Only fragments.  `ℂ`, `ℝ`,
   `Complex.isometryOfOrthonormal`, Hodge structures on a `ℚ`-vector space
   (partially, via `Module.Grading`-style setups) exist, but `𝕊` as a real
   algebraic group, `G(ℝ)`-conjugacy classes of algebraic homomorphisms, and
   Deligne's axioms (weight, Hodge type `{(-1,0),(0,-1)}`, positivity of
   `ad h(i)`) do not.
4. **Would an abstract-group notion lose content?**  Yes: `X` is a conjugacy
   class of *algebraic* homomorphisms; without `G_ℝ` as an algebraic group the
   axioms cannot even be stated.
5. **Residual external interface?**  The whole of Deligne's axioms plus the
   `ℝ`-algebraic structure.  A migration would be a large infrastructure
   project, not an inversion.

**Verdict: not now.**  It is the *most* valuable long-term target, but it is a
build-the-theory task, not a cluster inversion, and it would be premature
before the reflex-field codomain (§7) is concrete, since `E(G,X)` is defined
*from* `X`.

---

## 5. Candidates `IsIntegralModel`, `IsUnramified`, `IsLevelCompatible`

These three form one block; they stand or fall together.

1. **What does Vasiu mean?**  `G_{ℚ_p}` is *unramified* iff it is quasi-split
   and split over an unramified extension of `ℚ_p`, equivalently iff it admits
   a **reductive `ℤ_p`-model `𝒢`**; a *hyperspecial subgroup* is then
   `H = 𝒢(ℤ_p)`; and *level compatibility* along a finite map `G₁ → G` means
   the hyperspecial subgroups correspond under that map (`§1.2`, `§2.11`,
   ledger entries at lines 128–129 and 277 of the streamlined source).
2. **Is the current argument type source-faithful?**  `IntegralModel G p` is an
   opaque `Type u → ℕ → Type u`, so `IsIntegralModel`/`IsUnramified` are
   predicates on an opaque token.  `HyperspecialLevel G p` is likewise opaque.
   Not source-faithful; but note the *defect is the same one* in all three, and
   it is a genuinely missing mathematical theory, not a mis-indexing.
3. **Can Mathlib express it?**  No.  There is no reductive group scheme over
   `ℤ_p` in Mathlib.  (Mathlib's `Algebra.FormallyUnramified` and the
   number-theoretic `IsUnramifiedAt` are unrelated notions and must not be
   reused here; doing so would be a name-driven false claim.)
4. **Would an abstract-group notion lose content?**  Yes.  "`H` is an open
   compact subgroup of `G(ℚ_p)`" is a strictly weaker statement than "`H` is
   hyperspecial"; substituting it silently weakens every theorem downstream.
5. **Residual external interface?**  Essentially all of it.  The most that
   could honestly be done today is to re-index `IsUnramified` by a context
   carrying `(G, p, hp)` rather than by `IntegralModel G p`, which is cosmetic:
   the predicate is already indexed by `G` and `p`.

**Verdict: blocked on missing Mathlib infrastructure.**  Not selectable as a
cluster; recorded in `MATHLIB_GAPS.md` territory.

---

## 6. Candidate cluster `ReflexField / ReflexComposite / ToricReflexField`

1. **What does Vasiu mean?**  §2.6: `E(G,X) ⊂ ℚ̄` is the fixed field of the
   stabiliser in `Gal(ℚ̄/ℚ)` of the class `c(X) ∈ C(ℚ̄)` of the Hodge
   cocharacter `μ_x`; it is a **finite extension of `ℚ` inside a fixed
   algebraic closure**.  §6.5.1.1 c) (also §3.2.6 3)) asserts that the reflex
   field of the constructed cover is the **composite field** of `E(G,X)` and
   `E(Res_{K/ℚ}𝔾_m, h_T)` — the reflex field of the *toric part* variety of
   §2.4.1.
2. **Is the current argument type source-faithful?**  **No, and this is a pure
   indexing defect rather than a missing-theory defect.**  `ReflexFieldObject`
   is an opaque `Type u` and `ReflexComposite` is an arbitrary binary operation
   on it.  Consequently
   ```lean
   reflexFieldCompatibility :
     T.ReflexField CoverDatum =
       T.ReflexComposite (T.ReflexField A.Datum) (T.ToricReflexField CoverDatum)
   ```
   is an equality in an arbitrary type between values of arbitrary functions.
   It is satisfiable by `ReflexFieldObject := PUnit`.  Nothing in it says
   "field", "number field", "subfield of `ℚ̄`", or "compositum".
3. **Can Mathlib express the intended object?**  **Yes, for the codomain and
   the operation** — this is the decisive difference from §2–§5.  Verified
   against the pinned Mathlib:
   * a subfield of a fixed algebraic closure is `IntermediateField ℚ ℂ`
     (or `IntermediateField ℚ (AlgebraicClosure ℚ)`);
   * the compositum is the lattice join `⊔` on `IntermediateField ℚ ℂ`;
   * `IntermediateField.finiteDimensional_sup` gives
     `[FiniteDimensional ℚ E₁] → [FiniteDimensional ℚ E₂] →
      FiniteDimensional ℚ ↥(E₁ ⊔ E₂)`, i.e. the compositum of two number fields
     is a number field;
   * `sup_comm`, `sup_assoc`, `le_sup_left/right` give the algebraic laws that
     Vasiu's compatibility statement tacitly uses.
   What Mathlib cannot supply is the *value* `E(G,X)` for a given datum, since
   that needs `X` (blocked on §4).
4. **Would replacing a group-scheme notion by an abstract notion lose essential
   content?**  **No — because no group-scheme notion is being replaced.**  The
   reflex field is an object of ordinary field theory.  The Galois-theoretic
   *definition* of the particular subfield stays external; only the type it
   lives in and the operation combining two of them become concrete.  This is
   exactly the cluster-2 shape: index type concretised, one genuinely external
   ingredient retained.
5. **Residual external interface after migration?**  Exactly two things:
   ```text
   ReflexField      : ShimuraDatum → ReflexNumberField     -- the value, needs X
   ToricReflexField : ShimuraDatum → ReflexNumberField     -- the value, needs X
   ```
   where `ReflexNumberField` is *concrete*, e.g.

   ```lean
   structure ReflexNumberField where
     field : IntermediateField ℚ ℂ
     finite : FiniteDimensional ℚ field
   ```

   and `ReflexComposite` is **no longer a field of the theory at all**: it
   becomes the definition `E₁ ⊔ E₂` with `finite` supplied by
   `IntermediateField.finiteDimensional_sup`.

### 6.1 What becomes provable

Once inverted, the following stop being assumptions and become theorems (this
is the criterion cluster 2 was judged by — the inversion must *buy* real
statements, not just retype them):

* `ReflexComposite` is commutative, associative and idempotent, and the
  composite of two reflex number fields is again a number field;
* `E(A.Datum) ≤ E(CoverDatum)` and `ToricReflexField CoverDatum ≤
  E(CoverDatum)` follow from `reflexFieldCompatibility` by `le_sup_left/right`
  — i.e. the cover's reflex field genuinely *contains* the adjoint datum's;
* `[E(CoverDatum) : ℚ] ≤ [E(A.Datum) : ℚ] · [ToricReflexField CoverDatum : ℚ]`;
* the compatibility field can no longer be satisfied by a `PUnit` codomain, so
  a trivial-model certificate must now exhibit actual number fields.

### 6.2 Cost and risk

Low.  The change is confined to `HodgeCoverTheory` plus the trivial-model and
toy-model certificates, which must supply `⊥ : IntermediateField ℚ ℂ` (with
`FiniteDimensional ℚ ⊥`) instead of `PUnit.unit`.  The universe of
`ReflexFieldObject` disappears (it becomes a fixed `Type`), which slightly
simplifies the structure.  There is no risk of installing a false source
claim, because no predicate is being given a wrong definition — a field
*value* remains external.

---

## 7. Selection

```text
CLUSTER 3 = ReflexField / ReflexComposite / ToricReflexField
```

Rationale, in the order of the five questions:

* it is the only remaining candidate whose intended object is **expressible in
  the pinned Mathlib** (`IntermediateField ℚ ℂ` and its lattice join);
* it is the only remaining candidate where the defect is **mis-typing rather
  than missing theory**, so an inversion actually closes it;
* it **replaces no group-scheme notion by an abstract-group notion**, and so
  cannot install a false source claim — unlike `IsIsogeny` and
  `IsCentralExtension`, which are explicitly excluded;
* it converts an assumption that is satisfiable by `PUnit` into an equality of
  genuine number fields, and yields several real theorems (§6.1);
* the residual external interface is small, precisely statable, and honestly
  attributable to the one thing that is still missing (`X`, hence §4).

Explicitly **not** selected, with reasons:

| candidate | reason |
| --- | --- |
| `IsIsogeny` | group-scheme notion; abstract-group proxy is false in both directions |
| `IsCentralExtension` | same |
| `IsHodgeDatum` | needs `𝕊`, `G_ℝ`-conjugacy classes and Deligne's axioms; a theory-building task, and a prerequisite of the reflex-field *value*, not of its type |
| `IsIntegralModel` | needs reductive `ℤ_p`-group schemes |
| `IsUnramified` | same; Mathlib's similarly named notions are unrelated and must not be reused |
| `IsLevelCompatible` | same; "open compact" is strictly weaker than "hyperspecial" |

---

## 8. Status

```text
SOURCE_TYPED_BLUEPRINT
```

unchanged.  Nothing in this document strengthens the Target-M status: the
Moonen layer remains a blueprint, no Shimura-theoretic instance has been
constructed, and cluster 3 is **selected but not implemented**.
