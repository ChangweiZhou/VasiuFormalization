# Semantic definition — source fidelity table

For each semantic notion currently occurring in the blueprint signature
`VasiuICM.HodgeCoverTheory` (and its satellites), this table records the exact
source location, the mathematical meaning *in the source*, the current Lean
representation, a candidate concrete Lean definition, and a status.

Statuses used:

| status | meaning |
| --- | --- |
| `EXACT_MATCH` | the Lean definition is the source definition, transcribed |
| `FAITHFUL_EQUIVALENT` | the Lean definition is provably equivalent to the source definition in the setting where both apply |
| `TOY_PROXY_ONLY` | the Lean definition is a proxy; it is **not** claimed to agree with the source |
| `SOURCE_NOT_YET_FORMALIZED` | the source definition is available and understood, but formalizing it needs machinery the project does not have |
| `SOURCE_TEXT_UNAVAILABLE` | the primary text defining the notion is not in this repository |

Sources referenced:

* **[Va]** = A. Vasiu, *Integral canonical models of Shimura varieties of
  preabelian type*, arXiv `math/0307098v1` (the file `arXiv-math0307098v1.gz`
  in this repository).
* **[Mo]** = Moonen's §5 (Claims 5.9.2, 5.9.4, 5.9.5).  **The primary text is
  not in this repository**; every notion whose only source is [Mo] is recorded
  as `SOURCE_TEXT_UNAVAILABLE`.

---

## 1. `IsPerfectAlternating`

| field | value |
| --- | --- |
| **source location** | [Va] §2.1 (*Notations and conventions*) |
| **source text** | "A bilinear form on `M` is called **perfect** if it induces an isomorphism from `M` into its dual `M*`. […] A pair `(M,ψ)` with `M` as above and with `ψ` a perfect alternating form on it, is called a **symplectic space** over `R`." Here "`M` as above" is "every free module `M` of finite rank over a commutative ring `R`". |
| **source meaning** | `ψ` alternating (`ψ(x,x) = 0`) and the induced `R`-linear map `M → M* = Hom_R(M,R)` is an isomorphism (unimodularity). |
| **current Lean representation (before this round)** | caller-selected field `HodgeCoverTheory.IsPerfectAlternating : {M : Type u} → [AddCommGroup M] → LinearMap.BilinForm ℤ M → Prop` |
| **candidate concrete Lean definition** | `VasiuICM.IsPerfectAlternating b := (∀ x, b x x = 0) ∧ Function.Bijective (alternatingPairingMap b)` over any commutative ring `R`, where `alternatingPairingMap b : M →ₗ[R] Module.Dual R M` is `x ↦ b x` |
| **status** | `EXACT_MATCH` — *migrated in this round* (see `ARCHITECTURE_INVERSION_CLUSTER_1_REPORT.md`) |

Fidelity note: for a linear map between `R`-modules, bijective ⇔ an
isomorphism of `R`-modules, so `Function.Bijective` is the source condition.
The source additionally assumes `M` free of finite rank; the Lean definition
does not, so it is *weaker in hypotheses and identical in content* wherever the
source applies.

---

## 2. `IsIsogeny`

| field | value |
| --- | --- |
| **source location** | [Va] §6.4.2.2, §6.5.1, §6.5.1.1 b), and [De2, 2.3.8] as cited there |
| **source text** | "there is an isogeny `G^der → G₁^der`" (§6.5.1.1 b): "for any Shimura variety `Sh(G̃₁,X̃₁)` of abelian type with `(G̃₁^ad,X̃₁^ad) = (G,X)`, there is an isogeny `G₁^der → G̃₁^der`") |
| **source meaning** | An isogeny of *linear algebraic groups over `ℚ`* (in the integral parts of the paper, of *group schemes*): a surjective homomorphism of algebraic groups with finite kernel, in the scheme-theoretic sense. |
| **current Lean representation** | caller-selected field `HodgeCoverTheory.IsIsogeny : (G →* H) → Prop` on abstract group homomorphisms |
| **candidate concrete Lean definition** | none proposed. The toy file offers `ToyIsIsogeny f := Function.Surjective f ∧ Finite f.ker` on abstract groups. |
| **status** | `TOY_PROXY_ONLY` for `ToyIsIsogeny`; `SOURCE_NOT_YET_FORMALIZED` for the signature field |

Fidelity note: the source theorem is **not** about abstract groups.  Replacing
a group-scheme isogeny by an abstract-group finite-kernel surjection would lose
the scheme structure (in particular infinitesimal kernels in characteristic
`p`), so this cluster is explicitly **excluded** from migration.

---

## 3. `IsIntegralModel`

| field | value |
| --- | --- |
| **source location** | [Va] §1.1 (definition of an integral canonical model), §3.2.6, §3.1.3 |
| **source meaning** | The reductive group scheme over `ℤ_(p)` (or `O_(v)`) obtained as the Zariski closure of `G` in a suitable `GSp(L,ψ)`, together with the requirement that this closure be reductive over `ℤ_(p)`. |
| **current Lean representation** | `HodgeCoverTheory.IntegralModel : Type u → ℕ → Type u` plus caller-selected `IsIntegralModel` |
| **candidate concrete Lean definition** | none. Requires reductive group schemes over `ℤ_(p)`, which Mathlib does not have. |
| **status** | `SOURCE_NOT_YET_FORMALIZED` |

---

## 4. `IsUnramified`

| field | value |
| --- | --- |
| **source location** | [Va] §1.1, §6.4.2, §6.5.1 b) |
| **source meaning** | `G` is *unramified over `ℚ_p`*: quasi-split over `ℚ_p` and split over an unramified extension; equivalently `G(ℚ_p)` has a hyperspecial subgroup. |
| **current Lean representation** | caller-selected `IsUnramified : (p : ℕ) → IntegralModel G p → Prop` |
| **candidate concrete Lean definition** | none. Requires quasi-split reductive groups over local fields. |
| **status** | `SOURCE_NOT_YET_FORMALIZED` |

---

## 5. `IsLevelCompatible`

| field | value |
| --- | --- |
| **source location** | [Va] §3.1.2 (behaviour of hyperspecial subgroups under homomorphisms), §3.2.6, §3.2.7 2) |
| **source meaning** | For a map of quadruples `(G,X,H,v) → (G₁,X₁,H₁,v₁)`, compatibility of the chosen hyperspecial subgroups: `H` maps into `H₁` (and, in the fibre-product situation of §3.2.6 3), `H₃ = (H₁ × H₂) ∩ G₃(ℚ_p)`). |
| **current Lean representation** | caller-selected `IsLevelCompatible : HyperspecialLevel G p → HyperspecialLevel H p → Prop` |
| **candidate concrete Lean definition** | none. Requires hyperspecial subgroups of `p`-adic groups. |
| **status** | `SOURCE_NOT_YET_FORMALIZED` |

---

## 6. `IsHodgeDatum`

| field | value |
| --- | --- |
| **source location** | [Va] §2.3 (definition of a Shimura pair), §2.4 (maps), §2.5 Example 2 (Siegel), and the definition of *Hodge type* recalled in §1.2 |
| **source meaning** | A pair `(G,X)` defining a Shimura variety (axioms SV1–SV3 for `X` a `G(ℝ)`-conjugacy class of homomorphisms `𝕊 → G_ℝ`), which is of **Hodge type** when there is an injective map `f : (G,X) ↪ (GSp(W,ψ),S)` into a Siegel modular Shimura pair. |
| **current Lean representation** | `ShimuraDatum : Type u` with caller-selected `IsHodgeDatum : (G : Type u) → [Group G] → ShimuraDatum → Prop` |
| **candidate concrete Lean definition** | none. Requires the Deligne torus `𝕊`, real algebraic groups, and Hodge structures. |
| **status** | `SOURCE_NOT_YET_FORMALIZED` |

---

## 7. `IsGoodLatticeAt`

| field | value |
| --- | --- |
| **source location** | [Va] §5.8.3 (line "A `ℤ_(p)`-lattice `L` of `W` is called good with respect to `f` …") |
| **source text** | "Let `f : (G,X) ↪ (GSp(W,ψ),S)` be an injective map and let `p` be a prime such that `G` is unramified over `ℚ_p`.  A `ℤ_(p)`-lattice `L` of `W` is called **good with respect to `f`** if `ψ` induces a perfect form `ψ : L ⊗ L → ℤ_(p)` and if the Zariski closure of `G` in `GSp(L,ψ)` is a reductive group over `ℤ_(p)`." |
| **source meaning** | Two conditions: (i) perfectness of `ψ` on `L` (notion 1 above); (ii) reductivity over `ℤ_(p)` of the Zariski closure of `G` inside `GSp(L,ψ)`. |
| **former Lean representation** | caller-selected `IsGoodLatticeAt : Submodule ℤ M → ℕ → Prop` — **retired** |
| **current Lean representation** | `T.IsGoodLatticeWithRespectTo ctx := ctx.InducesPerfectFormOnLattice ∧ T.IsReductiveZariskiClosureWithRespectTo ctx`, on `ctx : VasiuICM.GoodLatticeSourceContext p hp G` |
| **status** | `SOURCE_TYPED_BLUEPRINT` — the definition can now be *stated*; condition (i) is proved-in-Lean content, condition (ii) is an external group-scheme predicate indexed by the full context |

### Fidelity note — this was a source-**type** defect, not merely an
### uninstantiated predicate

The retired field

```lean
IsGoodLatticeAt : {M : Type u} → [AddCommGroup M] → Submodule ℤ M → ℕ → Prop
```

is not merely uninstantiated; **its argument list is too weak to express the
source definition**, because goodness depends on `f`, `G`, `ψ` and the integral
Zariski closure of `G` in `GSp(L,ψ)`.  No predicate of arity `(L, p)` can be
faithful, whatever it is instantiated to.  Its base ring was also wrong: Vasiu's
`L` is a `ℤ_(p)`-lattice, not an arbitrary `Submodule ℤ M`.

The repair (architecture-inversion cluster 2) replaces the *type*:

* `VasiuICM.SymplecticSpaceContext p hp` — a **rational symplectic space** in
  the sense of Vasiu §2.1: a *finite-dimensional* `ℚ`-vector space `W` with a
  *perfect* alternating form `ψ` (`psi_perfectAlternating`), viewed compatibly
  as a `ℤ_(p)`-module.  Alternation alone (`psi_isAlt`) is now a derived
  theorem, not the requirement: the zero form on a nonzero space is alternating
  and not perfect, and is refused by the context;
* `VasiuICM.SymplecticEmbeddingContext p hp G` — the above plus an injective
  `f : G →* VasiuICM.similitudeGroup ψ`, i.e. an actual `GSp(W,ψ)`;
* `VasiuICM.GoodLatticeSourceContext p hp G` — the above plus an actual
  `ℤ_(p)`-lattice `L` of `W` (finitely generated, spanning `W` over `ℚ`);
* condition (i), `InducesPerfectFormOn`, phrased with the *global*
  `VasiuICM.IsPerfectAlternating` of cluster 1, and **proved** stable under the
  §6.5.1 Segre/direct-sum construction;
* condition (ii), `IsReductiveZariskiClosureWithRespectTo`, still external —
  but indexed by `(G, f, ψ, L, p)`, not by a caller-selected proposition
  detached from the construction.

A good-lattice predicate must depend on the embedding/form/group context.  A
regression guard in `RequestProject.Audit.GateTests` fails the build if the weak
field is reintroduced.

`GSp(W,ψ)` in the source sense is `VasiuICM.SymplecticSpaceContext.GSp S`,
i.e. `similitudeGroup S.psi` for such a context.  The generic construction
`VasiuICM.similitudeGroup b`, for an arbitrary bilinear form over an arbitrary
commutative ring, is ordinary algebra and is **not** claimed to be Vasiu's
group.

Remaining boundary: `ℤ_(p)` itself is now actual
(`VasiuICM.IntLocalizedAt`, the localization of `ℤ` at the prime `p`, with an
injective algebra map to `ℚ`), so the base ring is no longer downgraded.  What
remains abstract is the group-scheme side: Zariski closures and reductivity
over `ℤ_(p)`, and the Shimura pairs `(G,X)`, `S` themselves.  Precisely:

```text
cluster 2 now models the rational symplectic target with perfect alternating ψ;
the Shimura-domain side X,S, unramifiedness of G/Q_p, and reductive integral
Zariski closure remain external.
```

Hence `SOURCE_TYPED_BLUEPRINT`, **not** `EXACT_MATCH`.

`ToyIsGoodLatticeAt` (`p`-saturation) is **not** Vasiu's condition and does not
occur in `HodgeCoverTheory`; it stays confined to
`RequestProject.Concrete.ToyGroupLatticeSemantics` and the toy model.

---

## 8. `IsGoodEmbeddingAt`

| field | value |
| --- | --- |
| **source location** | [Va] §5.8 (line "We say that `(G,X)` … has a **good embedding** … with respect to `p`"), together with §5.1 and §5.7.1 |
| **source text** | "We say that `(G,X)` (or `Sh(G,X)`) has a good embedding (resp. a very good embedding) (in a Siegel modular variety) with respect to `p`, if there is an injective map `f : (G,X) ↪ (GSp(W,ψ),S)` such that the hypotheses of 5.1 (resp. of 5.7.1) are satisfied." |
| **source meaning** | Injectivity of `f` together with the full hypothesis package of §5.1: a good `ℤ_(p)`-lattice, a `ℤ_(p)`-well-positioned family of tensors of degree at most `2(p−2)`, and reductivity of the Zariski closure. |
| **former Lean representation** | caller-selected `IsGoodEmbeddingAt : (G →* H) → Submodule ℤ M → ℕ → Prop` — **retired**; it wrongly made a §5.8.1 notion depend on a lattice |
| **current Lean representation** | external `T.IsGoodEmbeddingWithRespectTo : SymplecticEmbeddingContext p hp G → Prop` |
| **candidate concrete Lean definition** | none. §5.1 needs crystalline deformation theory and well-positioned tensor families (§4.3.4). |
| **status** | `SOURCE_NOT_YET_FORMALIZED` (the toy `ToyIsGoodEmbeddingAt` is `TOY_PROXY_ONLY`) |

---

## 9. `IsCentralExtension`

| field | value |
| --- | --- |
| **source location** | [Mo] §5, Claim 5.9.5; the corresponding Vasiu construction is §6.6.5.2 (*PEL type embeddings for the `A_l` type*), where the relevant map is `Res_{F/ℚ}𝔾_m × T_{KS} → Res_{KS/ℚ}𝔾_m` |
| **source meaning** | In [Va] §6.6.5.2 the map in question is an isogeny of tori composed with a PEL centralizer action; the word "central extension" is Moonen's summary vocabulary. |
| **current Lean representation** | caller-selected `IsCentralExtension : (G →* H) → Prop` |
| **candidate concrete Lean definition** | none proposed. The toy file offers `ToyIsCentralExtension f := Function.Surjective f ∧ f.ker ≤ Subgroup.center G` on abstract groups. |
| **status** | `SOURCE_TEXT_UNAVAILABLE` (Moonen §5) / `SOURCE_NOT_YET_FORMALIZED` (Vasiu §6.6.5.2); `TOY_PROXY_ONLY` for `ToyIsCentralExtension` |

---

## 10. `DatumProduct`

| field | value |
| --- | --- |
| **source location** | [Va] §2.4.0 (*Products*) |
| **source text** | "If `Sh(G_i,X_i)`, `i = 1,2`, are two Shimura varieties, then their product `Sh(G₁,X₁) × Sh(G₂,X₂)` is the Shimura variety defined by `G = G₁ × G₂` and `X = X₁ × X₂`." |
| **source meaning** | The product Shimura pair; the group is literally `G₁ × G₂`. |
| **current Lean representation** | caller-selected operation `DatumProduct : ShimuraDatum → ShimuraDatum → ShimuraDatum` |
| **candidate concrete Lean definition** | none, because `ShimuraDatum` is itself abstract.  Note that the *group* part is already concrete in the Lean signature: `adjointAbelianShimuraDatumAtPrime_product` uses `A₁.Group × A₂.Group`. |
| **status** | `SOURCE_NOT_YET_FORMALIZED` (blocked on notion 6) |

---

## 11. `ReflexField`

| field | value |
| --- | --- |
| **source location** | [Va] §2.6 (*The reflex field*) |
| **source text** | "The reflex field `E(G,X)` of the Shimura variety `Sh(G,X)` is the subfield of `ℚ̄` corresponding to the stabilizer of `c(X)` in `Gal(ℚ̄/ℚ)`", where `c(X) ∈ C(ℚ̄)`, `C(k) := Hom(𝔾_m, G_k)/G(k)`, is the class of `μ_x` for `x ∈ X`. |
| **source meaning** | The field of definition of the conjugacy class of the Hodge cocharacter; a finite extension of `ℚ`. |
| **current Lean representation** | *codomain concrete, value external*: `ReflexField : ShimuraDatum → VasiuICM.ReflexNumberField`, where `ReflexNumberField` bundles an `IntermediateField ℚ (AlgebraicClosure ℚ)` with a `FiniteDimensional ℚ` proof (`RequestProject/Concrete/ReflexNumberField.lean`) |
| **candidate concrete Lean definition** | for the *value*: none. It requires `X`, the Hodge cocharacter `μ_x`, cocharacter lattices and the Galois action on their conjugacy classes, none of which is formalized here. |
| **status (codomain)** | `EXACT_MATCH` / `FAITHFUL_EQUIVALENT` — a finite subextension of `ℚ` inside a *fixed* algebraic closure, exactly Vasiu's "subfield of `ℚ̄`", with the number-field finiteness carried |
| **status (value)** | `SOURCE_TYPED_BLUEPRINT` — the actual `E(G,X)` remains external because `X` and `μ_X` are unformalized |

---

## 12. reflex compositum (formerly `ReflexComposite`)

| field | value |
| --- | --- |
| **source location** | [Va] §6.5.1.1 c); also §3.2.6 3) ("`E(G₃,X₃^j)` is the composite field of `E(G₁,X₁)` and `E(G₂,X₂)`") |
| **source text** | "c) its reflex field is the composite field of `E(G,X)` and `E(Res_{K/ℚ}𝔾_m, h_T)`" |
| **source meaning** | The compositum of two subfields of `ℚ̄`. |
| **current Lean representation** | the global `VasiuICM.ReflexNumberField.composite`, whose underlying field is the lattice join `E₁.field ⊔ E₂.field` in `IntermediateField ℚ (AlgebraicClosure ℚ)`, finite-dimensional by `IntermediateField.finiteDimensional_sup`.  It is **not** a field of `HodgeCoverTheory` and cannot be chosen by a caller. |
| **proved laws** | `composite_comm`, `composite_assoc`, `composite_idem`, `le_composite_left`, `le_composite_right`, `composite_le`, `composite_rat_left/right`, and the degree bound `finrank_composite_le` |
| **status** | `EXACT_MATCH` — the compositum of two subfields of a fixed `ℚ̄` is exactly the join of intermediate fields |

---

## 13. `ToricReflexField`

| field | value |
| --- | --- |
| **source location** | [Va] §2.4.1 (*The adjoint and toric part varieties*) together with §6.5.1.1 c) |
| **source text** | §2.4.1: "`Sh(G^ab,X^ab)` (`X^ab` being the set with just one element defined by the homomorphism `𝕊 → G_ℝ^ab` induced by `X`) is called the **toric part variety** of `Sh(G,X)`."  §6.5.1.1 c) identifies the second factor of the compositum as `E(Res_{K/ℚ}𝔾_m, h_T)`, the reflex field of a `0`-dimensional Shimura pair. |
| **source meaning** | The reflex field of the toric part of the Shimura pair (equivalently, of the `0`-dimensional pair attached to `Res_{K/ℚ}𝔾_m`). |
| **current Lean representation** | *codomain concrete, value external*: `ToricReflexField : ShimuraDatum → VasiuICM.ReflexNumberField` |
| **candidate concrete Lean definition** | for the *value*: none.  It needs the toric part `(G^ab, X^ab)`, hence notion 6. |
| **status (codomain)** | `EXACT_MATCH` / `FAITHFUL_EQUIVALENT` — same fixed algebraic closure as notion 11, which is what makes the §6.5.1.1(c) compositum meaningful |
| **status (value)** | `SOURCE_TYPED_BLUEPRINT` |

---

## Summary

| notion | status |
| --- | --- |
| `IsPerfectAlternating` | `EXACT_MATCH` — migrated out of the signature |
| `IsIsogeny` | `SOURCE_NOT_YET_FORMALIZED` (toy proxy exists) |
| `IsIntegralModel` | `SOURCE_NOT_YET_FORMALIZED` |
| `IsUnramified` | `SOURCE_NOT_YET_FORMALIZED` |
| `IsLevelCompatible` | `SOURCE_NOT_YET_FORMALIZED` |
| `IsHodgeDatum` | `SOURCE_NOT_YET_FORMALIZED` |
| `IsGoodLatticeWithRespectTo` (§5.8.3) | `SOURCE_TYPED_BLUEPRINT` — statable; condition (i) proved, condition (ii) external |
| `IsGoodEmbeddingWithRespectTo` (§5.8.1) | `SOURCE_NOT_YET_FORMALIZED` — external, but now indexed by the embedding and the prime only, as in the source |
| `IsCentralExtension` | `SOURCE_TEXT_UNAVAILABLE` / `SOURCE_NOT_YET_FORMALIZED` |
| `DatumProduct` | `SOURCE_NOT_YET_FORMALIZED` |
| reflex-field CODOMAIN (`VasiuICM.ReflexNumberField`) | `EXACT_MATCH` / `FAITHFUL_EQUIVALENT` — finite subextension of a fixed algebraic closure |
| reflex COMPOSITUM (`ReflexNumberField.composite`) | `EXACT_MATCH` — lattice join of intermediate fields |
| `ReflexField` VALUE | `SOURCE_TYPED_BLUEPRINT` — actual `E(G,X)` remains external because `X` and `μ_X` are unformalized |
| `ToricReflexField` VALUE | `SOURCE_TYPED_BLUEPRINT` |

The reflex-field cluster is deliberately **not** classified as `EXACT_MATCH` as
a whole: its codomain and its composition law are now exact, but the two
*values* `E(G,X)` and `E(toric)` are still external and are only
`SOURCE_TYPED_BLUEPRINT`.  Saying "the reflex fields are formalized" would be
false.

Two notions are `EXACT_MATCH` outright — the perfect alternating form and the
reflex compositum — and both were migrated out of the caller-selected
signature.  One further notion, the §5.8.3 good lattice, is
`SOURCE_TYPED_BLUEPRINT`: its *type* has been repaired so that Vasiu's
definition can be stated, half of it is now proved-in-Lean content, and the
other half is an honestly named external group-scheme condition indexed by the
full source context.  No definition was invented for a notion whose source
definition is unavailable or not yet formalizable.

**§5.8.1 vs §5.8.3 — the source distinguishes two notions and so does the
formalization.**  §5.8.1 defines a *good (very good) embedding with respect to
`p`*: a property of the injective map `f` alone (the hypotheses of §5.1, resp.
§5.7.1, hold).  §5.8.3 defines a *good lattice with respect to `f`*: a property
of `L` given `f`.  They are linked by §5.8.4/§5.8.6 (existence of a good lattice
implies `f` is a (very) good embedding for `p` large), but they are different
notions.  Accordingly `IsGoodEmbeddingWithRespectTo` is indexed by the
lattice-free `SymplecticEmbeddingContext`, and `IsGoodLatticeWithRespectTo` by
the lattice-carrying `GoodLatticeSourceContext`.
