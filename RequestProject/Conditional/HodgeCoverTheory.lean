import RequestProject.Concrete.GoodLattice
import RequestProject.Concrete.ReflexNumberField

/-!
# Fixed semantics for good Hodge covers

This file gives one ambient interpretation of every geometric word occurring in
Vasiu Claim 5.9.5 before any cover is constructed.  In particular, output
records cannot choose their own notions of Hodge datum, adjoint/derived group,
isogeny, reflex field, integral model, unramifiedness, good lattice, or good
embedding: those notions are fixed once and for all by the ambient
`HodgeCoverTheory` and are then applied to whatever the constructions produce.

**Status.**  The Moonen layer remains a compiled blueprint.  The semantic
vocabulary below is still *caller-selected*: a `HodgeCoverTheory` supplies both
the geometric types and the meaning of the predicates on them.  Two audits
record exactly what that does and does not buy:

* `RequestProject.Audit.TrivialMoonenModel` — the all-`PUnit`/all-`True`
  interpretation compiles, so every endpoint quantified over this signature is
  semantically trivializable;
* `RequestProject.Audit.NontrivialToyModel` — a toy interpretation in which the
  predicates have positive *and* negative witnesses, so the signature can at
  least express nontrivial conditions.

No intended Shimura-theoretic semantic instance has been constructed, and the
provisional proxy definitions of
`RequestProject.Concrete.ToyGroupLatticeSemantics` are deliberately **not**
imported here: replacing a field of this signature by a global mathematical
definition is only legitimate after a source-fidelity audit of the notion, and
is done one cluster at a time.

**Architecture inversion, cluster 1 — perfect alternating forms.**  The first
notion to pass that audit.  `IsPerfectAlternating` is no longer a
field of this structure: it is the global definition
`VasiuICM.IsPerfectAlternating` of `RequestProject.Concrete.PerfectAlternating`,
transcribed from Vasiu `math/0307098` §2.1 ("a bilinear form on `M` is called
perfect if it induces an isomorphism from `M` into its dual `M*`"; a symplectic
space is a module with a perfect alternating form).  Accordingly
`GoodHodgeCoverData` carries an actual form together with a proof that it is
perfect alternating *in that global sense*, and the alternation and perfectness
statements below are theorems rather than fields.  See
`SEMANTIC_DEFINITION_SOURCE_FIDELITY.md` and
`ARCHITECTURE_INVERSION_CLUSTER_1_REPORT.md`.  Design invariant: the field must
not be reintroduced (the former `RequestProject.Audit.GateTests` regression
guard was retired with the audit subsystem).

**Architecture inversion, cluster 2 — good lattices.**  The second notion.
Vasiu `math/0307098` §5.8.3 defines goodness of a lattice *with respect to an
injective map* `f : (G,X) ↪ (GSp(W,ψ),S)`:

> A `ℤ_(p)`-lattice `L` of `W` is called good with respect to `f` if `ψ`
> induces a perfect form `ψ : L ⊗ L → ℤ_(p)` and if the Zariski closure of `G`
> in `GSp(L,ψ)` is a reductive group over `ℤ_(p)`.

The former field

```lean
IsGoodLatticeAt : {M : Type u} → [AddCommGroup M] → Submodule ℤ M → ℕ → Prop
```

could not state this: its argument list mentioned neither `f`, nor `G`, nor
`ψ`, and its base ring was `ℤ`.  That is a *source-type* defect, not merely an
uninstantiated predicate.  It is replaced by
`VasiuICM.GoodLatticeSourceContext`, which carries `(G, f, W, ψ, L, p)`
honestly, and by

```lean
T.IsGoodLatticeWithRespectTo ctx :=
  ctx.InducesPerfectFormOnLattice ∧ T.IsReductiveZariskiClosureWithRespectTo ctx
```

whose first conjunct is an actual mathematical statement about an actual
`ℤ_(p)`-lattice and whose second conjunct is the one genuinely unavailable
group-scheme condition.  The *meaning* of "good" is therefore no longer chosen
by the caller: only reductivity of an integral Zariski closure is.

Vasiu §5.8.1's separate notion — a *good embedding with respect to `p`*, a
property of `f` alone — is kept as the distinct external predicate
`IsGoodEmbeddingWithRespectTo`, indexed by the lattice-free
`VasiuICM.SymplecticEmbeddingContext`.  See
`ARCHITECTURE_INVERSION_CLUSTER_2_GOOD_LATTICE_REPORT.md`.

**Architecture inversion, cluster 3 — reflex fields and their compositum.**  The
third notion.  Vasiu `math/0307098` §2.6 defines the reflex field `E(G,X)` as a
subfield of a *fixed* algebraic closure `Qbar` of `ℚ` — the field fixed by the
stabiliser of the Hodge-cocharacter class `[μ_X]` — and §6.5.1.1(c) states a
compatibility whose right-hand side is the *compositum* of two such subfields
inside that same `Qbar`.  The former fields

```lean
ReflexFieldObject : Type u
ReflexComposite : ReflexFieldObject → ReflexFieldObject → ReflexFieldObject
```

let the caller pick both the ambient type and the composition law, so nothing
about the compatibility was field-theoretic (the toy model used `ℕ` with
`Nat.lcm`).  They are replaced by the global object
`VasiuICM.ReflexNumberField` of `RequestProject.Concrete.ReflexNumberField` — a
finite subextension of `ℚ` inside `AlgebraicClosure ℚ` — and by the actual
compositum `VasiuICM.ReflexNumberField.composite`, the lattice join `⊔` of
intermediate fields, whose commutativity, associativity, idempotence and
containment laws are theorems.  The two *values* `ReflexField` and
`ToricReflexField` stay external: `E(G,X)` cannot be computed before `X` and
`μ_X` are formalized.  The containments `E(G,X) ≤ E(cover)` and
`E(toric) ≤ E(cover)` are now theorems.  See
`ARCHITECTURE_INVERSION_CLUSTER_3_REPORT.md`.  Design invariant: the two removed
fields must not be reintroduced (the former `RequestProject.Audit.GateTests`
regression guard was retired with the audit subsystem).
-/

namespace VasiuICM

universe u

/-- **Fixed ambient theory for Vasiu Claim 5.9.5.**  Adjoint and derived groups
are group-valued operations, `IsIsogeny` is a single fixed predicate on actual
group homomorphisms, and reflex fields are actual finite subextensions of `ℚ`
inside one fixed algebraic closure (`VasiuICM.ReflexNumberField`), composed by
the actual field compositum. -/
structure HodgeCoverTheory where
  ShimuraDatum : Type u
  IsHodgeDatum : (G : Type u) → [Group G] → ShimuraDatum → Prop
  AdjointGroup : (G : Type u) → [Group G] → Type u
  adjointGroup : {G : Type u} → [Group G] → Group (AdjointGroup G)
  AdjointDatum : ShimuraDatum → ShimuraDatum
  DerivedGroup : (G : Type u) → [Group G] → Type u
  derivedGroup : {G : Type u} → [Group G] → Group (DerivedGroup G)
  IsIsogeny : {G H : Type u} → [Group G] → [Group H] → (G →* H) → Prop
  DatumProduct : ShimuraDatum → ShimuraDatum → ShimuraDatum
  /-- **Vasiu §2.6**: the reflex field `E(G,X) ⊂ Qbar` of a Shimura datum.  The
  *codomain* is no longer caller-selected: it is the global
  `VasiuICM.ReflexNumberField`, a finite subextension of `ℚ` inside the fixed
  algebraic closure `AlgebraicClosure ℚ`.  Only the *value* is external, because
  `X` and its Hodge-cocharacter class `[μ_X]` are not formalized here. -/
  ReflexField : ShimuraDatum → ReflexNumberField
  /-- **Vasiu §6.5.1.1(c)**: the reflex field of the toric part of a datum, again
  a finite subextension of the *same* fixed algebraic closure.  External for the
  same reason as `ReflexField`. -/
  ToricReflexField : ShimuraDatum → ReflexNumberField
  IntegralModel : Type u → ℕ → Type u
  IsIntegralModel : {G : Type u} → [Group G] → (p : ℕ) → IntegralModel G p → Prop
  IsUnramified : {G : Type u} → [Group G] → (p : ℕ) → IntegralModel G p → Prop
  HyperspecialLevel : Type u → ℕ → Type u
  IsLevelCompatible : {G H : Type u} → [Group G] → [Group H] →
    {p : ℕ} → HyperspecialLevel G p → HyperspecialLevel H p → Prop
  /-- **Vasiu §5.8.3, condition (2)**: the Zariski closure of `G` in
  `GSp(L,ψ)` is reductive over `ℤ_(p)`.  This is the one half of goodness that
  the present library cannot express — it needs affine group schemes over
  `ℤ_(p)` — so it stays an external predicate.  It is nevertheless indexed by
  *all* the data of the source definition (`G`, `f`, `ψ`, `L`, `p`) through
  `GoodLatticeSourceContext`, not by a caller-chosen proposition detached from
  the construction. -/
  IsReductiveZariskiClosureWithRespectTo : {G : Type u} → [Group G] → {p : ℕ} →
    {hp : p.Prime} → GoodLatticeSourceContext p hp G → Prop
  /-- **Vasiu §5.8.1**: `f` is a good embedding in a Siegel modular variety
  with respect to `p`, i.e. the hypotheses of §5.1 hold for `f`.  This is a
  property of the injective map and the prime *only*: no lattice occurs in the
  source definition, so the predicate is indexed by the lattice-free
  `SymplecticEmbeddingContext`. -/
  IsGoodEmbeddingWithRespectTo : {G : Type u} → [Group G] → {p : ℕ} →
    {hp : p.Prime} → SymplecticEmbeddingContext p hp G → Prop
  IsCentralExtension : {G H : Type u} → [Group G] → [Group H] → (G →* H) → Prop
  /-- **Stability of §5.8.3 (2) under the Segre construction of §6.5.1.**  The
  Zariski closure of a Hodge quasi-product in the direct-sum symplectic group
  is reductive when the two factors' closures are.  This remains an external
  group-scheme fact. -/
  reductiveZariskiClosure_segre : {G₁ G₂ P : Type u} → [Group G₁] → [Group G₂] →
    [Group P] → {p : ℕ} → {hp : p.Prime} →
    (ctx₁ : GoodLatticeSourceContext p hp G₁) → (ctx₂ : GoodLatticeSourceContext p hp G₂) →
    (e : P ≃* (G₁ × G₂)) → (hc : SegreCompatible ctx₁.embedding ctx₂.embedding e) →
    IsReductiveZariskiClosureWithRespectTo ctx₁ →
    IsReductiveZariskiClosureWithRespectTo ctx₂ →
    IsReductiveZariskiClosureWithRespectTo (ctx₁.segre ctx₂ e hc)
  /-- **Stability of §5.8.1 under the Segre construction** (Vasiu §4.3.17: the
  Segre embedding of a Hodge quasi-product of two good embeddings is a good
  embedding with respect to `p`). -/
  goodEmbedding_segre : {G₁ G₂ P : Type u} → [Group G₁] → [Group G₂] →
    [Group P] → {p : ℕ} → {hp : p.Prime} →
    (E₁ : SymplecticEmbeddingContext p hp G₁) → (E₂ : SymplecticEmbeddingContext p hp G₂) →
    (e : P ≃* (G₁ × G₂)) → (hc : SegreCompatible E₁ E₂ e) →
    IsGoodEmbeddingWithRespectTo E₁ → IsGoodEmbeddingWithRespectTo E₂ →
    IsGoodEmbeddingWithRespectTo (E₁.segre E₂ e hc)

attribute [instance] HodgeCoverTheory.adjointGroup HodgeCoverTheory.derivedGroup

/-- **Vasiu `math/0307098` §5.8.3, Definition.**  A `ℤ_(p)`-lattice `L` of `W`
is *good with respect to `f`* if

1. `ψ` induces a perfect form `L ⊗ L → ℤ_(p)`, and
2. the Zariski closure of `G` in `GSp(L,ψ)` is reductive over `ℤ_(p)`.

Condition (1) is the actual mathematical statement
`GoodLatticeSourceContext.InducesPerfectFormOnLattice`, phrased with the global
`VasiuICM.IsPerfectAlternating`; condition (2) is the external group-scheme
predicate `IsReductiveZariskiClosureWithRespectTo`, indexed by the same
context.  Goodness is a property of the pair (context, theory), never a
proposition chosen by the caller. -/
def HodgeCoverTheory.IsGoodLatticeWithRespectTo (T : HodgeCoverTheory.{u})
    {G : Type u} [Group G] {p : ℕ} {hp : p.Prime}
    (ctx : GoodLatticeSourceContext p hp G) : Prop :=
  ctx.InducesPerfectFormOnLattice ∧ T.IsReductiveZariskiClosureWithRespectTo ctx

/-- **Stability of Vasiu §5.8.3 goodness under the §6.5.1 Segre product.**
Condition (1) is *proved* here (`InducesPerfectFormOnLattice.segre`); only
condition (2) is imported from the ambient theory. -/
theorem HodgeCoverTheory.isGoodLatticeWithRespectTo_segre (T : HodgeCoverTheory.{u})
    {G₁ G₂ P : Type u} [Group G₁] [Group G₂] [Group P] {p : ℕ} {hp : p.Prime}
    {ctx₁ : GoodLatticeSourceContext p hp G₁} {ctx₂ : GoodLatticeSourceContext p hp G₂}
    (e : P ≃* (G₁ × G₂)) (hc : SegreCompatible ctx₁.embedding ctx₂.embedding e)
    (h₁ : T.IsGoodLatticeWithRespectTo ctx₁) (h₂ : T.IsGoodLatticeWithRespectTo ctx₂) :
    T.IsGoodLatticeWithRespectTo (ctx₁.segre ctx₂ e hc) :=
  ⟨h₁.1.segre h₂.1, T.reductiveZariskiClosure_segre ctx₁ ctx₂ e hc h₁.2 h₂.2⟩

/-- Goodness of a lattice is preserved by re-indexing along an equality of
primes (the primality proofs are irrelevant). -/
theorem HodgeCoverTheory.isGoodLatticeWithRespectTo_castPrime (T : HodgeCoverTheory.{u})
    {p q : ℕ} {hp : p.Prime} {hq : q.Prime} {G : Type u} [Group G]
    (ctx : GoodLatticeSourceContext p hp G) (h : p = q)
    (hgood : T.IsGoodLatticeWithRespectTo ctx) :
    T.IsGoodLatticeWithRespectTo (ctx.castPrime (hq := hq) h) := by
  subst h; exact hgood

/-- Goodness of an embedding is preserved by re-indexing along an equality of
primes. -/
theorem HodgeCoverTheory.isGoodEmbeddingWithRespectTo_castPrime (T : HodgeCoverTheory.{u})
    {p q : ℕ} {hp : p.Prime} {hq : q.Prime} {G : Type u} [Group G]
    (E : SymplecticEmbeddingContext p hp G) (h : p = q)
    (hgood : T.IsGoodEmbeddingWithRespectTo E) :
    T.IsGoodEmbeddingWithRespectTo (E.castPrime (hq := hq) h) := by
  subst h; exact hgood

/-- **Adjoint abelian-type Shimura datum at a prime in the fixed theory.** -/
structure AdjointAbelianShimuraDatumAtPrime (T : HodgeCoverTheory.{u}) where
  Group : Type u
  group : _root_.Group Group
  Datum : T.ShimuraDatum
  p : ℕ
  p_prime : p.Prime
  five_le_p : 5 ≤ p
  isAdjointAbelianDatum : T.IsHodgeDatum Group Datum
  unramifiedIntegralModel : T.IntegralModel Group p
  unramifiedAtP : T.IsUnramified p unramifiedIntegralModel
  hyperspecialLevel : T.HyperspecialLevel Group p

attribute [instance] AdjointAbelianShimuraDatumAtPrime.group

/-- **Good Hodge cover output in the fixed semantics of Claim 5.9.5.**  The
adjoint identification is a group isomorphism, every derived isogeny is a group
homomorphism satisfying the fixed predicate, and reflex compatibility is an
equality of fixed reflex-field objects. -/
structure GoodHodgeCoverData (T : HodgeCoverTheory.{u})
    (A : AdjointAbelianShimuraDatumAtPrime T) where
  CoverGroup : Type u
  coverGroup : _root_.Group CoverGroup
  CoverDatum : T.ShimuraDatum
  isHodgeDatum : T.IsHodgeDatum CoverGroup CoverDatum
  adjointGroupIso : T.AdjointGroup CoverGroup ≃* A.Group
  adjointDatum_eq : T.AdjointDatum CoverDatum = A.Datum
  AbelianRealization : Type u
  realizationGroup : AbelianRealization → Type u
  realizationGroupInst : ∀ B, Group (realizationGroup B)
  derivedIsogeny : ∀ B,
    T.DerivedGroup CoverGroup →* T.DerivedGroup (realizationGroup B)
  derivedIsogeny_spec : ∀ B, T.IsIsogeny (derivedIsogeny B)
  /-- **Vasiu §6.5.1.1(c)**: `E(cover) = E(G,X) · E(toric)`, an equality of
  actual subfields of the fixed algebraic closure of `ℚ`, with `·` the field
  compositum `ReflexNumberField.composite` (the lattice join of intermediate
  fields).  The composition operation is no longer caller-selected. -/
  reflexFieldCompatibility :
    T.ReflexField CoverDatum =
      ReflexNumberField.composite (T.ReflexField A.Datum) (T.ToricReflexField CoverDatum)
  IntegralModelAtP : T.IntegralModel CoverGroup A.p
  integralModel_spec : T.IsIntegralModel A.p IntegralModelAtP
  unramifiedAtP : T.IsUnramified A.p IntegralModelAtP
  hyperspecialLevel : T.HyperspecialLevel CoverGroup A.p
  hyperspecialCompatibility : T.IsLevelCompatible hyperspecialLevel A.hyperspecialLevel
  goodLatticeContext : GoodLatticeSourceContext A.p A.p_prime CoverGroup
  goodLatticeAtP : T.IsGoodLatticeWithRespectTo goodLatticeContext
  goodEmbeddingAtP : T.IsGoodEmbeddingWithRespectTo goodLatticeContext.embedding
  CentralExtensionTarget : Type u
  centralExtensionTargetGroup : _root_.Group CentralExtensionTarget
  centralExtensionMap : CoverGroup →* CentralExtensionTarget
  centralExtension_spec : T.IsCentralExtension centralExtensionMap

attribute [instance] GoodHodgeCoverData.coverGroup
attribute [instance] GoodHodgeCoverData.realizationGroupInst
attribute [instance] GoodHodgeCoverData.centralExtensionTargetGroup

/-- **Vasiu §5.8.3, condition (1), for a good Hodge cover.**  After the
cluster-2 architecture inversion this is a *theorem*: the perfectness half of
goodness is a projection of the definition `IsGoodLatticeWithRespectTo`, not a
caller-supplied field. -/
theorem GoodHodgeCoverData.inducesPerfectFormOnLattice {T : HodgeCoverTheory.{u}}
    {A : AdjointAbelianShimuraDatumAtPrime T} (C : GoodHodgeCoverData T A) :
    C.goodLatticeContext.InducesPerfectFormOnLattice := C.goodLatticeAtP.1

/-- The form `ψ` of a good Hodge cover is alternating: `(W,ψ)` is a symplectic
space in the sense of Vasiu §2.1. -/
theorem GoodHodgeCoverData.psi_isAlt {T : HodgeCoverTheory.{u}}
    {A : AdjointAbelianShimuraDatumAtPrime T} (C : GoodHodgeCoverData T A)
    (x : C.goodLatticeContext.W) : C.goodLatticeContext.psi x x = 0 :=
  C.goodLatticeContext.embedding.space.psi_isAlt x

/-- The induced `ℤ_(p)`-form on the lattice of a good Hodge cover is perfect
(unimodular) in the global sense of `VasiuICM.IsPerfectAlternating`. -/
theorem GoodHodgeCoverData.lattice_form_perfect {T : HodgeCoverTheory.{u}}
    {A : AdjointAbelianShimuraDatumAtPrime T} (C : GoodHodgeCoverData T A) :
    ∃ psiL : LinearMap.BilinForm (IntLocalizedAt A.p A.p_prime)
        C.goodLatticeContext.lattice,
      Function.Bijective (alternatingPairingMap psiL) := by
  obtain ⟨psiL, hperf, -⟩ := C.inducesPerfectFormOnLattice
  exact ⟨psiL, hperf.perfect⟩

/-- **Vasiu §6.5.1.1(c), as an equality of subfields of `Qbar`.**  The wrapper
equality of `ReflexNumberField`s unfolds to an equality of the underlying
intermediate fields of `AlgebraicClosure ℚ`. -/
theorem GoodHodgeCoverData.reflexField_eq_sup {T : HodgeCoverTheory.{u}}
    {A : AdjointAbelianShimuraDatumAtPrime T} (C : GoodHodgeCoverData T A) :
    (T.ReflexField C.CoverDatum).field =
      (T.ReflexField A.Datum).field ⊔ (T.ToricReflexField C.CoverDatum).field :=
  congrArg ReflexNumberField.field C.reflexFieldCompatibility

/-- **`E(G,X) ⊆ E(cover)`.**  A consequence of the compositum compatibility, and
no longer an external field: the reflex field of the adjoint datum is contained
in the reflex field of the cover. -/
theorem GoodHodgeCoverData.reflexField_base_le {T : HodgeCoverTheory.{u}}
    {A : AdjointAbelianShimuraDatumAtPrime T} (C : GoodHodgeCoverData T A) :
    (T.ReflexField A.Datum).field ≤ (T.ReflexField C.CoverDatum).field := by
  rw [C.reflexField_eq_sup]; exact le_sup_left

/-- **`E(toric) ⊆ E(cover)`.**  The second consequence of the compositum
compatibility. -/
theorem GoodHodgeCoverData.toricReflexField_le {T : HodgeCoverTheory.{u}}
    {A : AdjointAbelianShimuraDatumAtPrime T} (C : GoodHodgeCoverData T A) :
    (T.ToricReflexField C.CoverDatum).field ≤ (T.ReflexField C.CoverDatum).field := by
  rw [C.reflexField_eq_sup]; exact le_sup_right

/-- The reflex field of a good Hodge cover is a number field: it is finite over
`ℚ`.  This is carried by the codomain `ReflexNumberField`, not assumed. -/
theorem GoodHodgeCoverData.reflexField_finiteDimensional {T : HodgeCoverTheory.{u}}
    {A : AdjointAbelianShimuraDatumAtPrime T} (C : GoodHodgeCoverData T A) :
    FiniteDimensional ℚ (T.ReflexField C.CoverDatum).field :=
  (T.ReflexField C.CoverDatum).finiteDimensional

/-- The symplectic embedding `f : G → GSp(W,ψ)` of a good Hodge cover is
injective, as required by "injective map" in Vasiu §5.8.3. -/
theorem GoodHodgeCoverData.symplecticEmbedding_injective {T : HodgeCoverTheory.{u}}
    {A : AdjointAbelianShimuraDatumAtPrime T} (C : GoodHodgeCoverData T A) :
    Function.Injective C.goodLatticeContext.f :=
  C.goodLatticeContext.embedding.f_injective

end VasiuICM
