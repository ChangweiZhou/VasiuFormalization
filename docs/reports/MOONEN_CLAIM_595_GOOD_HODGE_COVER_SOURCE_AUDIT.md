> **STATUS ROLLBACK.**  The headline verdicts in this document are withdrawn.
> `PROJECT_STATUS.md` is authoritative.  Every Moonen-facing endpoint in this
> repository is classified **blueprint**: it specifies what must be supplied to
> prove the corresponding claim and is quantified over abstract semantic
> signatures whose meaning the caller chooses.  Read "proved", "resolved",
> "closed" or "final" below as "blueprint" unless `PROJECT_STATUS.md` says
> otherwise.  Target M (actual Shimura-theoretic instantiation) is open.

# Moonen Claim 5.9.5 / Vasiu good-Hodge-cover source audit

## Source availability and scope

Moonen's original text is not among the supplied source files.  Therefore this
audit does **not** claim a verbatim transcription of Claim 5.9.5.  The formal
source used here is Vasiu's corrected preabelian paper supplied as
`arXiv-math0307098v1.gz`, especially §§6.4.2, 6.5, and 6.6.

## §6.4.2 (exact represented theorem)

Theorem 6.4.2 states that if `Sh(G,X)` is an adjoint Shimura variety of
abelian type, `p ≥ 5`, and `G` is unramified over `Q_p`, then there is a
Hodge-type `Sh(G₁,X₁)`:

1. with adjoint variety `Sh(G,X)`;
2. with a good embedding in a Siegel modular variety at `p`;
3. such that for every abelian-type `Sh(G₂,X₂)` with the same adjoint variety,
   there is an isogeny `G₁^der → G₂^der`.

The paper explicitly says that the proof is in §§6.5–6.6.

## §6.5.1 (product reduction)

Section 6.5.1 reduces the theorem from a product of two adjoint factors to the
two factor theorems.  It chooses good embeddings of the two Hodge covers,
forms their Hodge quasi-product, and uses the Segre embedding into
`GSp(W¹ ⊕ W², ψ¹ ⊕ ψ²)`.  The source records
`G₁^{3 der} = G₁^{1 der} × G₁^{2 der}` and invokes Deligne's result to transfer
the universal isogeny property.  This is the source for
`goodHodgeCover_product`.

After the product reduction, the source writes a simple adjoint group as
`G = Res_{F/Q} G^s`, with `F` totally real and `G^s` absolutely simple adjoint.
Unramifiedness of `G/Q_p` gives unramifiedness of `F` at `p` and of the local
forms of `G^s`.  Integral adjoint and simply connected models are then chosen.

## Theorem 6.5.1.1(a)–(d) and proof items (i)–(vi)

The displayed theorem 6.5.1.1 assumes a totally imaginary quadratic extension
`K/F`, unramified above `p`, and constructs a Hodge-type `(G₁,X₁)` with:

- **(a)** adjoint `(G,X)`;
- **(b)** an isogeny from `G₁^der` to the derived group of every abelian-type
  realization with adjoint `(G,X)`;
- **(c)** reflex field equal to the composite of `E(G,X)` and the reflex field
  of the zero-dimensional toric datum attached to `Res_{K/Q} G_m`;
- **(d)** a good Siegel embedding at `p`.

The proof expands this into six numbered construction items:

1. **(i)** a self-dual integral representation of the simply connected model,
   whose geometric fibre is a sum of fundamental representations;
2. **(ii)** `K/F` totally imaginary quadratic and unramified above `p`;
3. **(iii)** the auxiliary étale algebra `K_S` unramified above `p`;
4. **(iv)** reductive integral closure of the auxiliary group and construction
   of its central/derived enlargement;
5. **(v)** a perfect alternating form on the integral lattice and the induced
   symplectic embedding;
6. **(vi)** goodness of that embedding, first in the range `p ∤ B(G)`, from
   the integral tensor/trace-form criterion.

The requested phrase “(a)–(vi)” mixes the displayed theorem's lettered parts
with the proof's Roman-numbered construction; both are indexed above.

## §6.6 general case and alternatives

Section 6.6 treats the general case.  Its preliminary subsections alter the
auxiliary representation and fields so that the integral Deligne construction
works without `p ∤ B(G)`.  The decisive explicit second proof is §6.6.5.

### §6.6.5 and §6.6.5.1

A compact maximal torus in a simply connected semisimple model is split by an
unramified CM extension.  The source reconstructs the representation and
integral lattice.  Section 6.6.5.1 returns to items (i)–(vi):

- it gives the explicit integral version of item (i);
- retains the field and unramifiedness items (ii)–(iii);
- proves the relevant maximal central torus commutes with the derived auxiliary
  group in the common “Case 1” types;
- retains the perfect alternating-form item (v);
- proves goodness by relative PEL and well-positioned tensor arguments.

This common case covers `B_l`, `C_l`, `D_l^R`, `D_l^H`, and `A_l` with trivial
involution.

For `A_l` with nontrivial involution, the source says the maximal central torus
need not commute.  It is generated up to isogeny by `Res_{F/Q} G_m` and a torus
`T(K_S)`; the latter lies in the auxiliary derived/PEL group.  This restores
the relative PEL argument and completes the general explicit proof.

### §6.6.5.2 correction and added PEL discussion

Section 6.6.5.2 is explicitly marked as added to the corrected version.  It
refines the `A_l` construction to a PEL-type embedding.  For `l ≥ 2` it forms
the group fixing the endomorphisms fixed by the auxiliary group and observes
that this centralizer is reductive with the desired derived group.  The source
warns that the representation need **not** be replaced by two copies (the
unnecessary doubling implicit in the earlier construction).  This is stronger
than merely obtaining a good embedding and should remain a separate theorem.

## Final formalization boundary

`HodgeCoverTheory` now fixes every geometric predicate and operation before a
cover is constructed.  `GoodHodgeCoverData T A` proves Hodge, adjoint, derived,
reflex, integral-model, unramifiedness, lattice-goodness, and embedding-goodness
statements in those fixed meanings.  The product theorem uses fixed standard
closure fields `goodLattice_prod`, `goodEmbedding_prod`, and transport along the
quasi-product equivalence; it no longer defines custom output predicates.

`ClassicalSourceRepresentationPackage` contains no final cover group, cover
datum, embedding, or adjoint equivalence.  `constructCommonClassicalCandidate`
and `constructANontrivialCandidate` construct those objects from the selected
Dynkin source.  `IsCommonClassicalCase` and `IsANontrivialCase` are exhaustive
and disjoint, and `selectClassicalCase` computes the branch from the Dynkin type.
The nontrivial `A_l` branch uses torus-isogeny surjectivity and finite kernel,
the actual PEL centralizer's reductivity, and a commutative diagram for the
definitionally constructed scalar-plus-PEL map to prove the final cover's
central-extension field.  The PEL carrier is definitionally the original
carrier; no self-equivalence is accepted as no-doubling evidence.

The remaining external boundary consists of separately named theorems indexed
by the constructed candidate:

- Deligne's universal derived-isogeny theorem;
- Hodge/adjoint and reflex-field identification;
- representation faithfulness and fixed-semantic lattice/embedding goodness;
- unramified integral-model and hyperspecial compatibility;
- common-case or two-torus/PEL central-extension identification.

Thus the Lean theorem is a fixed-semantic, load-bearing all-classical-case
construction relative to these exact source/standard interfaces.  It is not a
from-first-principles proof of those representation-theoretic and geometric
interfaces.


## Final type-faithfulness matrix (archive 49 repair)

| Informal source item | Formal declaration/field | Exact status |
|---|---|---|
| Theorem 6.4.2(1), Hodge cover and adjoint identification | `GoodHodgeCoverData.isHodgeDatum`, `adjointGroupIso`, `adjointDatum_eq` | The adjoint identification is an actual `MulEquiv`; the Hodge and datum statements remain candidate-indexed Deligne interfaces. |
| Theorem 6.4.2(2), domination of every abelian realization | `realizationGroupInst`, `derivedIsogeny`, `derivedIsogeny_spec` | Every realization and derived object has a `Group`, every map is a `MonoidHom`, and every map satisfies the one fixed `HodgeCoverTheory.IsIsogeny` predicate. |
| Theorem 6.4.2(3), reflex field | `reflexFieldCompatibility` | Equality with `ReflexComposite (ReflexField A.Datum) (ToricReflexField CoverDatum)` in the fixed `ReflexFieldObject`; not an element-valued witness. |
| Theorem 6.5.1.1(a), product/quasi-product | `HodgeQuasiProductConstruction`, `goodHodgeCover_product` | Product group/datum is an exact external interface; carrier, direct-sum form, lattice and Segre homomorphism are constructed in Lean. |
| Theorem 6.5.1.1(b), product universal isogeny | `ProductReflexAndIsogenyTheorem.productDerivedIsogeny`, `deligneUniversalIsogeny` | Actual derived-group homomorphism and fixed isogeny predicate; exact Deligne theorem interface. |
| Theorem 6.5.1.1(c), product reflex field | `ProductReflexAndIsogenyTheorem.reflexFieldCompatibility` | Actual equality of fixed reflex-field objects; exact reflex theorem interface. |
| Theorem 6.5.1.1(d), integral/hyperspecial data | product integral-model and compatibility fields | Exact integral-model theorem interface indexed by the actual product. |
| Common Dynkin case | `constructCommonClassicalCandidate`, `CommonCentralExtensionTheorem` | Actual commuting product action constructed in Lean; central-extension assertion remains exact external input. |
| Nontrivial `A_l` two-torus case | `aNontrivialCentralMap`, `ANontrivialCentralExtensionTheorem` | The theorem is tied by `diagram_commutes` to the constructed scalar-plus-PEL map and consumes surjectivity, finite kernel and PEL reductivity. No unrelated map field exists. |
| Corrected PEL refinement | `ATypePELRefinementData.PELCarrier := M` | Original carrier is used definitionally. PEL reductivity remains an exact representation-theoretic/SGA 3 boundary. |

The remaining external inputs are precisely the candidate-indexed Deligne
universal-isogeny and reflex calculations, Hodge/adjoint identification, PEL
reductivity, integral-model/hyperspecial theorems, and the common/nontrivial
central-extension theorems.
