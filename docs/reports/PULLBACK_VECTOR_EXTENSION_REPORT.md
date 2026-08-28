# Round M-CRYS 6P — the pullback of a vector extension, and the descent datum

New modules

* `RequestProject/Crystalline/FibreProductGroupObject.lean`
* `RequestProject/Crystalline/GroupSchemeFibreProduct.lean`
* `RequestProject/Crystalline/VectorExtensionPullback.lean`
* `RequestProject/Audit/VectorExtensionPullbackGuards.lean` (hostile-audit
  guards)

This round supplies **items 2 and 3** of the route sketched in
`CONTRACTED_PRODUCT_SPLIT_REPORT.md` §4.  Item 4 (effectivity of the descent
datum) remains open and is still the single general obstruction; see
`MATHLIB_GAPS.md`.

Informal sources.  B. Mazur and W. Messing, *Universal extensions and one
dimensional crystalline cohomology*, LNM 370, Ch. I (pullback of an extension
along a homomorphism of the base, functoriality of `Ext(−, K)` in the base);
W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264, Ch. I
(the projection of a vector extension is an fppf `K`-torsor, trivialised by
pulling it back along itself).  The eventual consumer inside the formalised text
is Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2 (the universal vector extension of an
abelian scheme).

## 1. The fibre product of commutative group schemes

Nothing was postulated.  The carrier of `B ×_A E` is the actual scheme-theoretic
pullback `Limits.pullback f.left g.left`; the group structure is obtained from
representability of the functor of points

```text
T ↦ {(b, e) ∈ (T ⟶ B) × (T ⟶ E) | f ∘ b = g ∘ e}
```

exactly as the torsion schemes of `RequestProject/Crystalline/TorsionScheme.lean`
are obtained.

* `RequestProject/Crystalline/FibreProductGroupObject.lean` — the categorical
  layer: `VasiuICM.fibProdSubgroup`, `VasiuICM.fibProdFunctor`,
  `VasiuICM.grpObjOfFibProdRepresentableBy`,
  `VasiuICM.isMonHom_fst_of_fibProd_representableBy` (and `…snd…`),
  `VasiuICM.fibProd_hom_ext`,
  `VasiuICM.isMonHom_of_comp_fibProd_projections`,
  `VasiuICM.isCommMonObj_of_fibProd_representableBy`.
* `RequestProject/Crystalline/GroupSchemeFibreProduct.lean` — the group scheme:
  `VasiuICM.CommGroupSchemeOver.fibProd`, its projections `fibProdFst`,
  `fibProdSnd` (actual homomorphisms), the universal property `fibProdLift`
  together with `fibProdLift_isMonHom`, the extensionality lemma
  `fibProd_hom_ext'`, and the base-change transfers
  `flat_fibProdFst`, `surjective_fibProdFst`, `lfp_fibProdFst`.

## 2. The pullback `f^*X`

`Va3.Dieudonne.Messing.MessingVectorExtension.pullbackAlong` builds, from an
extension `X` of `A` by a vector group and a homomorphism `f : B → A`, the
extension of `B` with

* total space the actual fibre product `B ×_A E`;
* projection the actual first projection — an fppf cover, *because* it is the
  base change of the fppf cover `E → A` (the three clauses are the three
  transfers above, so no hypothesis is introduced);
* kernel literally `X.ker`, included by `k ↦ (0, k)`
  (`pullbackIncl`), with the kernel clause `incl_isKernel` re-proved from the
  universal property.

Companion API: `pullbackHom` (the canonical morphism `f^*X → X`, i.e. the second
projection), `pullbackHom_comp_proj`, `pullbackIncl_comp_pullbackHom`,
`pullbackAlong_universal` (an `∃!` statement) and
`isMonHom_pullbackAlong_universal`.

`Va3.Dieudonne.Messing.VectorExtensionByGroup.pullbackAlong` is the same for an
extension with an identified locally free kernel; the kernel identification is
untouched, because the kernel group scheme is untouched.

## 3. The diagonal splits the pullback along the projection

`VectorExtensionByGroup.diagonalSection` is `e ↦ (e, e) : E → E ×_A E`.  It is a
section of the pulled-back projection (`diagonalSplitting`), and it is a
*homomorphism* (`isMonHom_diagonalSection`, `diagonalHomSplitting`).  Hence

* `pullbackAlongProj_isSplit` — every vector extension is split after the fppf
  base change along its own projection;
* `extClassLF_pullbackAlongProj` — sharper: the class of `proj^*X` in
  `Ext(E, K)` is the class of the trivial extension;
* `contractedProductQuotient_pullbackAlongProj` — consequently, for *every*
  homomorphism `φ : K → V` of locally free vector groups, the pulled-back
  extension has a contracted-product quotient **together with its round-6E
  inputs**, with no split hypothesis on `X` itself; and
* `vectorExtensionPushoutLF_pullbackAlongProj` — the pushout of the pulled-back
  extension along `φ` exists as an actual extension.

## 4. Functoriality, and the descent datum

* `pullbackMap`, `isMorphismOverLF_pullbackAlong`, `isoByLF_pullbackAlong` — a
  morphism (resp. isomorphism) of extensions of `A` induces one of the
  pullbacks, over the identity of `K`; `kerMap_pullbackMap` records that the
  induced map of kernels is unchanged.
* `extPullbackLF` — hence the actual map `f^* : Ext(A, K) → Ext(B, K)` on
  isomorphism classes, with `extPullbackLF_proj_extClassLF` restating §3.
* `pullbackCompHom` / `pullbackCompInv` — the two comparison morphisms
  `C ×_A E ⇄ C ×_B (B ×_A E)`, with `pullbackCompHom_comp_inv`,
  `pullbackCompInv_comp_hom`, `isIso_pullbackCompHom`, and
  `kerMap_pullbackCompHom` (the comparison is the identity on kernels).  Hence
  `isoByLF_pullbackAlong_comp`: `(g ≫ f)^*X ≅ g^*(f^*X)`.
* `isoByLF_pullbackAlong_congr` — pulling back along equal homomorphisms gives
  isomorphic extensions.
* `isoByLF_descentDatum` — the two pullbacks of `proj^*X` to `E ×_A E` along the
  two projections `q₁, q₂` of the cover are isomorphic as extensions with kernel
  `K`, because `q₁ ≫ proj = q₂ ≫ proj`.  This is item 3 of the §4 plan.
* `isoByLF_pullbackAlong_id`, `extPullbackLF_id` and `extPullbackLF_comp` — the
  unit and composition laws, so `Ext(−, K)` really is a contravariant functor on
  homomorphisms of the base group scheme, not merely a family of maps.

## 5. Honest scope statement

This round does **not** produce `Va3.Dieudonne.Messing.ContractedProductQuotients`
for `A` itself, and does not claim the general (non-split) contracted product.
Everything above is a statement *after* the fppf base change `E → A`, plus the
descent datum on `E ×_A E`.  Passing from there to `A` is exactly effectivity of
fppf descent for affine morphisms (Stacks 0246 with descent of affineness,
Stacks 02L5), which the pinned Mathlib does not provide.

No `sorry`, no `admit`, no new axiom; the headline declarations report exactly
`[propext, Classical.choice, Quot.sound]`.

## 6. Hostile-audit guards

`RequestProject/Audit/VectorExtensionPullbackGuards.lean` fails the build if

1. the total space of the pullback stops being the actual fibre product, its
   projection the actual first projection, or its kernel the kernel of `X`; or
   the universal property loses its uniqueness clause;
2. the fppf-cover clauses of the pulled-back projection stop being proved by the
   actual base-change lemmas of the fibre product;
3. the diagonal stops being an actual section, or stops being a homomorphism, or
   the class of the pulled-back extension stops being the trivial class;
4. the contracted-product statement after base change acquires a split
   hypothesis or loses its round-6E inputs;
5. the two comparison morphisms of a composed pullback stop being mutually
   inverse, stop inducing the identity on kernels, or the descent datum stops
   being an actual `IsoByLF`;
6. the general contracted-product input for `A`, either fppf-local-on-source
   statement, or the freeness hypothesis for locally free vector groups enters
   the dependency closure of the fppf-local statements of this round;
7. any headline declaration acquires a nonstandard axiom.
