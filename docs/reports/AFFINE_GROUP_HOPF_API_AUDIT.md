# Pinned-Mathlib API audit for the affine-group Hopf carrier

Date: 2026-08-09.  Toolchain `leanprover/lean4:v4.28.0`; Mathlib as pinned in
`lake-manifest.json` (`8f9d9cff6bd728b17a24e163c9402775d9e6a365`).

Everything below was **elaborated against that Mathlib**, not recalled.  Where a
declaration turned out to be absent, that is stated explicitly, and the file
`RequestProject/Concrete/AffineGroupHopf.lean` was written accordingly.

---

## 1. Declarations that exist and are actually used

| declaration | exact pinned signature (abridged) | used for |
| --- | --- | --- |
| `HopfAlgebra R A` | `(R A) [CommSemiring R] [Semiring A] : Type` | the Hopf field of the carrier |
| `HopfAlgebraStruct.antipode` | `antipode (R) : A →ₗ[R] A` (exported as `HopfAlgebra.antipode`) | inversion |
| `HopfAlgebra.mul_antipode_rTensor_comul` | `mul' R A ∘ₗ (antipode R).rTensor A ∘ₗ comul = Algebra.linearMap R A ∘ₗ counit` | antipode axiom |
| `HopfAlgebra.mul_antipode_lTensor_comul` | dual form with `lTensor` | antipode axiom |
| `HopfAlgebra.mul_antipode_{r,l}Tensor_comul_apply` | pointwise forms | convolution lemmas |
| `Bialgebra R A` | `class … extends Algebra R A, Coalgebra R A` | **note**: the `Algebra` instance is *part of* `HopfAlgebra`, so the carrier must not also carry a separate `Algebra` field (that would be a diamond) |
| `Bialgebra.comulAlgHom` | `A →ₐ[R] A ⊗[R] A` | the group law as an algebra map |
| `Bialgebra.counitAlgHom` | `A →ₐ[R] R` | the identity section |
| `CoalgebraStruct.comul / counit` | `A →ₗ[R] A ⊗[R] A`, `A →ₗ[R] R` | Hopf data |
| `BialgHom R A B`, notation `A →ₐc[R] B` | `structure … extends A →ₗc[R] B, A →* B` | morphisms of affine groups (contravariant) |
| `BialgHom.id`, `BialgHom.comp`, `BialgHom.ext` | `id : A →ₐc[R] A`; `comp : (B →ₐc C) → (A →ₐc B) → (A →ₐc C)`; `@[ext]` | `id` / `comp` / `ext` of the affine-group category |
| `BialgEquiv R A B` | `(R) [CommSemiring R] (A B) …` | isomorphisms (available; used in later rounds) |
| `BialgHomClass.toAlgHom{Class}`, `CoalgHomClass.counit_comp`, `CoalgHomClass.map_comp_comul` | class-level coercions and compatibilities | the antipode-compatibility proof |
| `Algebra.FiniteType R A` | `class … : Prop where out : (⊤ : Subalgebra R A).FG` | the finite-type field; `Algebra.FiniteType.out` gives the finite generating set |
| `Subalgebra.FG` | `∃ s : Finset A, Algebra.adjoin R ↑s = ⊤` | `exists_finset_adjoin_eq_top` |
| `WithConv`, `toConv`, `ofConv`, `toConv_injective` | `Mathlib/Algebra/WithConv.lean` | convolution type synonym |
| `LinearMap.convMul`, `convOne`, `convSemiring`, `convRing`, `convMul_apply`, `convOne_apply` | convolution (semi)ring on `WithConv (C →ₗ[R] A)` | the monoid in which the antipode argument takes place |
| `LinearMap.algHom_comp_convMul_distrib` | `h.toLinearMap ∘ₗ (f*g).ofConv = ((h∘f) * (h∘g)).ofConv` for `h : A →ₐ[R] B` | left convolution inverse |
| `LinearMap.convMul_comp_coalgHom_distrib` | `(f*g).ofConv ∘ₗ h = ((f∘h) * (g∘h)).ofConv` for `h : B →ₗc[R] C` | right convolution inverse |
| `HopfAlgebra.instHopfAlgebra` on `R` itself | `HopfAlgebra R R` | the trivial affine group `Spec k` |
| `LaurentPolynomial.instHopfAlgebra` | `(R A) [CommSemiring R] [Semiring A] [HopfAlgebra R A] → HopfAlgebra R (LaurentPolynomial A)` | `𝔾ₘ` over an arbitrary base |
| `Algebra.FiniteType k (LaurentPolynomial k)` | found by instance search | finite type of `𝔾ₘ` |
| `TensorProduct` Hopf instance | `HopfAlgebra S (B ⊗[R] A)` (noncomputable), `TensorProduct.antipode_def` | products (not yet packaged, see §3) |
| `HopfAlgebra.ofAlgHom` | builds `HopfAlgebra R A` from an antipode given as an `AlgHom` | reserved for future examples |
| `MonoidAlgebra.instHopfAlgebra` | `HopfAlgebra R (MonoidAlgebra R G)` for a group `G` | constant/diagonalizable groups |
| `CommAlgCat R`, `GrpCat` | `CommAlgCat : (R) [CommRing R] → Type`, `GrpCat : Type` | optional categorical packaging (Prompt 2 §3) |

## 2. Declarations that are **absent** in the pinned Mathlib

Verified absent by `#check` / `exact?` / instance search failure:

* **A convolution group structure on `A →ₐ[k] B`.**  Mathlib has the convolution
  *ring* on `WithConv (C →ₗ[R] A)` only; nothing says algebra homomorphisms are
  closed under it or that the antipode supplies inverses.  This is the content
  of `RequestProject/Concrete/AffineGroupPoints.lean`.
* **Anti-multiplicativity of the antipode.**  The module docstring of
  `Mathlib/RingTheory/HopfAlgebra/Basic.lean` mentions
  `antipode (a*b) = antipode b * antipode a`, but the pinned file contains only
  `antipode_one`, `counit_antipode` and the two axioms; there is *no* lemma
  `antipode_mul` and no `antipodeAlgHom`.  It therefore had to be proved locally
  (`VasiuICM.AffineGroupPoints.antipodeAlgHom`).
* **Antipode compatibility of a `BialgHom`.**  Absent; proved locally as
  `VasiuICM.bialgHom_comp_antipode`, which is why no antipode-compatibility
  proof field was added to the morphism type.
* **`Algebra.FiniteType` of a tensor product.**  `Algebra.FiniteType` has
  `of_surjective`, `equiv`, `trans`, polynomial and `MvPolynomial` instances,
  but no `A ⊗[k] B` instance and no base-change lemma; instance search fails.
  Consequently the product of two affine groups is *not* packaged in this round.
* **Hopf ideals, quotient Hopf algebras, kernels of Hopf maps, group schemes,
  schematic closure, reductivity.**  Absent (`Mathlib/AlgebraicGeometry/Group/`
  contains only `Smooth.lean`).  See
  `HOPF_IDEAL_AND_CLOSED_SUBGROUP_FEASIBILITY.md`.

## 3. Consequences for the design

1. The carrier must **not** carry an `Algebra k Coord` field: `HopfAlgebra`
   already contains it through `Bialgebra`.  Instance-implicit structure fields
   (`[commRingCoord : CommRing Coord]`, `[hopfCoord : HopfAlgebra k Coord]`,
   `[finiteTypeCoord : Algebra.FiniteType k Coord]`) resolve correctly, later
   fields seeing earlier ones as instances; this was checked by elaboration.
2. The morphism type is exactly `H.Coord →ₐc[k] G.Coord`; antipode
   compatibility is a theorem, not a field.
3. `𝔾ₘ` is available over an arbitrary commutative base with no new Hopf
   construction, so the mandatory nontrivial example needed no bespoke Hopf
   algebra.
4. Products and closed subgroups are deferred: the first needs a finite-type
   tensor lemma, the second a Hopf-ideal layer.  Both are named as missing
   theorems rather than assumed.
