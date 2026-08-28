# Hopf ideals, closed subgroups and schematic closure — feasibility audit

Audit only. No implementation is committed in this round.

Scope: what is required to stop representing a closed subgroup / schematic
closure by a bare `Set`, and to represent it instead by the Hopf-algebraic
object it actually is, on top of
`RequestProject/Concrete/AffineGroupHopf.lean`.

Every Mathlib name quoted below was checked against the pinned toolchain
(Lean `4.28.0`, Mathlib `8f9d9cf`), and every candidate definition in §3 was
elaborated in that environment before being written down.

---

## 1. The defect

`RequestProject/Conditional/AffineAmalgamatedGroup.lean`:

```lean
structure AmalgamatedEmbeddingClosureData … where
  AmbientGL        : Type uA
  embedding        : E.DescendedAffineGroup → AmbientGL
  GenericGroup     : Type uA
  genericFibre     : E.DescendedAffineGroup → GenericGroup
  SchematicClosure : Set AmbientGL
  groupImage       : Set AmbientGL := Set.range embedding
  closureMinimality : SchematicClosure ⊆ groupImage
  flatGenericDensity : groupImage ⊆ SchematicClosure
```

and, identically, `VasiuAE3ActualSourceData.SchematicClosure : Set AmbientGL`.

The consequence, already recorded by the census
(`RequestProject/Audit/SourceTypeCensus.lean`, status
`SOURCE_INDEXED_BUT_UNDER_TYPED`), is that
`amalgamatedGroup_eq_schematicClosure` is an equality of *subsets of a bare
type* obtained by `Set.Subset.antisymm` from two assumed inclusions. It is not
an equality of group schemes, and the two inclusions carry none of the
mathematics (flatness, generic density, minimality among closed subschemes)
that makes the statement true in the source.

A `Set AmbientGL` is not an acceptable final implementation, for three
independent reasons:

1. it has no scheme structure, so "closed subscheme" and "flat over the base"
   are not expressible;
2. it has no group structure compatible with the ambient group, so "closed
   *subgroup*" is not expressible;
3. over a non-reduced or non-integral base the scheme-theoretic closure is
   strictly finer than the set-theoretic image, so the two notions the source
   distinguishes are conflated.

---

## 2. Mathlib coverage: what exists and what is absent

### 2.1 Absent (verified by search over the pinned Mathlib source tree)

| notion | searched for | result |
| --- | --- | --- |
| Hopf ideal | `HopfIdeal`, `Hopf ideal` | **no occurrence anywhere in Mathlib** |
| bialgebra ideal / coideal | `BialgIdeal`, `Coideal`, `coideal`, `CoalgebraIdeal` | **absent** |
| sub-coalgebra / sub-bialgebra / Hopf subalgebra | `Subcoalgebra`, `Subbialgebra`, `HopfSubalgebra` | **absent** |
| quotient coalgebra / bialgebra / Hopf algebra | `Coalgebra` instance on `A ⧸ I` | **absent** |
| kernel of a coalgebra/bialgebra map | `CoalgHom.ker`, `BialgHom.ker` | **absent** |
| affine group scheme | `AffineGroupScheme`, `GroupScheme` | **absent**; `Mathlib/AlgebraicGeometry/Group/` contains only `Smooth.lean` |
| finite type of a tensor product of algebras | `Algebra.FiniteType` + `TensorProduct` | **absent** |

So there is no packaged Hopf-ideal API, confirming the earlier feasibility
finding. Everything in §3 has to be built.

### 2.2 Present and usable

| need | pinned Mathlib declaration |
| --- | --- |
| ideals, quotient ring | `Ideal`, `Ideal.Quotient.mk`, `Ideal.Quotient.mk_surjective` |
| quotient as an algebra | the `Algebra k (A ⧸ I)` instance (verified by `inferInstance`) |
| quotient algebra maps | `Ideal.Quotient.mkₐ`, `Ideal.Quotient.liftₐ`, `Ideal.Quotient.factorₐ`, `Ideal.quotientKerAlgEquivOfSurjective` |
| kernel of an algebra map as an ideal | `RingHom.ker f` (verified to typecheck as `Ideal A` for `f : A →ₐ[k] B`) |
| right exactness of `⊗` | `TensorProduct.map_surjective`, `LinearMap.lTensor_surjective`, `LinearMap.rTensor_surjective`, `TensorProduct.rTensor_exact`, `TensorProduct.lTensor_exact` (`Mathlib/LinearAlgebra/TensorProduct/RightExactness.lean`) |
| tensoring with a quotient | `TensorProduct.tensorQuotientEquiv`, `TensorProduct.quotTensorEquivQuotSMul` (`Mathlib/LinearAlgebra/TensorProduct/Quotient.lean`) |
| restriction of scalars for the subtype map | `Submodule.restrictScalars`, `Submodule.subtype` |
| Hopf/bialgebra core | `HopfAlgebra`, `Bialgebra`, `Coalgebra.comul`, `Coalgebra.counit`, `HopfAlgebra.antipode`, `BialgHom` (`→ₐc[k]`), `BialgEquiv` |
| affine scheme-theoretic image | `AlgebraicGeometry.specTargetImageIdeal` (`= RingHom.ker` of the corresponding ring map), `specTargetImage`, `specTargetImageRingHom`, `specTargetImageFactorization`, `Scheme.Hom.image` (`IdealSheaf/Subscheme.lean`) |
| scheme-theoretic dominance | `AlgebraicGeometry.IsSchemeTheoreticallyDominant` (`Morphisms/SchemeTheoreticallyDominant.lean`) |
| flatness | `Module.Flat`, `AlgebraicGeometry.Flat`, `Morphisms/FlatDescent.lean` |

The project already contributes two facts absent from Mathlib that the closed
subgroup theory needs:

* `VasiuICM.bialgHom_comp_antipode` — a bialgebra map between Hopf algebras
  commutes with the antipodes;
* `VasiuICM.AffineGroupPoints.antipode_mul` / `antipodeAlgHom` — the antipode of
  a *commutative* Hopf algebra is an algebra map.

---

## 3. Minimal local Hopf-ideal library

### 3.1 Candidate definition (elaborates in the pinned environment)

```lean
open TensorProduct

structure HopfIdeal (k A : Type*) [CommRing k] [CommRing A] [HopfAlgebra k A] where
  toIdeal : Ideal A
  comul_mem : ∀ a ∈ toIdeal, Coalgebra.comul (R := k) a ∈
    (LinearMap.range (TensorProduct.map ((toIdeal.restrictScalars k).subtype)
        (LinearMap.id (R := k) (M := A))) ⊔
      LinearMap.range (TensorProduct.map (LinearMap.id (R := k) (M := A))
        ((toIdeal.restrictScalars k).subtype)))
  counit_zero  : ∀ a ∈ toIdeal, Coalgebra.counit (R := k) a = 0
  antipode_mem : ∀ a ∈ toIdeal, HopfAlgebra.antipode (R := k) a ∈ toIdeal
```

Notes fixed by the probe, which is why the syntax is not the naive one:

* `Ideal.subtype` is `A`-linear (`I : Submodule A A`), so `TensorProduct.map`
  would try to tensor over `A`. The `k`-linear subtype must be obtained as
  `(I.restrictScalars k).subtype`. This is the single most likely source of a
  failed first implementation.
* `Δ(I) ⊆ I ⊗ A + A ⊗ I` is stated as membership in the *join of the two
  ranges* rather than as a `Submodule.span`, because `I ⊗ A → A ⊗ A` is not
  injective without flatness of `I`; the range formulation is the correct one
  and is exactly what the quotient construction needs.
* `counit_zero` is `ε(I) = 0`, i.e. the subgroup contains the identity
  section. Dropping it gives a "Hopf ideal" whose quotient has no counit.
* `antipode_mem` is `S(I) ⊆ I`. For a *commutative* Hopf algebra `S` is an
  algebra map (project lemma `antipodeAlgHom`), so this is `I.map antipodeAlgHom ≤ I`
  and is often automatic from the other two — that should be checked before
  the field is kept, exactly as `bialgHom_comp_antipode` made an antipode field
  unnecessary on `AffineGroupHopf.Hom`.

### 3.2 Lemmas required to build the quotient Hopf algebra

Write `π = Ideal.Quotient.mkₐ k I : A →ₐ[k] A ⧸ I` and
`π₂ = TensorProduct.map π.toLinearMap π.toLinearMap`.

1. `hopfIdeal_comul_factors` : `π₂ ∘ Δ` kills `I`, i.e.
   `∀ a ∈ I, π₂ (Δ a) = 0` — this is precisely `comul_mem` plus
   `TensorProduct.map` of a map killing `I` on either side.
2. `HopfIdeal.comul` : `A ⧸ I →ₗ[k] (A ⧸ I) ⊗[k] (A ⧸ I)`, by
   `Submodule.liftQ` / `Ideal.Quotient.lift` applied to `π₂ ∘ Δ` with (1).
3. `HopfIdeal.counit` : `A ⧸ I →ₗ[k] k`, by the same lift using `counit_zero`.
4. `Coalgebra (A ⧸ I)`: coassociativity and the counit laws transported along
   the *surjection* `π`. Each is an equality of maps out of `A ⧸ I`, so it
   suffices to check it after precomposition with `π`, where it becomes the
   corresponding law in `A` pushed through `π₂` / `π₃`. The needed surjectivity
   facts are `Ideal.Quotient.mk_surjective` and `TensorProduct.map_surjective`
   (both verified present; the latter takes the two surjectivity hypotheses as
   the only explicit arguments).
5. `Bialgebra k (A ⧸ I)`: `counit_one`, `counit_mul`, `comul_one`, `comul_mul`,
   all again by surjectivity of `π`.
6. `HopfAlgebra k (A ⧸ I)`: antipode `S̄` induced by `antipode_mem`, plus the
   two convolution identities, once more by surjectivity of `π`.
7. `HopfIdeal.mkBialgHom : A →ₐc[k] A ⧸ I` — the quotient map as a bialgebra
   map; by construction of (2)–(6) all its compatibilities are `rfl`-level.

Realistic size: (1)–(3) are short; (4)–(6) are the bulk, roughly one lemma per
Hopf axiom, each a "check after a surjection" argument. Estimated 300–500
lines, no new mathematics, no Mathlib gap other than the missing definitions
themselves.

### 3.3 Closed subgroup object

```lean
structure ClosedSubgroup (G : AffineGroupHopf k) where
  hopfIdeal : HopfIdeal k G.Coord
```

with

* `ClosedSubgroup.toAffineGroupHopf : ClosedSubgroup G → AffineGroupHopf k`,
  coordinate algebra `G.Coord ⧸ I`. **Finite type is free here**: a quotient of
  a finite-type algebra is finite type, so unlike the AE.3 equalizer this
  construction does *not* acquire a finite-type obstruction. (Mathlib:
  `Algebra.FiniteType.of_surjective`.)
* `ClosedSubgroup.inclusion : AffineGroupHopf.Hom H.toAffineGroupHopf G`, which
  in the contravariant convention is `mkBialgHom` — orientation is automatic
  and cannot be got wrong.
* `ClosedSubgroup.points_injective` : for every commutative `k`-algebra `A`,
  the induced map `H.Points A → G.Points A` is injective, because `π` is
  surjective. This is the theorem that makes "subgroup" mean something, and it
  is what the current `Set` formulation is a degenerate shadow of.

### 3.4 Intersection

`I ⊔ J` (the ideal sum) is the ideal of the scheme-theoretic intersection.
Required lemmas:

* `HopfIdeal.sup : HopfIdeal k A → HopfIdeal k A → HopfIdeal k A` — the three
  closure conditions pass to `I ⊔ J` because each is stated by membership in a
  submodule that is monotone in the ideal; the only real content is
  `Δ(I ⊔ J) ⊆ (I ⊔ J) ⊗ A + A ⊗ (I ⊔ J)`, which follows from `Submodule.sup_le`
  and monotonicity of `LinearMap.range (map ι id)` in `ι`.
* `ClosedSubgroup.inf` and `points_inf : (H ⊓ H').Points A = H.Points A ⊓ H'.Points A`
  as sets inside `G.Points A`.

A `SemilatticeInf` / `CompleteLattice` instance on `ClosedSubgroup G` is
plausible but should not be attempted in the first pass.

### 3.5 Kernel of a morphism of affine groups

For `φ : AffineGroupHopf.Hom G H`, i.e. `φ : H.Coord →ₐc[k] G.Coord`, the
kernel of `G → H` is the closed subgroup of `G` cut out by

```lean
kernelIdeal φ : Ideal G.Coord := Ideal.span (φ '' (RingHom.ker (counit : H.Coord →ₐ[k] k)))
```

i.e. the ideal generated by the image of the *augmentation ideal* of `H.Coord`.
Mathlib has no `augmentation ideal` for bialgebras (searched: absent), so the
augmentation ideal must be introduced as `RingHom.ker (counitAlgHom)` — the
project's `AffineGroupHopf.counitAlgHom` already provides the algebra map.

Required lemmas:

* `augmentationIdeal_isHopfIdeal` — the augmentation ideal of any commutative
  Hopf algebra is a Hopf ideal (this is the trivial subgroup; it is also the
  cheapest non-vacuity test for §3.1);
* `kernelIdeal_isHopfIdeal`;
* `mem_kernel_points_iff : g ∈ (kernel φ).Points A ↔ φ.pointsMap g = 1`, the
  statement that makes the name "kernel" honest. The project already has
  `Hom.pointsMap` and its functoriality, so this is stateable today.

---

## 4. Schematic closure: which notion is needed

> **Correction notice (this round).**  An earlier version of this section
> asserted, for a general integral base, that
>
> ```text
> O(GL_R)/I is R-torsion-free, hence R-flat.
> ```
>
> **That implication is false** over a general integral domain, and the section
> below has been rewritten because of it.  The full correction, with the source
> quotation and the exact obstruction, is
> `SCHEMATIC_CLOSURE_FEASIBILITY_CORRECTION.md`.

### 4.0 What the source actually says

Vasiu, `arXiv-math0307098v1`, §4.3.7, Remark 3) — verbatim:

> Let $R_0$ be an integral ring and let $M_{R_0}$ be a free $R_0$-module of
> finite rank.  Let $\mathcal K_0$ be the field of fractions of $R_0$ and let
> $G_{\mathcal K_0}$ be a subgroup of $GL(M\otimes\mathcal K_0)$.  It is not
> always true (cf. [BT, 3.2.15]) that the Zariski closure $G_{R_0}$ of
> $G_{\mathcal K_0}$ in $GL(M_{R_0})$ is a group subscheme of $GL(M_{R_0})$.
> However, $G_{R_0}$ is a group subscheme of $GL(M_{R_0})$ if it is a flat
> scheme over $R_0$.

and, for the reductivity statement, in the same remark:

> To show that $H_R$ is a reductive group scheme over $R$, we need to check two
> things:
> a) that $H_R$ is flat over $R$ (and so a group subscheme of $GSp(M,\psi)$);
> b) that the fibres of $H_R$ over $\mathrm{Spec}(R)$ are reductive groups (over
> fields).
> Simple arguments at the level of tangent spaces and of reduction to the case
> $R$ noetherian, show that a) follows from b).

Three consequences, all of which the earlier version of this section violated:

1. the Zariski closure of a generic-fibre subgroup **need not be a group
   subscheme** at all;
2. flatness is a **separate requirement**, not a corollary of the construction;
3. Vasiu obtains flatness from **reductivity of the fibres** (a tangent-space
   argument), *never* from torsion-freeness.

### 4.1 The counter-principle: torsion-free does not imply flat

Over a domain `R`, a flat module is torsion-free, and the converse holds when
`R` is a Prüfer domain — in particular for a PID or a DVR.  It **fails** for
general noetherian local integral rings, which is exactly the class of bases in
§4.3.6 3) and §4.3.7 3)–5') (noetherian reduced faithfully flat local
`O`-algebras, their strict henselizations, quotients by intersections of
codimension-zero primes, completions).  The standard witness: over
`R = k[x, y]` the ideal `m = (x, y)` is torsion-free as an `R`-module (it is a
submodule of the domain `R`) but is not flat, since
`Tor_1^R(R/m, m) ≠ 0`.  `Spec R` here has dimension `2`, and Vasiu's bases are
not assumed one-dimensional.

So the following inference, which the earlier text made, is invalid:

```text
R integral + quotient torsion-free  ⇒  quotient flat.        (FALSE)
```

The correct statement, and the only one used below, is:

```text
For the schematic closure of a generic-fibre subgroup, contraction of the
generic ideal gives a quotient that injects into its generic fibre and is
therefore torsion-free over a domain; this does not imply flatness over the
general bases in Vasiu §4.3.6–4.3.7.
```

### 4.2 The four candidate notions

| notion | Hopf-algebraic form | adequate here? |
| --- | --- | --- |
| set-theoretic closure of the image of points | `closure (Set.range embedding)` in a topological space, or the current bare `Set` | **no** — carries no scheme structure and forgets nilpotents |
| scheme-theoretic image | `Spec (O(GL) ⧸ ker(O(GL) → O(G)))`, Mathlib's `specTargetImageIdeal` | correct notion, but stated for a morphism *of schemes*, not for a subgroup of the generic fibre |
| Zariski/schematic closure of a generic-fibre subgroup | `I = ker (O(GL_R) → O(GL_K) ⧸ J)` where `J ⊆ O(GL_K)` is the ideal of the generic subgroup, `K = Frac R` | the object Vasiu forms — but **not automatically a group subscheme** |
| *flat* closure of a generic-fibre subgroup | the same `I`, **together with a proof that `O(GL_R)/I` is `R`-flat** | this is what the source needs; flatness is an extra theorem |

### 4.3 The Hopf-ideal contraction obstruction, exactly

Setting.  `R` an integral domain, `S = R \ {0}`, `K = Frac R`,
`A` a commutative Hopf `R`-algebra, `A_K := A ⊗_R K = S⁻¹A`, `ι : A → A_K`,
`J ⊆ A_K` a Hopf ideal, and

```text
I := ι⁻¹(J).
```

**Automatic (no flatness, no tensor exactness).**

* `I` is an ordinary ideal of `A` — it is the preimage of an ideal under a ring
  map.
* `A/I → A_K/J` is injective, by construction of `I` as a contraction.
* If `A` is `R`-torsion-free then `ι` is injective and `A/I` is `R`-torsion-free
  (it is a submodule of the `K`-vector space `A_K/J`).  **This is where the
  argument stops**; it does *not* continue to flatness.
* **Counit.** `ε_K ∘ ι = (R → K) ∘ ε_R`.  For `a ∈ I` we get
  `(R → K)(ε_R a) = ε_K(ι a) = 0`, and `R → K` is injective, so `ε_R(a) = 0`.
  So `ε(I) = 0` **contracts formally**; it needs only injectivity of `R → K`,
  and no tensor exactness whatsoever.
* **Antipode.** `S_K ∘ ι = ι ∘ S_R` (naturality of the antipode under base
  change/localization).  For `a ∈ I`, `ι(S_R a) = S_K(ι a) ∈ J`, hence
  `S_R a ∈ ι⁻¹(J) = I`.  So `S(I) ⊆ I` **contracts formally**, with no
  hypothesis at all.

**Not automatic.**

```text
Δ_R(I) ⊆ I ⊗_R A + A ⊗_R I.
```

Write `N ⊆ A ⊗_R A` for the sum of the ranges of `I ⊗_R A → A ⊗_R A` and
`A ⊗_R I → A ⊗_R A`, and `N_K ⊆ A_K ⊗_K A_K` for the analogous submodule built
from `J`.  For `a ∈ I` the generic hypothesis gives only

```text
(ι ⊗ ι)(Δ_R a) ∈ N_K,
```

i.e. membership *after tensoring with `K`*.  Descending it needs exactly three
statements, and only the third is problematic:

1. **Injectivity of the comparison map** `A ⊗_R A → A_K ⊗_K A_K`.  This map is
   the localization map `A ⊗_R A → S⁻¹(A ⊗_R A)`, so it is injective iff
   `A ⊗_R A` is `R`-torsion-free.  For the ambient `GL_M` this is fine, because
   `O(GL_M)` is `R`-free, hence so is `O(GL_M) ⊗_R O(GL_M)`.
2. **Localization of the target submodule**: `S⁻¹N = N_K`.  This holds, because
   localization is exact and commutes with sums of ranges.
3. **Denominator saturation of `N` in `A ⊗_R A`** — the actual gap:

   ```text
   N = N_K ∩ (A ⊗_R A),  equivalently
   ∀ s ∈ S, ∀ x ∈ A ⊗_R A,  s · x ∈ N  ⇒  x ∈ N,  equivalently
   (A ⊗_R A)/N ≅ (A/I) ⊗_R (A/I) is S-torsion-free.
   ```

   From (1) and (2), `(ι ⊗ ι)(Δ_R a) ∈ N_K = S⁻¹N` gives only `s·Δ_R a ∈ N` for
   *some* `s ∈ S`.  Concluding `Δ_R a ∈ N` is precisely the saturation
   statement.

So the theorem that would be needed is:

> **(Comparison / denominator-saturation theorem.)**  With the notation above,
> if `(A/I) ⊗_R (A/I)` is `S`-torsion-free, then `Δ_R(I) ⊆ I ⊗_R A + A ⊗_R I`,
> and therefore `I` is a Hopf ideal of `A`.

and the honest remark about it is that `A/I` being `R`-torsion-free does **not**
give this: a tensor product of torsion-free modules over a general domain need
not be torsion-free.  It *does* follow if `A/I` is `R`-**flat**, since then
`(A/I) ⊗_R (A/I)` is flat and hence torsion-free.  In other words the route is
circular unless flatness is proved first, which is exactly Vasiu's §4.3.7 3)
warning: flatness is the separate requirement, and he derives it from
reductivity of the fibres, not from torsion-freeness.

**Consequence for naming.**  The contraction `I` must not be given the type
`HopfIdeal` until all three conditions (`comul_mem`, `counit_zero`,
`antipode_mem`) are proved.  Two of them contract formally; the comultiplication
one does not.

### 4.4 The corrected target statement

> Let `R` be a noetherian integral domain with fraction field `K` as in Vasiu
> §4.3.6 3) / §4.3.7 3), `G = Spec O(GL_R)` the ambient affine group over `R`
> with `O(GL_R)` `R`-free, and `J ⊆ O(GL_R) ⊗_R K` a Hopf ideal defining a
> closed subgroup of the generic fibre.  Put `I := ι⁻¹(J)`.  Then:
> (a₀) `I` is an ideal, `ε(I) = 0` and `S(I) ⊆ I` — proved;
> (a₁) `Δ(I) ⊆ I ⊗ A + A ⊗ I` — **open**, equivalent to the saturation
>      statement of §4.3, and hence to a form of flatness;
> (b) `O(GL_R)/I` is `R`-flat — **open**, and by §4.3.7 3) it is what makes the
>     closure a group subscheme at all;
> (c) `(O(GL_R)/I) ⊗_R K ≅ (O(GL_R) ⊗_R K)/J` — exact localization, available;
> (d) minimality among `R`-flat closed subgroup schemes with the prescribed
>     generic fibre — **open**, the real theorem;
> (e) reductivity of the fibres — **open**, and in the source this is what
>     *implies* (b), not the other way round.

Replacing `SchematicClosure : Set AmbientGL` by a closed-subgroup object is
therefore blocked on (a₁), (b), (d), (e), and **no public migration should be
attempted before those have a source-faithful statement**.  The parts that are
not blocked are exactly the ones with no generic fibre in them: Hopf ideals and
closed subgroups of an already-defined affine group.

---

## 5. Cost summary and the 5A / 5B split

Cluster 5 splits into an implementable half and a blocked half.  See
`ARCHITECTURE_INVERSION_CLUSTER_5_SELECTION.md` for the selection and
`SCHEMATIC_CLOSURE_FEASIBILITY_CORRECTION.md` for the reasoning.

### Cluster 5A — implementable now

| item | new declarations | difficulty | Mathlib gap |
| --- | --- | --- | --- |
| `HopfIdeal` + quotient Hopf algebra (§3.1–3.2) | ~15 | medium, mechanical (surjectivity transport) | definitions absent, all tools present |
| `ClosedSubgroup`, inclusion, injectivity on points (§3.3) | ~6 | easy on top of the above | — |
| intersection (§3.4) | ~4 | easy | — |
| augmentation ideal + kernel (§3.5) | ~6 | medium | augmentation ideal absent |

Nothing in 5A involves a generic fibre, a contraction or a flatness hypothesis.

### Cluster 5B — a later source theorem, not mechanical

| item | status |
| --- | --- |
| Hopf-ideal contraction/descent (§4.3, condition (a₁)) | **open**; equivalent to a saturation/flatness statement |
| flatness of the closure (§4.4(b)) | **open**; a separate requirement per §4.3.7 3) |
| compatibility with the generic fibre (§4.4(c)) | available (exact localization), but only meaningful once (a₁)/(b) hold |
| fibre reductivity (§4.4(e)) and minimality (§4.4(d)) | **open**; Vasiu's actual argument, tangent spaces and reduction to the noetherian case |

5B must not be described as mechanical: it is the mathematics of §4.3.7, not a
transport along a surjection.
