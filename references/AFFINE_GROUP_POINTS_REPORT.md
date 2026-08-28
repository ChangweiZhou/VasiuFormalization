# Functor of points of a finite-type affine group (cluster 5, Prompt 2)

Date: 2026-08-09.  Toolchain `leanprover/lean4:v4.28.0`, Mathlib as pinned.

New file: `RequestProject/Concrete/AffineGroupPoints.lean` (imports only
`RequestProject/Concrete/AffineGroupHopf.lean`, which imports only Mathlib).

## 1. Points

For `G : AffineGroupHopf k` and a commutative `k`-algebra `A`,

```lean
def Points (G : AffineGroupHopf.{u, v} k) (A : Type w) [CommRing A] [Algebra k A] :=
  G.Coord →ₐ[k] A
```

`Points` is a `def`, not an abbreviation, precisely so that the convolution
group structure does not collide with Mathlib's composition monoid on
`A →ₐ[R] A`.  Coercion to functions, `ext`, `toAlgHom`/`ofAlgHom` and the
underlying linear map are provided.

## 2. The group structure is proved, not assumed

* multiplication: `(f * g) = m_A ∘ (f ⊗ g) ∘ Δ`, built as
  `(Algebra.TensorProduct.lift f g …).comp (Bialgebra.comulAlgHom k O(G))`, so
  the product of two algebra maps is again an algebra map by construction;
* unit: `algebraMap ∘ ε`;
* inverse: `f ∘ S`.

`toConv_coordLinearMap_mul` identifies this product with Mathlib's convolution
product on `WithConv (O(G) →ₗ[k] A)`; the group axioms are then *derived* from
the convolution semiring (coassociativity, counit laws) and from the antipode
axiom.  `Group (G.Points A)` is installed only after those proofs.  No group law
is a field of `AffineGroupHopf`.

### A Hopf-algebra theorem that had to be proved

Inversion needs `f ∘ S` to be an algebra map, i.e. the antipode of a
*commutative* Hopf algebra must be multiplicative.  The pinned Mathlib has only
`HopfAlgebra.antipode_one`; there is no `antipode_mul` and no `antipodeAlgHom`
(see `AFFINE_GROUP_HOPF_API_AUDIT.md` §2).  It is therefore proved here:

* `AffineGroupPoints.mulCoalgHom` — multiplication `A ⊗ A → A` of a commutative
  bialgebra as a coalgebra homomorphism (the bialgebra axioms in bundled form);
* `AffineGroupPoints.antipode_mul` — in the convolution monoid of linear maps
  `A ⊗ A → A`, `S ∘ m` is a left inverse of `m` and `m ∘ (S ⊗ S)` a right
  inverse, hence they coincide;
* `AffineGroupPoints.antipodeAlgHom` — the antipode as an `AlgHom`.

## 3. Naturality

* `Points.mapAlg G φ : G.Points A →* G.Points B` for `φ : A →ₐ[k] B`, with both
  functor laws (`mapAlg_id`, `mapAlg_comp`).
* Categorical packaging *was* practical after all:
  `AffineGroupHopf.pointsFunctor G : CommAlgCat.{w} k ⥤ GrpCat.{max v w}`, plus
  `Hom.pointsNatTrans` for the natural transformation induced by a morphism of
  affine groups.

## 4. Morphisms induce point maps

`Hom.pointsMap φ : G.Points A →* H.Points A` for `φ : Hom G H`.  Orientation:
`φ` is the coordinate map `O(H) → O(G)`, so on points it goes `G(A) → H(A)`;
`pointsMap_id` and `pointsMap_comp` are proved, the latter with the contravariant
composition of `Hom.comp`.

## 5. Affine group versus abstract group of points

`basePoints G = G.Points k` and, over ℚ, `rationalPoints G = G.Points ℚ`.  The
module docstring states prominently that these are *derived* abstract groups:
`G(ℚ)` does not determine `G`, and a homomorphism `G(ℚ) → H(ℚ)` is not a
morphism of algebraic groups.  This is exactly the confusion recorded in
`GLOBAL_SOURCE_TYPE_CENSUS.md` for the Hodge layer.

## 6. Nontrivial example

`𝔾ₘ` over ℚ, coordinate algebra `ℚ[T, T⁻¹]` with Mathlib's Hopf structure — not
an invented toy:

* `AffineGroupPoints.twoPoint` — the rational point `T ↦ 2`;
* `twoPoint_mul_twoPoint_T : (twoPoint * twoPoint) (T 1) = 4`, i.e. the
  convolution product really is multiplication of units;
* `exists_ne_one_points_multiplicativeGroup : ∃ g : (multiplicativeGroup ℚ).Points ℚ, g ≠ 1`.

## 7. Verification

```text
lake build RequestProject.Concrete.AffineGroupPoints  → success, no warnings
bash scripts/run_semantic_gates.sh                    → gates: PASS
AUDIT/gate_report.md                                  → 0 violations / 0 warnings / 113 informational
panic scan of AUDIT/build.log                         → no match
lake build                                            → success
```

The cluster-5 gate guard was extended: it now also requires `Points`, the
`Group` instance on `Points`, `antipode_mul` and the nontriviality witness to
exist.

## 8. Chain now available

```text
commutative finite-type Hopf algebra
  → affine-group object (AffineGroupHopf)
  → group-valued points (Points, Group instance, pointsFunctor)
  → nontrivial example (𝔾ₘ(ℚ) ∌ only 1)
```

No Moonen endpoint was added or strengthened; no blueprint layer was migrated in
this prompt.
