# AE.3 affine-descent layer: Hopf-representability migration audit

Date: 2026-08-09.  Scope: `RequestProject/Conditional/AffineAmalgamatedGroup.lean`
as it stands (unmodified by this round).

## 1. Base rings — the base is *not* ℚ

| object | base ring | source of the algebra structure |
| --- | --- | --- |
| `FiniteAffineAmalgamDiagram.R` | a **generic** `R : Type uR` with `commRingR : CommRing R` | field of the diagram |
| `Local i` (local coordinate algebra) | `R` | `localAlgebra : ∀ i, Algebra R (Local i)` |
| `Overlap i j` | `R` | `overlapAlgebra : ∀ i j, Algebra R (Overlap i j)` |
| `TripleOverlap i j k` | `R` | `tripleAlgebra` |
| `globalCoordinateAlgebra` (the equalizer) | `R` **only implicitly** — it is a `Subring (∀ i, Local i)`, so it carries a ring structure but *no* `Algebra R` structure | constructed internally |

So the generic `AffineGroupHopf k` foundation is the right shape: it must
accommodate an arbitrary commutative base, which it does (`k : Type u`,
`[CommRing k]`).  Nothing in the AE.3 layer forces `ℚ`.

**Defect found while auditing:** the equalizer is packaged as a `Subring`, not a
`Subalgebra`, and the projections `projection i` are `RingHom`s, not `AlgHom`s,
even though all restriction maps are `AlgHom`s.  The pilot repairs this by
constructing the compatible family as an actual `Subalgebra R (∀ i, …)`.

## 2. Coordinate-algebra map directions

All maps in the diagram are **contravariant** (coordinate-ring direction),
matching the `AffineGroupHopf.Hom` convention:

```text
restrictLeft  i j : Local i →ₐ[R] Overlap i j        (dual to Overlap ↪ Local i)
restrictRight i j : Local j →ₐ[R] Overlap i j
overlapSymm   i j : Overlap i j ≃ₐ[R] Overlap j i
overlapToTriple{Left,Right} : Overlap … →ₐ[R] TripleOverlap …
```

`AffineGroupHopf.Hom G H = H.Coord →ₐc[k] G.Coord`, so a diagram restriction
`Local i →ₐ Overlap i j` corresponds to a morphism of affine groups
`Overlap-group → Local-group`.  Orientation therefore matches with no
transposition.

## 3. Do the existing local rings already carry algebra structures?

Yes — `localAlgebra`, `overlapAlgebra`, `tripleAlgebra` are fields.  They do
**not** carry coalgebra, bialgebra or Hopf structures, and nothing in the file
states that `Local i` represents `LocalAffineGroup i`:

```lean
structure LocalAffineGroupDescentData (D) where
  LocalAffineGroup : D.Index → Type uG
  localGroup : ∀ i, Group (LocalAffineGroup i)
  localCoordinateRing : D.Index → Type uA
  localCoordinateRing_eq : ∀ i, localCoordinateRing i = D.Local i
```

An abstract group and a coordinate ring side by side, related by nothing.  This
is the defect the pilot repairs.

Note the *typeclass caveat*: `HopfAlgebra R A` **extends** `Algebra R A`
(through `Bialgebra`).  Adding a field `localHopf : ∀ i, HopfAlgebra R (Local i)`
to the existing diagram would therefore introduce a second, unrelated
`Algebra R (Local i)` structure — a genuine diamond, and any statement mixing it
with `localAlgebra i` would be meaningless.  For that reason the pilot does not
bolt a Hopf field onto the existing diagram; it uses `AffineGroupHopf R` objects
as the local data and *derives* a `FiniteAffineAmalgamDiagram` from them, so that
each `Local i` is by construction the coordinate algebra of an actual affine
group and there is exactly one algebra structure in play.

## 4. Are the existing descended operations enough to build a `HopfAlgebra`
instance on the equalizer?

| Hopf datum on the equalizer `E ⊆ ∏ᵢ Local i` | available from current hypotheses? |
| --- | --- |
| commutative ring structure | **yes** (already constructed) |
| `Algebra R` structure | **yes**, but it must be constructed (`Subalgebra`, done in the pilot) |
| counit `ε : E →ₐ[R] R` | **yes**, once the restrictions are bialgebra maps: `ε_i (aᵢ)` is independent of `i` on compatible families, because `ε_{Overlap} ∘ restrict = ε_{Local}`.  Proved in the pilot. |
| antipode `S : E → E` | **yes**, once the restrictions are bialgebra maps: `S` commutes with them (`VasiuICM.bialgHom_comp_antipode`), so it preserves compatibility, and it is an algebra map because the coordinate algebras are commutative (`AffineGroupPoints.antipode_mul`).  Proved in the pilot. |
| comultiplication `Δ : E →ₐ[R] E ⊗_R E` | **no.**  What descends canonically is a map into the equalizer of the `Local i ⊗ Local i`; landing in `E ⊗_R E` requires the canonical comparison map `E ⊗_R E → eq(Local i ⊗ Local i)` to be an isomorphism, i.e. an exactness/flatness hypothesis.  Not available. |
| `Algebra.FiniteType R E` | **no.**  Finite type of an equalizer of finite-type algebras is false in general and needs a descent theorem (faithful flatness / fppf covering); the pinned Mathlib has no such lemma, and no hypothesis in the diagram supplies it. |

## 5. Consequence for the pilot

`AffineGroupHopf` is **not** weakened.  The pilot:

* makes each local affine group one `AffineGroupHopf R` object;
* constructs the compatible family as an actual `Subalgebra R (∀ i, …)`;
* proves the two closure properties that *are* available (counit, antipode);
* exposes the descended affine group only through a constructor that takes the
  two genuinely missing ingredients — a `HopfAlgebra R E` structure (equivalently
  the descended comultiplication) and `Algebra.FiniteType R E` — as explicit
  arguments, so nothing is assumed silently;
* derives the abstract group of points as `descendedAffineGroup.Points A`, never
  as an independent choice.

The exact missing theorems are named in
`AE3_HOPF_REPRESENTABILITY_PILOT_REPORT.md`.
