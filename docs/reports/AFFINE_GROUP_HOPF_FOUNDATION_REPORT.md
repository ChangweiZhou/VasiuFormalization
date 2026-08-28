# Affine-group Hopf foundation (cluster 5, Prompt 1)

Date: 2026-08-09.  Toolchain `leanprover/lean4:v4.28.0`, Mathlib as pinned.

## What was built

`RequestProject/Concrete/AffineGroupHopf.lean` — one concrete, reusable
mathematical type for **affine group schemes of finite type over an arbitrary
commutative base ring `k`**:

```lean
structure AffineGroupHopf (k : Type u) [CommRing k] where
  Coord : Type v
  [commRingCoord : CommRing Coord]
  [hopfCoord : HopfAlgebra k Coord]
  [finiteTypeCoord : Algebra.FiniteType k Coord]
```

This is the classical anti-equivalence: an affine group scheme of finite type
over `k` *is* a commutative finite-type Hopf `k`-algebra, contravariantly.  The
file imports **only Mathlib**; it imports no blueprint layer (`HodgeCoverTheory`,
`AffineAmalgamatedGroup`, `MoonenClaim592Core`, `PreabelianCorrectedPassage` are
all absent from its import graph), so the dependency direction
`Mathlib → Concrete/AffineGroupHopf → adapters → blueprint` is preserved.

### No semantic predicates

There is no `IsAffine`, `IsGroup`, `IsRepresentable` or `IsFiniteType` field:

* affineness is the choice of carrier (a coordinate algebra);
* the group law is the comultiplication, the identity the counit and inversion
  the antipode, each with its actual Hopf axioms;
* finite type is a genuine `Algebra.FiniteType` proof, unfolded by
  `exists_finset_adjoin_eq_top` to an actual finite generating set.

Note that `HopfAlgebra k Coord` already supplies `Algebra k Coord` (through
`Bialgebra`), so no separate algebra field is carried — that would have been an
instance diamond.

### Morphisms, contravariantly

`AffineGroupHopf.Hom G H := H.Coord →ₐc[k] G.Coord`, with `Hom.id`, `Hom.comp`
(in the opposite orientation), `Hom.ext`, `id_comp`, `comp_id`, `comp_assoc`.

Mathlib's `BialgHom` records preservation of the algebra structure, the
comultiplication and the counit, but **not** the antipode.  That compatibility is
not missing mathematics and was not added as a proof field: it is *automatic*,
and is proved here as

```lean
theorem VasiuICM.bialgHom_comp_antipode (f : A →ₐc[R] B) :
    (f : A →ₗ[R] B) ∘ₗ HopfAlgebra.antipode R
      = HopfAlgebra.antipode R ∘ₗ (f : A →ₗ[R] B)
```

by the standard convolution argument (`f ∘ S_A` is a left convolution inverse of
`f`, `S_B ∘ f` a right one, in the convolution monoid of `R`-linear maps
`A → B`), using Mathlib's `WithConv` convolution ring together with the two
antipode axioms.  The affine-group form is `Hom.comp_antipode`.

A `CategoryTheory.Category` instance was not installed; the ordinary
`Hom / id / comp` interface with the three laws compiles cleanly and is what the
adapters need.  Categorical packaging is recorded as optional future cleanup.

### Coordinate-algebra accessors

`coord_commRing`, `coord_algebra`, `coord_hopfAlgebra`, `coord_finiteType`,
`exists_finset_adjoin_eq_top`, `comulAlgHom`, `counitAlgHom`, `antipode`,
`mul_antipode_rTensor_comul`, `mul_antipode_lTensor_comul`.  These expose the
actual structures; nothing is repackaged as a semantic assumption.

### Anti-vacuity

* `AffineGroupHopf.trivial k` — the terminal object `Spec k`, coordinate algebra
  `k`.
* `AffineGroupHopf.multiplicativeGroup k` — `𝔾ₘ` over an arbitrary commutative
  base, coordinate algebra `LaurentPolynomial k` with Mathlib's Hopf structure
  and finite type found by instance search.  `multiplicativeGroup_coord_nontrivial`
  shows `T ≠ 1`, so this is not a repackaged trivial object.

A genuinely nontrivial *group of points* is Prompt 2's requirement and is
delivered in `RequestProject/Concrete/AffineGroupPoints.lean`.

## Gate guard

`RequestProject/Audit/GateTests.lean` gained a cluster-5 guard which fails the
build if `AffineGroupHopf` loses its `HopfAlgebra` field or its
`Algebra.FiniteType` field, if any of `IsAffine`, `IsGroup`, `IsRepresentable`,
`IsFiniteType` (or their lower-case variants) is added as a field, or if the
antipode-compatibility theorem, the finite-generation theorem, the trivial
object or `𝔾ₘ` disappears.  The module is also imported by
`RequestProject/Audit/GateReport.lean`, so it is inside the whole-project scope
of gate G5a.

## Verification

```text
lake build RequestProject.Concrete.AffineGroupHopf   → success
bash scripts/run_semantic_gates.sh                   → gates: PASS
AUDIT/gate_report.md                                 → 0 violations / 0 warnings / 113 informational
panic scan of AUDIT/build.log                        → no match
lake build                                           → success
```

Target H's baseline (0 unsuppressed errors, 0 unsuppressed warnings) is
unchanged, and no suppression was added.

## What is *not* claimed

No Moonen endpoint was added, strengthened or reclassified.  No blueprint layer
was migrated to this carrier in Prompt 1.  Products of affine groups, closed
subgroups, kernels and schematic closure are not available: the first needs a
finite-type statement for tensor products, the others a Hopf-ideal layer, both
absent from the pinned Mathlib (`AFFINE_GROUP_HOPF_API_AUDIT.md` §2).
