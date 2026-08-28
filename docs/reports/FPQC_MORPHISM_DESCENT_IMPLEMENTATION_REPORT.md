# FPQC descent of morphisms of schemes — implementation report

Target M / Scheme 7. Faithfully-flat descent of morphisms **into an existing scheme**
(the fpqc sheaf property of the representable functor `h_Z`).

Outcome: **best outcome reached.** The external structure `FaithfullyFlatMorphismDescent`
is gone, and nothing has replaced it — neither a structure, nor an isolated `Prop`-valued
statement, nor an axiom. Descent of morphisms is now an actual theorem, for an arbitrary
target scheme, with literal uniqueness and **no separatedness hypothesis anywhere**.

All files below build; none contains `sorry`. The main theorems depend only on
`propext`, `Classical.choice`, `Quot.sound`.

---

## 1. Mathlib audit — what was and was not available

Searched the pinned Mathlib for: fpqc sheaf property of schemes, sheaves of morphisms,
faithfully flat descent, equalizer descriptions of `Hom`, `Scheme.Hom` extensionality,
descent along flat surjections, affine open covers, sheaf condition for representable
functors.

**Absent (had to be built here):**

* fpqc subcanonicality / "representable functors are fpqc sheaves". The only subcanonicality
  result in Mathlib is `AlgebraicGeometry.subcanonical_zariskiTopology` for the big Zariski
  site; `AlgebraicGeometry.Sites.QuasiCompact` supplies only the precoverage `qcPrecoverage`,
  with no sheaf theorem. So the Yoneda/sheaf route (§5 of the request) is not available and
  is *not* implemented — a single implementation is maintained.
* The Amitsur equalizer `R ≅ eq(S ⇉ S ⊗_R S)` for a faithfully flat algebra `S`.
  `Mathlib/RingTheory/Flat/Equalizer.lean` only proves that base change along a flat algebra
  preserves equalizers, which is a different statement.

**Present and used:**

| Mathlib declaration | role |
|---|---|
| `AlgebraicGeometry.Flat.epi_of_flat_of_surjective` (Stacks 02VW) | uniqueness half of descent |
| `AlgebraicGeometry.Flat.isQuotientMap_of_surjective` (Stacks 02JY) | images of saturated opens are open |
| `AlgebraicGeometry.pullbackSpecIso` (+ `_inv_fst`, `_inv_snd`) | cocycle condition ⇝ Amitsur condition |
| `AlgebraicGeometry.Spec.map_injective`, `Scheme.Spec.map_surjective` | full faithfulness of `Spec` on affines |
| `Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine` | flat + surjective ⇒ faithfully flat on global sections |
| `Scheme.Cover.glueMorphisms`, `Cover.ι_glueMorphisms`, `Cover.hom_ext` | gluing local morphisms |
| `Scheme.openCoverOfIsOpenCover`, `Scheme.affineCover` | covers |
| `isPullback_morphismRestrict`, `morphismRestrict_ι` | base change of `q` to an open of the base |
| `MorphismProperty.of_isPullback`, `pullback_fst/snd` | stability of `Flat`, `Surjective`, `IsAffineHom` |
| `Scheme.Pullback.exists_preimage_pullback` | points of a fibre product |
| `Module.FaithfullyFlat.lTensor_exact_iff_exact`, `FaithfulSMul.algebraMap_injective` | Amitsur exactness |

## 2. The ring-theoretic core (new): `RequestProject/Verified/FaithfullyFlatAmitsur.lean`

Namespace `VasiuICM.FaithfullyFlatAmitsur`. For a faithfully flat `R`-algebra `S`:

* `exact_amitsur` — exactness of `R → S ⇉ S ⊗_R S` (proved by base change to `S`, where the
  complex splits via the explicit contracting homotopy `psiAux`, and descending exactness with
  `Module.FaithfullyFlat.lTensor_exact_iff_exact`).
* `tmul_one_eq_one_tmul_iff` — `x ⊗ₜ 1 = 1 ⊗ₜ x ↔ ∃ r : R, algebraMap R S r = x`.
* `existsUnique_ringHom_lift` — descent of ring homomorphisms: a ring map `A →+* S` whose
  values satisfy the Amitsur condition factors uniquely through `R`.

## 3. The affine theorem: `RequestProject/Verified/FpqcMorphismDescent.lean`

Namespace `VasiuICM.FpqcDescent`. The sheaf condition is packaged as

```lean
def DescendsMorphismsAlong {Y' Y : Scheme.{u}} (q : Y' ⟶ Y) (Z : Scheme.{u}) : Prop :=
  ∀ g : Y' ⟶ Z, pullback.fst q q ≫ g = pullback.snd q q ≫ g → ∃! f : Y ⟶ Z, q ≫ f = g
```

* `eq_of_comp_eq` / `existsUnique_of_exists` — **uniqueness in complete generality**: for `q`
  flat and surjective, `q ≫ f₁ = q ≫ f₂ → f₁ = f₂`, by Stacks 02VW. No affineness, no
  separatedness. This is literal equality of morphisms of schemes.
* `descendsMorphismsAlong_specMap` — the affine theorem in ring form: for `S` a faithfully
  flat `R`-algebra and any ring `A`, morphisms `Spec S ⟶ Spec A` descend uniquely along
  `Spec S ⟶ Spec R`. Proved by transporting the cocycle condition through `pullbackSpecIso`
  into the Amitsur condition and applying `existsUnique_ringHom_lift`.
* `DescendsMorphismsAlong.transport`, `descendsMorphismsAlong_of_isAffine` — the same for
  arbitrary affine schemes `Y`, `Y'`, `Z` and any flat surjective `q`.
* `descendsMorphismsAlong_of_isAffineHom` — **affine target, arbitrary base**: `q` affine,
  flat, surjective, `Z` affine, `Y`, `Y'` arbitrary schemes. Proved by gluing the previous
  theorem over `Y.affineCover` with `Scheme.Cover.glueMorphisms`.

## 4. The global theorem: `RequestProject/Verified/FpqcMorphismDescentGeneral.lean`

```lean
theorem descendsMorphismsAlong_of_isAffineHom_of_general_target {Y' Y Z : Scheme.{u}}
    (q : Y' ⟶ Y) [IsAffineHom q] [Flat q] [Surjective q] :
    DescendsMorphismsAlong q Z
```

with existence-only form `exists_descent_of_general_target`. Route (affine open cover of the
**target**, as in §4 of the request):

1. `apply_eq_apply_of_cocycle`: the cocycle condition makes `g` constant on the fibres of `q`
   (via `Scheme.Pullback.exists_preimage_pullback`).
2. Hence for each affine open `Z_i` of `Z.affineCover`, the open `V_i = g⁻¹(Z_i) ⊆ Y'` is
   saturated for `q`, so its image `U_i ⊆ Y` is open, because a flat quasi-compact surjection
   is a topological quotient map (Stacks 02JY). An affine morphism is quasi-compact, so this
   applies. The `U_i` cover `Y` by surjectivity of `q`.
3. Over each `U_i` the target is affine and `q ∣_ U_i` is again affine, flat and surjective
   (stability under base change), so §3's affine-target theorem descends
   `g|_{q⁻¹ U_i}` — factored through `Z_i` by `IsOpenImmersion.lift` — to `f_i : U_i ⟶ Z`.
4. The `f_i` agree on overlaps: the base change of `q` to the overlap is flat and surjective,
   hence an epimorphism, and both sides become `g` after composing with it.
5. Glue with `Scheme.Cover.glueMorphisms` on `Y.openCoverOfIsOpenCover U`; check the identity
   `q ≫ f = g` against the cover using `Cover.hom_ext`.

**Separatedness: none.** No step assumes the target (or anything else) separated; uniqueness
comes from epimorphy of a flat surjection, not from an equalizer of a diagonal.

## 5. Negative / hypothesis test

In `FpqcMorphismDescent.lean`, section `Negative`:

* `trivialCover : Spec 0 ⟶ Spec ℤ`, with a `Flat` instance (the zero ring is a flat
  ℤ-algebra), and `not_surjective_trivialCover`.
* `not_descendsMorphismsAlong_trivialCover` — `¬ DescendsMorphismsAlong trivialCover
  (Spec ℤ[X])`. Concretely, the two evaluation morphisms `Spec ℤ ⟶ Spec ℤ[X]` at `0` and at
  `1` become equal after composing with the cover, so the descended morphism is not unique.

So flatness alone does not suffice; faithful flatness (flat + surjective) is genuinely used.

## 6. Scheme-5 integration — exact fields removed

File `RequestProject/Conditional/ICMExtensionPropertyBaseChange.lean`.

The structure `FaithfullyFlatMorphismDescent B` has been **deleted**, with all three fields:

| removed field | replacement |
|---|---|
| `flat : Flat B.baseMap` | ordinary hypothesis `hflat : Flat B.baseMap` |
| `surjective : Surjective B.baseMap` | ordinary hypothesis `hsurj : Surjective B.baseMap` |
| `descend : …` (effective descent of morphisms along `Y_{O'} ⟶ Y`) | the proved theorems: `VasiuICM.FpqcDescent.exists_descent_of_general_target` (existence) and `VasiuICM.FpqcDescent.eq_of_comp_eq` / Stacks 02VW (uniqueness) |

The interim isolated statement `VasiuICM.FpqcDescent.FpqcMorphismDescentExistence` (a `Prop`
holding the general-target existence half) has also been **deleted**, together with
`descendsMorphismsAlong_of_existence`, now that the general theorem is proved.

New supporting theorems in the `Descent` section of that file (all proved):
`flat_baseChangeProj`, `surjective_baseChangeProj`, `isAffineHom_baseChangeProj`,
`quasiCompact_baseChangeProj`, `epi_baseChangeProj`, `epi_of_isPullback`,
`descend_along_baseChangeProj`.

Re-proved with the new interface, taking `(hflat : Flat B.baseMap) (hsurj : Surjective
B.baseMap)` and no descent input:

* `hasExtensionProperty_descent`
* `descent_isICM`
* `icm_descended_uniquely_isomorphic`

The cocycle equality that descent consumes is still **derived** from the uniqueness half of
the extension property upstairs, applied to the double fibre product `Y_{O'} ×_Y Y_{O'}`,
exactly as before. Nothing about the extension property is bundled into the descent theorem.

## 7. Files

* `RequestProject/Verified/FaithfullyFlatAmitsur.lean` (new)
* `RequestProject/Verified/FpqcMorphismDescent.lean` (new; affine theorem + uniqueness + negative test)
* `RequestProject/Verified/FpqcMorphismDescentGeneral.lean` (new; general target)
* `RequestProject/Conditional/ICMExtensionPropertyBaseChange.lean` (modified)

Verified builds (focused): the three new modules,
`RequestProject.Conditional.ICMExtensionPropertyBaseChange` and its downstream consumer
`RequestProject.Conditional.ICMBaseChangeHecke`.
