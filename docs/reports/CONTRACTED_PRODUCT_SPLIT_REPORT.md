# Round M-CRYS 6H — the contracted-product quotient, constructed on the split locus

This report records what round 6H does, exactly what it does *not* do, and what
the next round has to do.  Everything claimed here is checked by `lake build`;
no `sorry`, no new `axiom`, and every headline declaration depends only on
`propext`, `Classical.choice`, `Quot.sound`.

---

## 1. The boundary as round 6E left it

Round 6E (`VECTOR_EXTENSION_CONTRACTED_PRODUCT_AUDIT.md`) reduced the
Mazur–Messing pushout `φ_*X = E ×^K V` to one geometric input,

```lean
structure ContractedProductQuotient (X : VectorExtensionByGroup A K)
    (φ : LocallyFreeVectorGroupHom K V) where
  Q : Over S
  q : X.prequotient V ⟶ Q
  isCover : IsOverCover q
  invariant : ∀ {Z} (k : Z ⟶ K.toGroup.overObj) (p : Z ⟶ X.prequotient V),
      X.actPt φ k p ≫ q = p ≫ q
  exists_translation : ∀ {Z} (p₁ p₂ : Z ⟶ X.prequotient V), p₁ ≫ q = p₂ ≫ q →
      ∃ k : Z ⟶ K.toGroup.overObj, X.actPt φ k p₁ = p₂
```

— *the prequotient `E ×_S V` admits an actual quotient scheme by the free
antidiagonal `K`-action, and the quotient map is an affine faithfully flat
cover* — together with two purely fppf-theoretic auxiliary statements
(`Inputs`: Stacks 02VL and 02VM, "flatness / local finite presentation is
fppf-local on the source").  Everything else on the pushout path — group law,
projection, inclusion, kernel identification, universal property — was already a
theorem of the repository.

## 2. What round 6H proves

### 2.1 Vector groups are affine, flat, faithfully flat and fppf over the base

`RequestProject/Crystalline/VectorGroupFlatCover.lean`.

* `AlgebraicGeometry.AffineSpace.instFlatOverBase` — `𝔸(n; S) → S` is flat.
  Flatness of affine space over its base is **absent from the pinned Mathlib**
  (which has `IsAffineHom`, `Surjective` and, for finite `n`,
  `LocallyOfFinitePresentation`); it is proved here from flatness of
  `ℤ[n]` over `ℤ` and stability of flatness under base change.
* `VasiuICM.IsVectorGroup.morphismProperty_hom` and
  `VasiuICM.IsVectorGroupLocally.morphismProperty_hom` — transfer of a morphism
  property from affine space to a (locally) vectorial group scheme; the local
  version uses `IsZariskiLocalAtTarget` against the open cover contained in the
  definition of `IsVectorGroupLocally`.
* Consequently `IsVectorGroupLocally.isAffineHom_hom`, `.flat_hom`,
  `.surjective_hom`, `.locallyOfFinitePresentation_hom`, and their
  `LocallyFreeVectorGroup` wrappers.
* `Va3.Dieudonne.Messing.LocallyFreeVectorGroup.isOverCover_snd` — the actual
  projection `K ×_S W → W` is an actual affine faithfully flat cover of
  `Over S`, and `.locallyOfFinitePresentation_snd`.
* `Va3.Dieudonne.Messing.isOverCover_of_isIso`.

These are exactly the geometric facts the cover clause of
`ContractedProductQuotient` needs, and they had no proof anywhere in the
project.

### 2.2 The split contracted product

`RequestProject/Crystalline/ContractedProductSplit.lean`.

A `Splitting` of `X` is an actual section `s : A → E` of the projection in
`Over S`; it is *not* required to be a homomorphism of group schemes.  From it:

* `Splitting.retract` — the trivialisation `e ↦ e - s(proj e)` of the
  `K`-torsor `E → A`, built from the round-6E torsor difference, with
  `sec_mul_retract`, `retract_unique`, `retract_naturality`, `retract_sec` and
  the translation rule `retract_translate`.
* `Splitting.quotMap : E ×_S V ⟶ A ×_S V`, `(e, v) ↦ (proj e, v + φ(e - s(proj e)))`
  — the actual quotient morphism.
* `Splitting.actPt_comp_quotMap` — invariance under the antidiagonal action
  (proved).
* `Splitting.exists_translation_quotMap` — the torsor property: two points with
  the same image differ by an actual point of `K` (proved; the translation is
  the torsor difference of the two `E`-components).
* `Splitting.chart`, `chartInv`, `chart_comp_chartInv`, `chartInv_comp_chart`,
  `isIso_chart` — the actual trivialisation `E ×_S V ≅ K ×_S (A ×_S V)` with an
  actual two-sided inverse; the quotient morphism is the second projection read
  through it.
* `Splitting.isOverCover_quotMap` and
  `Splitting.locallyOfFinitePresentation_quotMap` — the cover clause, proved
  from the chart and §2.1.
* **`Splitting.contractedProductQuotient : ContractedProductQuotient X φ`** —
  the boundary of §1, discharged unconditionally for split extensions.
* `Splitting.inputs` — the auxiliary `Inputs` of round 6E for this quotient,
  with `q_lfp`, `V_flat`, `V_lfp` all *proved*; only the two general
  fppf-local-on-source statements (Stacks 02VL/02VM) remain as hypotheses.

### 2.3 Non-vacuity: the trivial extension

`VectorExtensionByGroup.trivialExtension A K` is the actual extension
`0 → K → A ×_S K → A → 0`: total space the actual product group scheme,
projection the actual first projection, kernel inclusion the actual second
coprojection, with the full Messing fppf-exactness data (whose flatness,
surjectivity and local finite presentation come from §2.1) and the kernel
universal property proved.  `trivialExtension.splitting` is its actual
splitting, and `trivialExtension.contractedProductQuotient` is therefore an
*unconditional* contracted-product quotient: the hypothesis of §2.2 is
satisfiable and the construction is not vacuous.

### 2.4 Uniqueness

`ContractedProductQuotient.compare`, `compare_comp_compare`, `isIso_compare`,
`iso`: any two contracted-product quotients of the same prequotient are
canonically isomorphic, compatibly with the quotient morphisms (the comparison
is the descent of one quotient morphism through the other, and the cover is an
epimorphism).  Hence `Splitting.isoTrivialQuotient`: for a split extension
*every* contracted-product quotient is canonically `A ×_S V`.  So §2.2 computes
the contracted product; it does not merely produce one more candidate for it.

## 3. Honest scope statement — what 6H does **not** do

* The general effectivity input `ContractedProductQuotients A` is **not**
  discharged.  Round 6H discharges it exactly on the split locus.
* The two Stacks facts 02VL/02VM are still carried as hypotheses (they are
  general statements about fppf morphisms and are unrelated to the pushout).
* Nothing here descends *objects* along an fppf cover.  Mathlib at the pinned
  commit descends modules along a faithfully flat ring map (comonadicity of
  extension of scalars) but has no effectivity statement for descent data of
  schemes or of affine morphisms of schemes, and this round did not build one.

## 4. The route the general case should take

The split construction of §2.2 is precisely the *local model* of the general
case, and the general argument now has a definite shape:

1. `E → A` is an fppf cover (`MessingVectorExtension.proj_isFppfCover`, already
   in the repository).
2. The pullback of `X` along the group homomorphism `proj : E → A` is an
   extension of `E` by `K` which is **split** by the diagonal section.  (The
   base change of a `VectorExtensionByGroup` along a homomorphism of the base
   group scheme is not yet available in the repository; it has to be built.)
3. By §2.2 that pulled-back extension has the contracted-product quotient
   `E ×_S V`, and by §2.4 the quotient is canonical, so the two pullbacks of it
   to `E ×_A E` are canonically identified — this is the descent datum, and it
   is exactly the round-6E cocycle `cocycleVPullback`.
4. What is then missing, and only what is missing, is **effectivity**: that this
   descent datum on the affine morphism `E ×_S V → E` is effective along the
   fppf cover `E → A` (Stacks 0246 / 02L5, together with the affineness of
   `proj`, which itself descends).

Items 2 and 4 are the content of the next round.  Item 4 is the genuinely
missing general theorem; item 2 is bookkeeping that the repository does not yet
have.

## 5. Hostile-audit guards

`RequestProject/Audit/ContractedProductSplitGuards.lean` fails the build if

1. the splitting datum acquires clauses beyond "is a section of the projection";
2. the produced object stops being an actual `ContractedProductQuotient` with
   quotient object the actual `A ×_S V` and quotient morphism the constructed
   one;
3. the cover clause stops being proved from an actual isomorphism with an actual
   two-sided inverse and from the flatness of vector groups;
4. the gathered round-6E input `ContractedProductQuotients`, or either of the
   two fppf-local-on-source statements, enters the dependency closure of the
   construction;
5. any headline declaration acquires a nonstandard axiom;
6. the trivial extension, its splitting, or its unconditional quotient
   disappears;
7. the uniqueness comparison stops being an isomorphism compatible with the
   quotient morphisms.
