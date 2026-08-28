# The short five lemma for vector extensions — exact argument (M-CRYS 6F, §2)

**File.** `RequestProject/Crystalline/VectorExtensionShortFive.lean`

**Headline declarations.**

| Lean name | Statement |
|---|---|
| `Va3.Dieudonne.Messing.VectorExtensionByGroup.isOverCoverFppf_proj` | the projection `E → A` of a Messing vector extension is an fppf cover inside `Over S` |
| `Va3.Dieudonne.Messing.isIso_of_isMorphismOverLF_id` | a morphism `v : Y.E → Z.E` of extensions of `A` by the *same* locally free vector group `V`, over `id_V` and `id_A`, is an isomorphism |
| `Va3.Dieudonne.Messing.extensionShortFiveLemmaLocallyFree` | the round-6D boundary `ExtensionShortFiveLemmaLocallyFree A`, now **proved unconditionally** |

Nothing is assumed: the round-6D proposition `ExtensionShortFiveLemmaLocallyFree` is
*not* used as a hypothesis anywhere in the 6F cone; it is discharged by the theorem
above.

## Informal statement (Mazur–Messing, LNM 370, Ch. I)

Given two extensions of fppf abelian sheaves

    0 → V → E₁ → A → 0 ,      0 → V → E₂ → A → 0

and a morphism `E₁ → E₂` inducing `id_V` on the kernels and `id_A` on the quotients, the
morphism `E₁ → E₂` is an isomorphism.

## The formal argument, step by step

Write `v : Y.E → Z.E` for the morphism, in the category `Over S`, with

* `hvA : v ≫ Z.proj = Y.proj`  (it lies over `A`),
* `hvK : Y.inclK ≫ v = Z.inclK`  (it is the identity on the identified kernel `V`).

### 1. Pull back along the fppf cover

The cover used is

    W := Z.E ×_A Y.E  --c-->  Z.E ,        c = pullback.fst Z.proj Y.proj ,

the base change of `Y.proj : Y.E → A` along `Z.proj`.  It is faithfully flat and locally
of finite presentation because `Y.proj` is: the extension datum
`MessingVectorExtension` carries `proj_flat`, `proj_surjective` and
`proj_locallyOfFinitePresentation`, and each of the three properties is stable under
base change (`MorphismProperty.IsStableUnderBaseChange.of_isPullback`).  No affineness
and no quasi-compactness of `E → A` is required anywhere.

### 2. Trivialise both torsors over the cover

Over `W` there are two tautological points, `c : W → Z.E` and `y₁ : W → Y.E`, with
`c ≫ Z.proj = y₁ ≫ Y.proj`.  Hence `y₁ ≫ v` and `c` are two points of `Z.E` above the
same point of `A`, so the round-6E torsor difference of `Z` produces an actual morphism

    k := Z.torsorDiff : W → V ,        (y₁ ≫ v) · i_V(k) = c .

Translating `y₁` by `k` inside `Y` gives the point

    y₂ := y₁ · (k ≫ Y.inclK) : W → Y.E ,

and, using `hvK`, one computes `y₂ ≫ v = c`.  This is the local trivialisation: over the
cover, `v` becomes the identity map of a trivial `V`-torsor.

### 3. The base change of `v` along the cover is an isomorphism

Consider the pullback square

    W ×_{Z.E} Y.E --p₂--> Y.E
        | p₁                | v
        v                   v
        W       --c-->     Z.E

The pair `(𝟙_W, y₂)` satisfies `𝟙_W ≫ c = y₂ ≫ v`, hence defines `s : W → W ×_{Z.E} Y.E`
with `s ≫ p₁ = 𝟙` immediately.  The other identity `p₁ ≫ s = 𝟙` is checked componentwise
with `pullback.hom_ext`; the only non-formal component is

    p₁ ≫ y₂ = p₂ ,

which is exactly the *uniqueness* half of the torsor structure: both `p₁ ≫ y₁` and `p₂`
are points of `Y.E` over the same point of `A`, so they differ by a unique
`k' = Y.torsorDiff`; and `torsorDiff_naturality` plus `torsorDiff_unique` in `Z` identify
`k'` with `p₁ ≫ k` (here `hvK` is used again, to transport a difference in `Y` to a
difference in `Z`).  Therefore `p₁` is an isomorphism.

### 4. Descend the conclusion

Being an isomorphism descends along faithfully flat, locally-of-finite-presentation
morphisms.  In the pinned Mathlib this is
`AlgebraicGeometry.descendsAlong_isomorphisms_surjective_inf_flat_inf_quasicompact`
together with the instance making an fpqc-local property fppf-local, applied through
`MorphismProperty.of_isPullback_of_descendsAlong` with

    P = MorphismProperty.isomorphisms Scheme ,
    Q = @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation .

The squares are transported from `Over S` to `Scheme` by `IsPullback.map (Over.forget S)`
and the conclusion `IsIso v` is reflected back by `isIso_of_reflects_iso v (Over.forget S)`
(the forgetful functor `Over S ⥤ Scheme` reflects isomorphisms).

### 5. Uniqueness of the inverse

No separate argument is needed: the inverse produced in step 3 is a genuine two-sided
inverse of the base change, and `IsIso` for `v` is then obtained from descent, so the
inverse of `v` is the categorical one and is unique by general nonsense.

## Where it is used

* `Va3.Dieudonne.Messing.isoByLF_pushout_of_hom` (§3 of the round): any morphism of
  extensions identifies its target with the pushout along the induced kernel map — the
  comparison morphism is the identity on `V` and on `A`, so the short five lemma turns
  it into an isomorphism.
* `Va3.Dieudonne.Messing.extVecRepresentationLocallyFree_of_isUniversal'` (§11): the
  converse direction of the classification, whose round-6D form carried the short five
  lemma as an explicit hypothesis, now discharged.

## Audit

* No `sorry`, no `axiom`, no `native_decide`; `#print axioms` gives only `propext`,
  `Classical.choice`, `Quot.sound`.
* No `LocallyFreeVectorGroupsAreFree`, no `VectorExtensionHomRigidityLocallyFree`, no
  dual-abelian data in the dependency closure — checked mechanically in
  `RequestProject/Audit/VectorExtensionDifferenceDescentGuards.lean`.
