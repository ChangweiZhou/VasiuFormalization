# Separating the full prime-to-`p` object from its finite levels

Round objective (as set by the user): repair the conflation in
`ModularPrimeToPICM` between the **full** prime-to-`p` object `𝓜` and its
**finite quotients** `𝓜/H^p`, prove the extension property of the full object
rather than assuming it, keep the internal anti-vacuity of the compact-open
tower, and construct an actual modular prime-to-`p` integral canonical model.

Everything called *proved* below is a `sorry`-free Lean declaration in this
repository whose axioms are exactly `propext`, `Classical.choice`, `Quot.sound`.

---

## Summary of what changed

| item | before | after |
|---|---|---|
| smoothness of the full model | field `model_smooth : Smooth 𝓜 → Spec O_(v)` of `ModularPrimeToPICM` | removed from the source-faithful object; isolated in the separate legacy carrier `ModularSmoothPrimeToPICM`, and needed only where `ICMGeometry.IsIntegralCanonicalModel` is applied to the full object (`isICM_of_smooth`) |
| extension property of the full model | field `model_extensionProperty` (a conclusion-shaped assumption) | **theorem** `ModularPrimeToPICM.model_extensionProperty`, proved from the projective-limit clause and the level-wise extension clause |
| pro-étale realization | a *statement* about the object | field `isProEtaleAtBaseLevelData` of the object ([Va3, 3.2.3 2)]) |
| smoothness of the finite levels | field `isSmoothTower` | unchanged — this is where [Va3, 3.2.3 2)] puts smoothness |
| anti-vacuity of the tower | one transition proved non-isomorphic | additionally: **strict inclusion** of the two compact open levels (`fineLevel_lt_levelThree`) and **nontriviality of the acting element** (`witness_action_ne_one`) |

## Part A — the source-facing full Hecke ICM predicate

New module `RequestProject/Conditional/FullPrimeToPHeckeICM.lean`.

`FullHeckeICM.FullPrimeToPICM Γ O T` carries

* `model`, `modelStructure` with `model_surjective`, `model_flat`
  ([Va3, 3.2.3 1)]: faithfully flat) — **no Mathlib `Smooth`**;
* `action` — the prime-to-`p` Hecke action [Va3, 3.2.3 1)];
* `levels` — the quotients `𝓜/H^p` over all actual compact open levels;
* `baseLevel`, `isSmoothTower` — [Va3, 3.2.3 2)]: smooth finite-type quotients
  with finite étale surjective transitions.  *This is the source's smoothness
  clause, and it is a statement about the finite levels;*
* `isProEtaleAtBaseLevel` — the pro-étale realization of [Va3, 3.2.3 2)]
  (`ProEtale.IsVasiuProEtaleCover` of `𝓜 ⟶ 𝓜/H₀`);
* `isLimitOfLevels` — `𝓜 = lim_{H^p} 𝓜/H^p`, as an actual universal property;
* `levelwiseExtension` — the level-wise extension clause (below).

Derived, not assumed:

* `FullPrimeToPICM.model_extensionProperty` — [Va3, 3.2.3 3)] for the full
  object;
* `quotient_smooth`, `quotient_finiteType`, `quotient_surjective`,
  `transition_finiteEtale` — the finite-level clauses;
* `isICM_quotient_of_ep` — the legacy `ICMGeometry.IsIntegralCanonicalModel`
  **for a finite quotient**, from smoothness of that quotient plus its own
  extension property;
* `isICM_of_smooth` — the legacy predicate for the full object, and the exact
  extra hypothesis (Mathlib smoothness) that it needs and that Va3 does not
  supply.

**Nonvacuity.**  `FullHeckeICM.trivialFullPrimeToPICM` exhibits an actual
object of the new predicate: the model `Spec ℤ_[5] ⟶ Spec ℤ_[5]` with the
trivial prime-to-`p` group.  Every clause is verified — the quotients are the
model, the transitions are identities, the projection to the base level is an
actual pro-étale cover, the limit clause is checked, and the level-wise
extension clause is the actual extension property of the identity — so the
derived theorem `model_extensionProperty` is not vacuous.

## Part C — the extension property of the full object

New module `RequestProject/Conditional/ProEtaleExtensionPropertyDescent.lean`.

**`ProEtaleEP.hasExtensionProperty_of_levelwise`** (proved).  Let
`f : 𝓜 ⟶ Spec O` carry a projection system `(𝓜 ⟶ 𝓜_i)_{i∈L}` over `Spec O` with
transitions, such that `𝓜` is the projective limit.  If for every healthy
regular test scheme `Y` over `O` and every `K`-morphism `u : Y_K ⟶ 𝓜_K`, each
induced `K`-morphism `Y_K ⟶ (𝓜_i)_K` extends uniquely to an `O`-morphism
`Y ⟶ 𝓜_i`, then `𝓜` has the extension property of [Va3, 3.2.3 3)].

Supporting results proved in the same module:
`hom_ext_of_isLimit` (projections of a limit are jointly monic),
`genericFibre_hom_ext_of_isLimit` (so are the induced maps of generic fibres),
`levelwise_of_hasExtensionProperty` (the converse existence half, so the
level-wise clause is not stronger than the conclusion).

**This is compatible with the refutation of the finite-level extension
property.**  The hypothesis used is *not* the EP of a finite level — which
`StandardModularLevelThreeNoExtensionProperty.not_va3LevelThreeExtensionProperty`
refutes for `𝓜/H^p(3)` — but the extension of exactly those finite-level
`K`-morphisms that come from the **full** object.  Modularly this is the
classical statement that an elliptic curve over `K` with full prime-to-`p` level
structure has good reduction (Néron–Ogg–Šafarevič): such a point of a finite
level is in the image of the tower, and the non-extendable level-three point
exhibited by the negative theorem is not.

At the modular object, the resulting theorem is
`ModularPrimeToPICM.model_extensionProperty`.  The negative theorem
`not_va3LevelThreeExtensionProperty` is untouched and remains a regression.

## Part D — internal anti-vacuity of the compact-open tower

At the actual compact-open tower of the actual prime-to-`p` action:

* `ModularPrimeToPICM.witness_action_ne_one` — the anti-vacuity witness acts by
  an automorphism of `𝓜` different from the identity (an actual nontrivial deck
  element);
* `ModularPrimeToPICM.witness_not_mem_fineLevel`,
  `ModularPrimeToPICM.fineLevel_lt_levelThree` — the two production levels are
  actually **strictly** nested compact open subgroups of `G^ad(𝔸_f^p)`;
* `ModularPrimeToPICM.transition_fineLevel_not_isIso`,
  `baseTower_isNonconstant` — hence the production tower is nonconstant, at
  actual compact open indices.

The cyclotomic two-level tower is not used anywhere on this path.

## Part B — what is *not* done, and exactly why

**The modular object is still a premise: `ModularPrimeToPICM p hp` is not
inhabited in this repository.**  This is stated plainly because the structure
cannot be inhabited degenerately:

* `levelThreeIso` forces the compact-open quotient `𝓜/H^p(3)` to be the actual
  integral fine level-three modular scheme;
* `witness_moves` forces the prime-to-`p` action to be nontrivial, hence the
  tower to be nonconstant;
* `levels` demands an actual quotient, with its universal property, for **every**
  compact open subgroup of `G^ad(𝔸_f^p)`;
* `levelwiseExtension` is Néron–Ogg–Šafarevič for the modular tower.

Constructing it therefore requires, in this order:

1. **Moduli of elliptic curves with prime-to-`p` level structure over `ℤ_(p)`.**
   For every compact open `H^p ⊆ GL₂(𝔸_f^p)` (equivalently, for every
   prime-to-`p` principal level `N`, `p ∤ N`, plus the quotient by the finite
   group `H^p/K(N)`), the smooth affine modular curve `Y(H^p)` over `ℤ_(p)`,
   with its finite étale transition maps and its `GL₂(𝔸_f^p)`-action by Hecke
   correspondences.  The repository has the fine level-three model only
   (`StandardModularIntegralLevelThree*`, with its explicit coordinate ring);
   Mathlib has no moduli of elliptic curves.
2. **The projective limit** `𝓜 = lim_{H^p} Y(H^p)` as a scheme, and the
   identification of its quotients `𝓜/H^p` with `Y(H^p)`.  The limit itself is
   within reach of the existing machinery
   (`ProEtale.hasLimit_diagram_of_affine` constructs limits of affine towers);
   the quotient identification is not, and needs the freeness of the action of
   `H^p` on the finer levels (neatness).
3. **Néron–Ogg–Šafarevič / Faltings**, in the exact shape of the field
   `levelwiseExtension`: a `K`-point of the tower is an elliptic curve over `K`
   with full prime-to-`p` level structure, so its `ℓ`-adic representations are
   unramified at `v` for all `ℓ ≠ p`, so it has good reduction and extends to a
   `Y(H^p)`-point over `O_(v)`; uniqueness is separatedness of `Y(H^p)` over a
   normal base.  This is the one genuinely classical theorem left, and it is now
   isolated in a single field of a single structure, stated only for the actual
   full Hecke object.

Item 3 is exactly the "narrow theorem about the actual full Hecke object"
requested: it is not stated for an arbitrary model, and it is not a new broad
boundary — with the descent theorem of Part C it is *equivalent* to the extension
property of the actual `𝓜`.

## Where a full-model `Smooth` hypothesis still occurs, and why

`ICMGeometry.IsIntegralCanonicalModel` contains `smooth : Smooth f` with
Mathlib's `Smooth` (formally smooth **and locally of finite presentation**).  The
field `CorrectedPreabelianTransferData.baseModel_isICM` is stated with it, as are
the 114 downstream occurrences of that field.  The full object is a projective
limit and is not of finite presentation over `O_(v)`, so it does not satisfy
Mathlib's `Smooth`; and the finite quotients, which do, provably fail the
extension property.  Consequently:

* the source-faithful object `ModularPrimeToPICM` no longer carries the
  hypothesis;
* the legacy transfer path consumes `ModularSmoothPrimeToPICM`, i.e. the full
  object **plus** the Mathlib smoothness of the full model, which is visible in
  its type and documented as a strengthening inherited from the legacy carrier
  rather than from [Va3, 3.2.3 2)];
* eliminating it entirely requires re-typing
  `CorrectedPreabelianTransferData.baseModel_isICM` in terms of the full Hecke
  predicate of Part A, which is a separate, purely structural round.

## Accounting (unchanged this round)

* Va3 6.2.3 source fields proved at modular indices: **4 / 17**
  (`E`, `A`, `hrestrict`, `hp2`); `C` and `I` remain reusable machinery awaiting
  rewiring.
* Source-faithful anti-vacuity: **12 / 14**.  It is *not* raised to 13/14: the
  compact-open tower is internally proved nonconstant, with strict inclusions
  and a nontrivial acting element, but the modular Hecke ICM that carries it is
  not yet constructed.

## Verification

Exact types, as printed by Lean:

```lean
ModularPrimeToPICM : (p : ℕ) → Nat.Prime p → Type 1
ModularSmoothPrimeToPICM : (p : ℕ) → Nat.Prime p → Type 1

@ModularPrimeToPICM.toFull : {p : ℕ} → {hp : Nat.Prime p} →
  ModularPrimeToPICM p hp →
    FullHeckeICM.FullPrimeToPICM (primeToPGroup p hp)
      (ModularCurveLiteralSemantics.basePrime p hp).localRing
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass
        (ModularCurveLiteralSemantics.basePrime p hp).localRing)

@ModularPrimeToPICM.model_extensionProperty :
  ∀ {p : ℕ} {hp : Nat.Prime p} (X : ModularPrimeToPICM p hp),
    ICMGeometry.HasExtensionProperty
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass
        (ModularCurveLiteralSemantics.basePrime p hp).localRing)
      X.model.structureMorphism

@ModularPrimeToPICM.fineLevel_lt_levelThree :
  ∀ {p : ℕ} {hp : Nat.Prime p} (X : ModularPrimeToPICM p hp),
    X.fineLevel.toSubgroup < X.levelThree.toSubgroup

@heckeModularTransferData : {p : ℕ} → {hp : Nat.Prime p} →
  (X : ModularSmoothPrimeToPICM p hp) → 5 ≤ p →
    CorrectedPreabelianTransferData p hp ModularCurveLiteralSemantics.boundary
      StandardModularGoodEmbedding.rankTwoBoundary
      (StandardModularGenericBoundary.boundaryOfGeneric p hp X.genericObject ⋯)

@heckeModularHonestM1Witness : {p : ℕ} → {hp : Nat.Prime p} →
  (X : ModularSmoothPrimeToPICM p hp) → (five_le_p : 5 ≤ p) →
    (sourceData : Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData
        (heckeModularTransferData X five_le_p)) →
      sourceData.HasNontrivialTransfer →
        HonestM1Witness p hp
          (ActualShimuraDatum.ofCorrected (heckeModularTransferData X five_le_p).hodgeCover)
          StandardModularGoodEmbedding.rankTwoBoundary
          (StandardModularGenericBoundary.boundaryOfGeneric p hp X.genericObject ⋯)
```

**No false finite-level extension-property input in the dependency cone.**  A
transitive scan of the constant dependencies of the production endpoints and of
the new extension-property theorem reports, for each of

* `heckeModularTransferData` (cone size 62379),
* `heckeModularHonestM1Witness` (cone size 67854),
* `ModularPrimeToPICM.model_extensionProperty` (cone size 43723),

that none of

* `StandardModularIntegralLevelThreeProduction.Va3LevelThreeExtensionProperty`,
* `M1Production.fixedModularTransferData`,
* `M1Production.fixedModularBaseTower` (the cyclotomic component tower)

occurs.

**Tower indices are actual compact open subgroups.**  Both of

```lean
example (X : ModularPrimeToPICM p hp) :
    X.baseTower.Level =
      {H : CompactOpenSubgroup (primeToPGroup p hp) // H.toSubgroup ≤ X.baseLevel.toSubgroup} :=
  rfl

example (X : ModularPrimeToPICM p hp) :
    X.heckeEtaleTower.Level =
      {H : CompactOpenSubgroup (primeToPGroup p hp) // H.toSubgroup ≤ X.baseLevel.toSubgroup} :=
  rfl
```

elaborate.

**Axioms.**  `ProEtaleEP.hasExtensionProperty_of_levelwise`,
`FullHeckeICM.FullPrimeToPICM.model_extensionProperty`,
`ModularPrimeToPICM.model_extensionProperty`,
`ModularPrimeToPICM.fineLevel_lt_levelThree`,
`ModularPrimeToPICM.baseTower_isNonconstant`, `heckeModularTransferData` and
`heckeModularHonestM1Witness` each depend on exactly

```
[propext, Classical.choice, Quot.sound]
```

**Build.**  `lake build` completes successfully (8899 jobs); no `sorry` anywhere
in the repository.
