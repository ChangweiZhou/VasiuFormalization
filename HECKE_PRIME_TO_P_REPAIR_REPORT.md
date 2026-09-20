# Repairing the modular M1 carrier: the prime-to-`p` Hecke-equivariant integral canonical model

Round objective: make the load-bearing integral-model object of the modular M1
production an **actual Hecke-equivariant prime-to-`p` integral canonical model**,
with a finite-level tower indexed by **actual compact open prime-to-`p`
subgroups**, and remove the refuted finite-level extension property from the
production path.

Everything called *proved* below is a `sorry`-free Lean declaration in this
repository whose axioms are exactly `propext`, `Classical.choice`, `Quot.sound`.

---

## 0. The controlling diagnosis, restated in the live declarations

* `StandardModularIntegralLevelThreeProduction.Va3LevelThreeExtensionProperty`
  asserts [Va3, 3.2.3 3)] of the **fine level-three model**.
* `StandardModularLevelThreeNoExtensionProperty.not_va3LevelThreeExtensionProperty`
  **refutes** it (retained, not deleted).
* `M1Production.fixedModularTransferData` consumes it, hence can never be
  applied: proved in
  `StandardModularHeckeProduction.not_nonempty_fixedModularProduction`
  (and `isEmpty_va3LevelThreeExtensionProperty`).

So the defect was not a missing proof but a wrong object: Va3's `𝓜` is the full
object at fixed `p`-adic level with its prime-to-`p` adelic action, and the
finite schemes `𝓜/H^p` — among them the fine level-three curve — are its
compact-open quotients.

## Part B — the audit of `ModelGeometryBoundary`

`ModelGeometryBoundary.genericShimuraVariety` is a *level-indexed
interpretation*: it attaches to `(G, H, X, E, v)` a generic scheme over
`Frac(O_(v))`.  `ModelGeometryBoundary.IsIntegralCanonicalModel B G H X E v M`
then says that some integral model `M` has that scheme as its generic fibre and
satisfies `ICMGeometry.IsIntegralCanonicalModel` (smooth, surjective,
generic-fibre identification, extension property).

The audit conclusion is that these two are *not* the same kind of object:

* the generic Shimura variety at a **finite adelic level** is the right object
  for period maps, complex uniformization, connected components and the finite
  Shimura maps of Va3 §2.4 — and the fixed boundary
  `StandardModularFixedModelBoundary.modularModelGeometryBoundary` supplies a
  perfectly good such object (the fine level-three modular scheme);
* but `IsIntegralCanonicalModel` at that boundary asks the *model* to have the
  extension property, and the EP is a property of the **pro-étale limit over
  the prime-to-`p` levels**.  Attaching a finite-level generic object and then
  demanding the EP of a model of it is exactly the mismatch the negative
  theorem exposes.

**Smallest source-faithful correction made.**  The boundary construction is
kept verbatim but the generic object becomes a parameter:

* `StandardModularGenericBoundary.genericInterpretation`,
  `StandardModularGenericBoundary.boundaryOfGeneric` — the level-blind modular
  boundary attached to *any* generic Shimura variety over the modular
  arithmetic generic base (the fixed boundary is the special case where that
  object is the level-three scheme);
* `StandardModularGenericBoundary.boundaryOfGeneric_functoriality_hom_isIso` —
  Deligne functoriality is still an isomorphism, for the same reason (all
  modular reflex primes coincide).

The production then instantiates the parameter with the generic fibre of the
**full** prime-to-`p` model
(`StandardModularHeckePrimeToPModel.ModularPrimeToPICM.genericObject`,
`.heckeBoundary`).  No arbitrary `B` was reintroduced, and nothing else in the
project was redesigned.

A by-product, and a genuine strengthening of the mathematics: Va3 6.1.2's two
deep cover clauses are now proved for **every** boundary of this shape and
**every** base integral canonical model, from smoothness alone —

* `StandardModularGenericBoundary.isIso_coverNormalizationMorphism`,
* `StandardModularGenericBoundary.coverNormalizationMorphism_isVasiuProEtaleCover` (clause (i)),
* `StandardModularGenericBoundary.coverNormalizationModel_isICM` (clause (ii)),

using `smooth_genericFibreProj_isNormalization_id` (a smooth model over an
integrally closed base is its own relative normalization in its generic fibre)
instead of the integral closedness of the level-three coordinate ring.  The
level-three-specific versions in `StandardModularCoverNormalizationTrivial` are
retained.

## Part A — the strong Hecke-equivariant layer is now load-bearing

`StandardModularHeckePrimeToPModel.ModularPrimeToPICM p hp` is the source-facing
base object.  Its fields are Va3's own clauses at the **full** object:

| field | source clause |
|---|---|
| `model` | `𝓜`, the integral model over `Spec O_(v)` |
| `action` | [Va3, 3.2.3 1)] the `G^ad(𝔸_f^p)`-action, on `primeToPGroup p hp = G^ad(𝔸_f^p)` |
| `levels` | the actual `FiniteLevelSystem`: a quotient `𝓜/H^p` for every **compact open** `H^p`, with its universal property |
| `baseLevel`, `isSmoothTower` | [Va3, 3.2.3 2)]: below `H₀` the quotients are smooth of finite type and the transitions are finite étale surjective |
| `model_surjective`, `model_extensionProperty` | [Va3, 3.2.3 1), 3), 6)] for the **full** model |
| `model_smooth` | Mathlib smoothness of the full model — carried because the repository's `ICMGeometry.IsIntegralCanonicalModel` includes it; flagged in the docstring as stronger than [Va3, 3.2.3 2)], which states smoothness of the finite levels |
| `levelThree*` | the fine level-three model **is** the compact-open quotient `𝓜/H^p(3)`, over `Spec O_(v)` |
| `fineLevel`, `witness*` | anti-vacuity: a finer compact open level and a group element that actually moves the projection to it |

Derived (not caller-selectable):

* `ModularPrimeToPICM.toEquivariantICM :
   HeckeICM.EquivariantIntegralCanonicalModelData` — the existing strong layer,
  with the generic action **constructed** by `HeckeICM.inducedGenericAction` and
  its equivariance the theorem `HeckeICM.inducedGenericAction_equivariant`;
* `ModularPrimeToPICM.heckeEtaleTower = HeckeICM.finiteEtaleTowerBelow …` — the
  existing pro-étale realization machinery, index type
  `{H : CompactOpenSubgroup G^ad(𝔸_f^p) // H ⊆ H₀}`;
* `ModularPrimeToPICM.IsProEtaleAtBaseLevel` — [Va3, 3.2.3 2)] in its pro-étale
  formulation, stated (not assumed) at the actual model;
* `ModularPrimeToPICM.baseTower : FiniteLevelTower …` — the **legacy** carrier,
  derived from the compact-open system;
* `ModularPrimeToPICM.heckeBoundary`,
  `ModularPrimeToPICM.heckeBoundary_baseModel_isICM`.

That the weak carrier is derived from the strong one is recorded as a
definitional identity:
`StandardModularHeckeProduction.heckeModularTransferData_baseModel_carrier :
 (heckeModularTransferData X five_le_p).baseModel.carrier = X.toEquivariantICM.model`.

## Part D — the genuine compact-open tower

1. **Nested compact-open levels** — indices are `CompactOpenSubgroup
   (primeToPGroup p hp)`, i.e. compact open subgroups of the actual point group
   `G^ad(𝔸_f^p)` in its coordinate-evaluation topology (the topology in which
   `AwayFromPLevel.IsCompactOpen` is stated).
2. **Actual finite-level quotients `𝓜/H^p`** — `FiniteLevelQuotient` with its
   universal property, one per compact open level.
3. **Actual transition maps** — `FiniteLevelSystem.transition`, *constructed*
   from the universal property.
4. **Finite étale and surjective transitions** —
   `ModularPrimeToPICM.transition_etale` (étale ∧ finite ∧ surjective below
   `H₀`).
5. **Compatibility with the Hecke action / quotient universal property** — by
   construction: `proj_transition`, `transition_structMor`, `transition_comp`.
6. **A transition proved non-isomorphic** —
   `ModularPrimeToPICM.transition_fineLevel_not_isIso`, from the new general
   criterion
   `StandardModularHeckePrimeToPModel.transition_not_isIso_of_moved_projection`:
   if `γ ∈ H₂` moves the projection to `𝓜/H₁` then `𝓜/H₁ → 𝓜/H₂` is not an
   isomorphism (the projection to `𝓜/H₂` is `γ`-invariant, and an isomorphic
   transition would transport that invariance).  Hence
   `ModularPrimeToPICM.baseTower_isNonconstant` and
   `heckeModularTransferData_baseTower_isNonconstant`.
7. **Pro-étale realization** — `heckeEtaleTower` is
   `HeckeICM.finiteEtaleTowerBelow`, and `IsProEtaleAtBaseLevel` is
   `ProEtale.IsVasiuProEtaleCover` of `𝓜 → 𝓜/H₀`.

The two-level cyclotomic tower is **not** used anywhere on the new path.

## Part C — demotion of the invalid production objects

Retained, but no longer load-bearing for the new path, and explicitly marked:

* `Va3LevelThreeExtensionProperty` — retained; refuted; now also
  `isEmpty_va3LevelThreeExtensionProperty`.
* `M1Production.fixedModularTransferData … hEP` — retained, with a docstring
  stating that it is superseded and can never be applied; the guard theorem is
  `not_nonempty_fixedModularProduction`.
* `M1Production.fixedModularBaseTower` (the cyclotomic component tower) and
  the `C` / `I` specializations at the `hEP` index — retained as finite-level
  mathematics and regressions.
* `StandardModularCoverNormalizationTrivial` — retained; its statements are the
  level-three instances of the general ones proved this round.

The negative theorem `not_va3LevelThreeExtensionProperty` is untouched.

## Verification

Exact signatures of the four endpoints (as printed by Lean):

```lean
@heckeModularTransferData : {p : ℕ} → {hp : Nat.Prime p} →
  (X : ModularPrimeToPICM p hp) → 5 ≤ p →
    CorrectedPreabelianTransferData p hp ModularCurveLiteralSemantics.boundary
      StandardModularGoodEmbedding.rankTwoBoundary
      (StandardModularGenericBoundary.boundaryOfGeneric p hp X.genericObject ⋯)

@ModularPrimeToPICM.toEquivariantICM : {p : ℕ} → {hp : Nat.Prime p} →
  ModularPrimeToPICM p hp → HeckeICM.EquivariantIntegralCanonicalModelData

@ModularPrimeToPICM.heckeEtaleTower : {p : ℕ} → {hp : Nat.Prime p} →
  (X : ModularPrimeToPICM p hp) → ProEtale.FiniteEtaleTower (X.levels X.baseLevel).Q

@ModularPrimeToPICM.baseTower : {p : ℕ} → {hp : Nat.Prime p} →
  (X : ModularPrimeToPICM p hp) →
    FiniteLevelTower (ModularCurveLiteralSemantics.basePrime p hp).localRing X.model

@heckeModularHonestM1Witness : {p : ℕ} → {hp : Nat.Prime p} →
  (X : ModularPrimeToPICM p hp) → (five_le_p : 5 ≤ p) →
    (sourceData : Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData
        (heckeModularTransferData X five_le_p)) →
      sourceData.HasNontrivialTransfer →
        HonestM1Witness p hp
          (ActualShimuraDatum.ofCorrected (heckeModularTransferData X five_le_p).hodgeCover)
          StandardModularGoodEmbedding.rankTwoBoundary
          (StandardModularGenericBoundary.boundaryOfGeneric p hp X.genericObject ⋯)
```

Axioms of the new load-bearing endpoints — `heckeModularTransferData`,
`toEquivariantICM`, `heckeEtaleTower`, `baseTower`, `baseTower_isNonconstant`,
`heckeBoundary_baseModel_isICM`, `heckeModularHonestM1Witness`,
`heckeModularTransferData_baseTower_isNonconstant`,
`not_nonempty_fixedModularProduction`, `coverNormalizationModel_isICM`,
`coverNormalizationMorphism_isVasiuProEtaleCover` — are in every case exactly

```
[propext, Classical.choice, Quot.sound]
```

## Report

1. **Which old invalid inputs disappeared.**  From the live production path:
   `hEP : Va3LevelThreeExtensionProperty` (refuted); the caller-selected
   `baseModel` and `baseModel_isICM`; the caller-selected `FiniteLevelTower`;
   the caller-selected tower-nonconstancy clause; and the two Va3 6.1.2 cover
   clauses, which are now theorems at every boundary of this shape.
2. **Is the finite `Y(3)` still used as the full ICM anywhere?**  Not on the new
   path.  On the new path `Y(3)` occurs exactly once, as the compact-open
   quotient `𝓜/H^p(3)` (`levelThreeIso`, `levelThree_quotient_iso`).  The old
   path in `M1Production` still contains the identification, but is proved
   uninhabitable and is marked superseded.
3. **Are tower indices actual compact opens?**  Yes:
   `CompactOpenSubgroup (primeToPGroup p hp)` with
   `primeToPGroup p hp = G^ad(𝔸_f^p)`; the étale tower's index type is the
   subtype of those contained in `H₀`.
4. **Exact remaining caller assumptions of the new path.**
   * `X : ModularPrimeToPICM p hp` — the prime-to-`p` Hecke-equivariant
     integral canonical model itself (its inhabitation is *not* claimed; this
     is the honest replacement of `hEP`, and unlike `hEP` it is not refuted).
     Note that it cannot be satisfied degenerately: `levelThreeIso` forces a
     genuine level-three quotient and `witness_moves` forces a nontrivial
     prime-to-`p` action.
   * `five_le_p : 5 ≤ p`.
   * For the M1 witness: Va3 Lemma 6.2.3's source package
     `Va3Lemma623SourceData` at the new carrier, and its
     `HasNontrivialTransfer`.
5. **Which existing `C` / `I` results need rewiring rather than reproving.**
   `StandardModularVa3ExactComponentComparison` (field `C`) and
   `StandardModularVa3SourceIntegralComponent` (field `I`) are stated for an
   arbitrary transfer datum over the *fixed* boundary
   (`modularModelGeometryBoundary`); their proofs use only
   (i) that the boundary's generic objects at the modular prime are the same at
   every index, (ii) that Deligne functoriality is an isomorphism there, and
   (iii) connectedness of the relevant scheme.  Items (i) and (ii) hold verbatim
   at `boundaryOfGeneric` (`boundaryOfGeneric_genericShimuraVariety_base`,
   `boundaryOfGeneric_functoriality_hom_isIso`), so these results should be
   *reindexed* to `boundaryOfGeneric`, not reproved; the only new input needed
   is connectedness of the new generic object and of the new cover model, which
   at the prime-to-`p` level is a property of `X` rather than a computation with
   the level-three coordinate ring.  `Va3LevelThreeExtensionProperty`-indexed
   evaluations of `C` and `I`
   (`M1Production.fixedModularVa3ComponentComparison`,
   `fixedModularVa3SourceIntegralComponent`) are the ones that must be
   re-derived at `heckeModularTransferData`.

## Accounting (frozen conventions of this round)

* syntactic historical count: **6/17**;
* honest portable Va3 source fields: **`E`, `A`, `hrestrict`, `hp2`**;
* `C`, `I`: reusable machinery, awaiting source-faithful rewiring (see 5 above);
* source-faithful anti-vacuity baseline: **12/14**; the cyclotomic tower is not
  counted towards it — the anti-vacuity clause `tower_nonconstant` is now
  discharged by the compact-open tower instead.

No new Va3 6.2.3 source field was proved this round.
