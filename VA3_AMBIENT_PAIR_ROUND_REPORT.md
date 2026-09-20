# Round report — the production ambient becomes an explicit pair `(𝓜 , 𝓜/H₀)`

Date: 2026-09-20.  Toolchain: Lean v4.28.0 / Mathlib v4.28.0 (pinned).  New
modules:

* `RequestProject/Conditional/FullAmbientModelPair.lean`
* `RequestProject/Vasiu/StandardModularVa3AmbientPair.lean`
* `RequestProject/Vasiu/StandardModularVa3AmbientPairConsumers.lean`

No existing module was modified, no statement was weakened, and none of the
frozen mathematics (the corrected `H₀⁺ = ⟨K(3), δ⟩`, the seventeen source
fields, the deck quotient / fpqc torsor, the corrected transfer nontriviality,
`va3WiringInputs_hproj`, the finite-adelic topology results,
`hbaseLevelCorrectedDerived`, `hequivCorrectedDerived`, tower nonconstancy,
`ICMGeometry.IsFullPrimeToPCanonicalModel`, or the source-fidelity audit) was
reopened.

All three new modules contain no `sorry`, no `admit`, no added `axiom` and no
`unsafe`; every endpoint verifies with `[propext, Classical.choice, Quot.sound]`.

---

## Part A — consumer census (written before the refactor)

Starting point: `ActualModularProductionInput.targetMConclusion_ofFullObject`.
Its ambient data flows

```
targetMConclusion_ofFullObject
  → targetMConclusion_ofPrimeToPFull
  → honestM1WitnessCorrectedFull → honestM1WitnessCorrectedDerived
  → correctedHeckeInputsDerived → deckQuotientDerived_{smooth,locallyOfFiniteType,quasiCompact}
  → CorrectedPreabelianTransferData.baseModel_isICM
      → baseModel_smooth / baseModel_surjective / baseModel_extensionProperty /
        baseGenericIso  (and their target-prime base changes)
```

| # | consumer | what it actually needs | classification | source justification |
| --- | --- | --- | --- | --- |
| 1 | `baseGenericIso`, `coverToBaseModelHom`, `targetGenericToBaseChange` | the generic identification of the ambient with the generic Shimura object of the index | **either member**, at its own level | [Va3, 3.2.3 1)] is stated for the model of the index; at a compact-open level it is the identification of `𝓜/H^p` with `Sh_{H}(G,X)` |
| 2 | `baseModel_surjective` → `baseModelOverTargetPrime_surjective` | surjectivity over `Spec O_(v)` | **either member** (derived for both) | [Va3, 3.2.3 1)] for `𝓜`; for `𝓜/H^p` it follows through the projection |
| 3 | ambient quasi-compactness (Va3 6.2.3's former `hqcBase`) | `QuasiCompact` | **either member** (theorem for both) | [Va3, 3.2.3 2)] for the quotients; `quasiCompact_model` for `𝓜` |
| 4 | `baseModel_extensionProperty` → `baseModelOverTargetPrime_extensionProperty`, and through it `va3TBase`, `ambientModel_isICM`, the `hom_ext` uniqueness at `Va3ComponentNormalization` line 2011 | Vasiu's EP | **FULL-object consumer** | [Va3, 3.2.3 3)]; the source asserts EP of `𝓜` only, and `StandardModularLevelThreeNoExtensionProperty` refutes it for the level-three quotient |
| 5a | `Va3FiniteAdelicMapCompatibility.baseIntegralAction` / `…_generic` (via `ICMGeometry.extendGenericAction`) | a healthy-regular certificate for the ambient, plus its EP | **FINITE-level** for the certificate (Faltings, [Va3, 3.2.2 1)]), **FULL-object** for the EP | smoothness is used only as `T.healthy_of_smooth`; the repaired `extendGenericActionOfHealthyRegular` shows this |
| 5b | `Va3EffectiveGaloisComponentDescent.ambientModel_isICM` (Remark 3.2.15's ambient) | `Smooth` **and** EP of one and the same object | **mixed — the only genuinely conflated site** | [Va3, 3.2.15] is applied to a finite-type ambient; the EP is a clause of `𝓜` |
| 5c | `ambientModelOverStrict_isLocallyNoetherian`, `…_locallyConnectedSpace`, and the represented components built on them | local noetherianity of a finite-type scheme | **FINITE-level consumer** | [Va3, 3.2.3 2)]: finite type belongs to `𝓜/H^p` |
| 5d | `deckQuotientDerived_smooth`, `…_locallyOfFiniteType`, `…_quasiCompact` (Va3 6.2.3's clauses for `𝒞_p/𝒽₀`) | `Smooth`, `LocallyOfFiniteType`, `QuasiCompact` of the ambient | **FINITE-level consumer** | [Va3, 6.2.3]: `𝒞_p/ℋ₀` is *smooth quasi-compact of finite type*; `𝒞_p` is only its pro-étale cover |

The classification was taken from the Va3 source audit of the previous round
(`VA3_FULL_OBJECT_PREDICATE_SEPARATION_ROUND_REPORT.md`, Part A), not from the
existing Lean field placement.

**Conclusion of the census.**  Sites 5c and 5d must be fed a finite compact-open
quotient; site 4 is a statement about the full object; site 5b wants both of
them at once.  A single overloaded `baseModel` therefore cannot be
source-faithful, and the repair is the ambient pair.

---

## Part B — the ambient-pair interface

### Generic form — `FullHeckeICM.FullAmbientPair`

`RequestProject/Conditional/FullAmbientModelPair.lean`.  Fields: a
`FullPrimeToPICM` carrier (`full`), a compact open subgroup `level` with
`level_le : level ≤ full.baseLevel`, and the generic identification
`genericIso`, `genericIso_over` of [Va3, 3.2.3 1)].  **Nothing else is
assumed.**

Derived — full side:

* `isFullPrimeToPCanonicalModel` — `ICMGeometry.IsFullPrimeToPCanonicalModel`
  for the full member (flat, surjective, quasi-compact, generic identification,
  EP);
* `full_flat`, `full_surjective`, `full_quasiCompact`,
  `full_extensionProperty`, `fullAction`.

Derived — finite side (`finiteModel := 𝓜/H₀`, `finiteStruct`):

* `finite_smooth`, `finite_locallyOfFiniteType`, `finite_quasiCompact`,
  `finite_surjective`;
* `finite_isHealthyRegular` (Faltings, [Va3, 3.2.2 1)]);
* `transition_finiteEtale` — the finite-étale level-transition data.

Bridge:

* `projection : 𝓜 ⟶ 𝓜/H₀` with `projection_structMor`,
  `projection_invariant`, `projection_isQuotient`, `projection_universal`
  (the universal property **is** the comparison — no extra "comparison iso"
  field was introduced), `projection_isProEtale`, and
  `proEtaleCoverOfSmoothQuasiCompact`, which is the exact sentence of
  [Va3, 6.2.3] about the ambient object.

Action descent along the bridge (new, and the first of the two theorems that
Part D identifies as needed to remove the residual):

* `descend`, `projection_descend`, `descend_over`, `descend_unique`,
  `descend_comp_inv`, `descendedAutOver`, `projection_descendedAutOver` — for
  every `γ` normalising `H₀` the prime-to-`p` action on `𝓜` descends to an
  automorphism of `𝓜/H₀` over the arithmetic base, compatibly with the bridge,
  **from the universal property of the quotient alone**.

Guard: `not_smooth_fullStruct` — the finite member's smoothness may not be
transported to the full member.

Separatedness is not in the interface: no live consumer asks for it (the
production consumes quasi-compactness and local finite type), so it was not
added.

### Modular form — `StandardModularActualProduction.ModularAmbientPair`

`RequestProject/Vasiu/StandardModularVa3AmbientPair.lean`.  Fields: the
source-faithful carrier `ModularPrimeToPICM` and the generic identification of
the **full** object with the exact adjoint generic object of the production
index.  `toFullAmbientPair` exhibits it as an instance of the generic interface
with `level := fineLevel`.

Derived: `full_isFullPrimeToPCanonicalModel` (boundary-level, the theorem of the
previous round), `full_flat/surjective/quasiCompact/extensionProperty`;
`finite_smooth/locallyOfFiniteType/quasiCompact/surjective/isHealthyRegular`,
`transition_finiteEtale`; `projection`, `projection_structMor`,
`projection_invariant`, `projection_isQuotient`, `projection_universal`;
`proEtaleCoverOfSmoothQuasiCompact`; `exists_descendedAction` (the action
descent at the modular index); and the guards `not_smooth_fullModel`,
`separation`.

---

## Part C — migration of the two known finite-type consumers

The live production is now run through the **finite** member:

```
ActualModularProductionInput.ofAmbientPair P e he hep …
  = ofPrimeToP P.carrier (ambientClause_ofAmbientPair P e he hep) …
ofAmbientPair_baseModel : (ofAmbientPair …).baseModel = P.finiteModel   (rfl)
```

so that every finite-type consumer receives `𝓜/H^p_fine`:

* `ofAmbientPair_baseModel_finiteTypeGeometry` — the ambient object handed to
  the downstream 6.2.3 assembly is `Smooth`, `LocallyOfFiniteType` and
  `QuasiCompact`, by `ModularAmbientPair.finite_smooth` etc., i.e. by
  [Va3, 3.2.3 2)];
* **Consumer 1** —
  `ambientOverStrict_isLocallyNoetherian_ofAmbientPair`,
  `ambientOverStrict_locallyConnectedSpace_ofAmbientPair`
  (`RequestProject/Vasiu/StandardModularVa3AmbientPairConsumers.lean`): the
  strict-henselization component geometry of [Va3, 6.2.3] now runs over the
  finite member;
* **Consumer 2** — `deckQuotient_smooth_ofAmbientPair`,
  `deckQuotient_finiteType_ofAmbientPair`, and the whole package
  `correctedHeckeInputs_ofAmbientPair`: Va3 6.2.3's smoothness, local finite
  type and quasi-compactness clauses for `𝒞_p/𝒽₀` hold with the ambient
  quotient being a finite compact-open level, not the pro-object.  The already
  proved corrected quotient / Remark 3.2.15 machinery is reused unchanged.

The full member is not discarded: the pair keeps it with the extension property,
faithful flatness, quasi-compactness and the whole prime-to-`p` action.

---

## Part D — the residual `Smooth 𝓜` at the public endpoint

`ActualModularProductionInput.targetMConclusion_ofAmbientPair` is the strongest
public endpoint of the round.  **It carries no `Smooth` hypothesis on the full
prime-to-`p` object**; the smoothness that the 6.2.3 assembly consumes is the
theorem `ModularAmbientPair.finite_smooth` about `𝓜/H^p_fine`, and the full
object enters through `ModularAmbientPair.full_isFullPrimeToPCanonicalModel`,
which is a theorem given only the generic identification.

`baseModel_isICM_iff_isFullICM_and_smooth` and
`targetMConclusion_ofFullObject` are retained unchanged, as the audit /
regression recording why the old single-object interface was too strong.

### What the pair endpoint still assumes, stated exactly

Two source clauses at the **finite** member (`𝓜/H^p_fine`), both of them
[Va3, 3.2.3]:

1. `e`, `he` — the generic identification of `(𝓜/H^p_fine)_K` with the exact
   adjoint generic object of the production index;
2. `hep : ICMGeometry.HasExtensionProperty (smoothTestClass O_(v))
   (𝓜/H^p_fine ⟶ Spec O_(v))` — the extension property **of that finite
   level**.

Clause 2 is the one consumer the round did **not** migrate, and it is reported
here rather than hidden: it is exactly the shape that Part E flags.  The level
audit keeps it refutable at the level-three level
(`StandardModularLevelThreeNoExtensionProperty`,
`not_isIntegralCanonicalModel_levelThreeQuotient`), so `hep` is a statement
about a strictly finer prime-to-`p` level and can never be discharged at level
three.

### The exact theorems that would remove clause 2

The two live consumers of the ambient EP are, in the notation of
`RequestProject/Conditional/Va3ComponentNormalization.lean`:

* the action extension

  ```lean
  Va3FiniteAdelicMapCompatibility.baseIntegralAction :
    FiniteLevel.HeckeAction P.baseAmbientGroup D.baseModelOverTargetPrime.structureMorphism
  ```

  The required replacement theorem is **proved this round**, from the universal
  property of the quotient alone — with no extension property of a finite level
  and no smoothness of `𝓜`:

  ```lean
  FullAmbientPair.descend, FullAmbientPair.projection_descend,
  FullAmbientPair.descend_over, FullAmbientPair.descend_unique,
  FullAmbientPair.descendedAutOver, FullAmbientPair.projection_descendedAutOver
  ModularAmbientPair.exists_descendedAction
  ```

  (`descendedAutOver γ : AutOver P.finiteStruct` for `γ` normalising `H₀`, with
  `P.projection ≫ (descendedAutOver γ).toHom = (P.fullAction γ).toHom ≫
  P.projection`).  What is *not* done is re-routing the frozen definition
  `baseIntegralAction`, which is currently phrased through
  `ICMGeometry.extendGenericAction` and therefore reads the ambient's EP; that
  rewiring changes a frozen 6.2.3 statement and also requires the source's
  normalisation clause (the ambient group element must normalise the production
  level) to be carried at the production index;

* the compact-quotient EP descent

  ```lean
  StandardModularVa3BaseModelQuotient.va3TBase :
    Va3CompactQuotientExtensionPropertyDescent … ,
  ```

  whose single obligation is
  `ICMGeometry.HasExtensionProperty T (baseModelQuotient …).structMor`, i.e. the
  EP of the ambient quotient.  Its **existence half is proved this round**,
  conditionally on generic liftability along the bridge:

  ```lean
  FullAmbientPair.exists_extension_finite_of_full
  ```

  (lift the test `K`-morphism to `𝓜_K`, extend by the EP of the full object,
  push down through the projection).  What is still missing is therefore only
  (i) the liftability hypothesis `hlift` — false at too coarse a level, which is
  exactly the content of the level audit — and (ii) the uniqueness half, i.e.
  schematic density of the generic fibre in the finite member.  The shape of the
  full statement would be:

  ```lean
  theorem hasExtensionProperty_finiteLevel_of_full
      (P : FullAmbientPair Γ O T V xK)
      (hlift : ∀ ⦃Y : Scheme.{0}⦄ (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
        ∀ u : genericFibre fY ⟶ genericFibre P.finiteStruct,
          u ≫ genericFibreStruct P.finiteStruct = genericFibreStruct fY →
          ∃ ũ : genericFibre fY ⟶ genericFibre P.fullStruct,
            ũ ≫ genericFibreStruct P.fullStruct = genericFibreStruct fY ∧
            genericFibreMap P.projection P.projection_structMor ∘ ũ = u) :
      HasExtensionProperty T P.finiteStruct
  ```

  — the EP of the finite member from the EP of the full member, conditional on
  generic liftability along the pro-étale projection.  The hypothesis `hlift` is
  **not** available in general (it is false at level three), so this is a genuine
  remaining source theorem about which levels the production may use, not an
  interface artifact.

Site 5b of the census (`ambientModel_isICM`, Remark 3.2.15's ambient) demands
`Smooth` **and** EP of one object; over the pair endpoint it is satisfied by the
finite member, using `hep`.  It is the reason clause 2 is still load-bearing.

---

## Part E — hostile checks

Searched the dependency cone of the pair endpoint for statements *asserting*:

| forbidden assertion | found? |
| --- | --- |
| a finite compact-open quotient has the full Va3 extension property | **not asserted anywhere**; it occurs only as the explicit hypothesis `hep` (and `Va3CompactQuotientExtensionPropertyDescent`'s obligation discharged from it), reported in Part D |
| the full pro-object is locally of finite presentation | no; only as the hypothesis of the refutations `not_locallyOfFinitePresentation_model`, `exists_level_action_trivial_of_lfp` |
| the full pro-object is Mathlib smooth | no; every occurrence of `Smooth 𝓜` in the repository is a hypothesis of a conditional statement (`baseModel_isICM_full_of_smooth_of_genericIso`, `isICM_of_smooth`, …) or the negated conclusion of a guard (`not_smooth_model`, `ModularAmbientPair.not_smooth_fullModel`) |
| finite-level and full generic objects are identified by reflex data alone | no; the generic identification is always an explicit argument (`e`, `he`) at a named index |
| the rejected level-three finite model is an ICM | no; refuted by the retained regressions |

Negative regressions retained and load-bearing (unchanged, still building):

* `StandardModularVa3PrimeToPLevelAudit.not_isIntegralCanonicalModel_levelThreeQuotient`;
* `StandardModularVa3PrimeToPLevelAudit.not_isIntegralCanonicalModel_productionBaseModel_of_fineLevel_eq_levelThree`;
* `StandardModularLevelThreeNoExtensionProperty.not_va3LevelThreeExtensionProperty`;
* `FullPrimeToPICM.not_smooth_model`, `not_locallyOfFinitePresentation_model`,
  `not_isIntegralCanonicalModel_model`;
* `ActualModularProductionInput.not_baseModel_isICM_full_of_action_nondiscrete`,
  `not_exists_productionInput_baseModel_eq_of_action_nondiscrete`,
  `not_coverModel_isICM_full_of_action_nondiscrete`;
* new this round: `ModularAmbientPair.not_smooth_fullModel`,
  `ModularAmbientPair.separation`.

---

## Exit criteria

| # | criterion | status |
| --- | --- | --- |
| 1 | the live production carrier explicitly separates `𝓜` and `𝓜/H₀` | **met** — `ModularAmbientPair`, with `ofAmbientPair` building the production over the finite member and keeping the full member with its EP and action |
| 2 | all Mathlib-smooth / finite-type consumers use the finite level | **met** — `ofAmbientPair_baseModel_finiteTypeGeometry`, `ambientOverStrict_isLocallyNoetherian_ofAmbientPair`, `deckQuotient_smooth_ofAmbientPair`, `correctedHeckeInputs_ofAmbientPair` |
| 3 | all EP / full-action consumers use the full object | **partially met** — the full object's EP and action are theorems of the pair (`full_extensionProperty`, `fullAction`, `full_isFullPrimeToPCanonicalModel`), but the two *live* EP consumers (`baseIntegralAction`, `va3TBase`) still read the EP of the production's ambient, hence of the finite member; the exact theorems that would re-route them are stated in Part D |
| 4 | the residual `Smooth 𝓜` disappears from the strongest public endpoint | **met** — `targetMConclusion_ofAmbientPair` has no smoothness hypothesis on the full object; `targetMConclusion_ofFullObject` and `baseModel_isICM_iff_isFullICM_and_smooth` remain only as the audit/regression |
| 5 | full build succeeds | **met** |
| 6 | no `sorry`, `admit`, added axiom or unsafe declaration | **met** |
| 7 | print axioms for the new constructor and endpoint | **met** — `#print axioms` at the end of each new module; all report `[propext, Classical.choice, Quot.sound]` |

**Honest summary of the price.**  The round replaced one refutable ambient
clause by another, and made the choice explicit rather than hidden: the
full-object route needed `Smooth 𝓜` (refutable for a non-discrete action), the
pair route needs the extension property of `𝓜/H^p_fine` (refutable at level
three, so a constraint on which level the production may use).  What is new is
that both are now visible as properties of *different* named members of one
ambient pair, with the quotient projection as the bridge, and that every
finite-type consumer is provably fed the finite member.
