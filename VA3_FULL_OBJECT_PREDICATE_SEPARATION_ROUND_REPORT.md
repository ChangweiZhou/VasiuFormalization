# Round report — separating the full prime-to-`p` object from its finite compact-open quotients

Date: 2026-09-19 (third round of the day).  Toolchain: Lean v4.28.0 / Mathlib
v4.28.0 (pinned).  The whole library builds (`lake build`, 9020 jobs); the new
modules contain no `sorry`, no `admit`, no added `axiom`, no `unsafe`, and every
new endpoint verifies with `propext`, `Classical.choice`, `Quot.sound` only.

New modules:

* `RequestProject/Conditional/FullPrimeToPCanonicalModel.lean`
* `RequestProject/Conditional/HealthyRegularGenericActionExtension.lean`
* `RequestProject/Vasiu/StandardModularVa3FullObjectPredicate.lean`

No existing module was modified.  The corrected Va3 6.2.3 mathematics (the
corrected compact open `H₀⁺`, the deck quotient and deck torsor, the 17/17 source
fields, `H,R,P,G,T,F,V,K,Q,N`, the nontrivial transfer, `hproj`, full-model
quasi-compactness, the adelic topology, the corrected Hecke equivariance and the
tower nonconstancy) was not reopened and not reproved.

---

## Part A — Source audit (Va3 §3.2.3, and §6.2.3's use of it)

Verbatim source content, from `Va3_src/Va3_2003.tex`:

* **3.2.3 1)** — "An integral model of `Sh_H(G,X)` over `O` is a **faithfully
  flat** scheme `𝓜` over `O` together with a `G(𝔸_f^p)`-continuous action and a
  `G(𝔸_f^p)`-equivariant isomorphism `𝓜_L ⥲ Sh_H(G,X)_L`."
* **3.2.3 2)** — "`𝓜` is said to be **smooth** if there is a compact open
  subgroup `H₀` … such that for any inclusion `H₂ ⊂ H₁` of compact open
  subgroups of `H₀`, the natural morphism `𝓜/H₂ → 𝓜/H₁` is a finite étale
  morphism between **smooth schemes of finite type over `O`**.  In other words,
  `𝓜` is a **pro-étale cover** of the smooth scheme `𝓜/H₀` of finite type."
* **3.2.3 3)** — the extension property (EP), tested against healthy regular
  `O`-schemes.
* **3.2.3 6)** — an **integral canonical model** is a *smooth integral model in
  the sense of 2)* having the EP.
* **3.2.3.1 2)** — quotients `𝓜/H₀` of a normal integral model with the EP are
  separated.
* **6.2.3 (proof)** — "it is enough to show that `𝒞` is the generic fibre of a
  **regular formally smooth** `E(G₂,X₂)_(p)`-scheme `𝒞_p` having the **EP**, and
  on which `ℋ` acts continuously …, and there is a compact open subgroup `ℋ₀` of
  `ℋ` such that `𝒞_p` is naturally a **pro-étale cover of the smooth
  quasi-compact scheme `𝒞_p/ℋ₀`**."

### Source-to-Lean table

| source object | source properties | where they live in this repository |
| --- | --- | --- |
| the **full** prime-to-`p` object `𝓜` (`𝒞_p` in 6.2.3) | faithfully flat over `O` [3.2.3 1)]; continuous `G(𝔸_f^p)`-action [3.2.3 1)]; equivariant generic identification `𝓜_L ⥲ Sh_L` [3.2.3 1)]; EP [3.2.3 3)]; `𝓜 = lim_{H^p} 𝓜/H^p` and pro-étale over `𝓜/H₀` [3.2.3 2)]; quasi-compact over `O` [6.2.3]; regular formally smooth, hence healthy regular [6.2.3, 3.2.2 1)] | `FullHeckeICM.FullPrimeToPICM` fields `model_flat`, `model_surjective`, `action`, `isLimitOfLevels`, `isProEtaleAtBaseLevel`, `levelwiseExtension`; theorems `model_extensionProperty`, `quasiCompact_model`; **new**: `ICMGeometry.IsFullPrimeToPCanonicalModel` bundles exactly the clauses that are statements about `𝓜` |
| each finite compact-open quotient `𝓜/H^p`, `H^p ⊆ H₀` | **smooth of finite type** over `O`, quasi-compact, separated, surjective [3.2.3 2), 3.2.3.1 2)]; admissible healthy regular test scheme [3.2.2 1)] | `IsSmoothLevelTower` (field `isSmoothTower`); **new** derived bundle `FullPrimeToPICM.finiteLevelGeometry`, `FullPrimeToPICM.level_isHealthyRegular`, and their modular forms `ModularPrimeToPICM.finiteLevelGeometry`, `…level_isHealthyRegular` |
| the transitions `𝓜/H₂ ⟶ 𝓜/H₁` | finite étale surjective [3.2.3 2)] | `FullPrimeToPICM.transition_finiteEtale`, `heckeEtaleTower`, `ModularPrimeToPICM.baseTower` |
| the EP at a finite level | **not asserted by the source** | deliberately absent; refuted for the modular level three by `StandardModularLevelThreeNoExtensionProperty`, and `not_icm_at_two_comparable_levels` forbids two comparable levels from both carrying it |
| Mathlib `Smooth`/`LocallyOfFinitePresentation` of `𝓜` | **not asserted by the source** | refuted under a non-discrete Hecke action by `FullPrimeToPICM.not_smooth_model`, `not_locallyOfFinitePresentation_model` |

The audit did **not** import any Kisin-style reformulation: every row is a
sentence of Va3 §3.2.3 or of the proof of Va3 6.2.3.

---

## Part B — The smallest source-faithful full-object predicate

No duplicate structure was created.  `FullHeckeICM.FullPrimeToPICM` and its
modular specialisation `StandardModularHeckePrimeToPModel.ModularPrimeToPICM`
already encode the source notion of the *object*; what was missing was a
**predicate** phrased in the vocabulary the production consumes (a model plus a
generic Shimura variety).  That is now

```text
ICMGeometry.IsFullPrimeToPCanonicalModel T f xK e :=
  flat f ∧ surjective f ∧ quasiCompact f ∧ (e.hom ≫ xK = genericFibreStruct f) ∧
  HasExtensionProperty T f
```

(`RequestProject/Conditional/FullPrimeToPCanonicalModel.lean`), with the
boundary-level form `ModelGeometryBoundary.IsFullPrimeToPCanonicalModel`
(`RequestProject/Vasiu/StandardModularVa3FullObjectPredicate.lean`).  It contains
**no** `Smooth` and **no** `LocallyOfFinitePresentation`.

The expected ingredients of the round prompt are accounted for as follows.

| expected ingredient | status |
| --- | --- |
| actual full model over the arithmetic base | carrier field `model` / `modelStructure` |
| generic-object identification at the full level | predicate clause `genericIso_over` (the source's [3.2.3 1)]) |
| prime-to-`p` Hecke action | carrier field `action` (kept on the carrier, where the finite-level system needs it) |
| projective-limit realization by finite quotients | carrier field `isLimitOfLevels` |
| full-object extension property | **theorem** `model_extensionProperty`, consumed as the predicate clause `extensionProperty` |
| surjectivity / flatness | predicate clauses `surjective`, `flat` |
| quasi-compactness | **theorem** `quasiCompact_model`, consumed as the clause `quasiCompact` |
| finite-level quotient system and compatibility | carrier fields `levels`, `isSmoothTower`, `isProEtaleAtBaseLevel` |

The bridge that matters:

* `FullPrimeToPICM.isFullPrimeToPCanonicalModel` — Va3's full object satisfies
  the predicate given **only** the source's generic identification;
* `ActualModularProductionInput.baseModel_isFullICM_of_genericIso` — the same at
  the modular production index, with the exact adjoint generic object.

Compatibility bridges in both directions:

* `IsIntegralCanonicalModel.toFullPrimeToP` (finite-type ICM + quasi-compact ⟹
  full-object predicate), and its boundary-level form — so no earlier
  finite-type result is lost;
* `IsFullPrimeToPCanonicalModel.isIntegralCanonicalModel_of_smooth` — the exact
  strengthening.

---

## Part C — Finite-level geometry, recorded as derived theorems

`FullPrimeToPICM.finiteLevelGeometry` and `ModularPrimeToPICM.finiteLevelGeometry`
are **theorems, not fields**: below `H₀` a quotient is smooth, locally of finite
type, quasi-compact and surjective over the base.  `level_isHealthyRegular` adds
that a finite level is an admissible test scheme (Faltings, [Va3, 3.2.2 1)]).

The finite levels are **not** given the full-object extension property, and the
hostile regressions stay load-bearing as guards:

* `StandardModularLevelThreeNoExtensionProperty` — the level-three model does not
  have the EP;
* `StandardModularVa3PrimeToPLevelAudit.not_icm_at_two_comparable_levels` and
  `isIso_of_icm_comparison` — two comparable finite levels cannot both be the
  same full ICM;
* `FullPrimeToPICM.not_locallyOfFinitePresentation_model`, `not_smooth_model`,
  `not_isIntegralCanonicalModel_model` — the full object is not locally of finite
  presentation under a non-discrete Hecke action.

New this round, in the same spirit (guards, never production assumptions):

* `ActualModularProductionInput.not_exists_productionInput_baseModel_eq_of_action_nondiscrete`
  — **no `ActualModularProductionInput` can have Va3's full object as its base
  model when the Hecke action is non-discrete.**  This is the architectural
  defect stated as a theorem;
* `ActualModularProductionInput.not_coverModel_isICM_full_of_action_nondiscrete`
  — the same on the Hodge-cover side.

---

## Part D — Production signature: census, verdicts, and what was repaired

### Census of the live corrected production path

`ofPrimeToPFull` → `ActualModularProductionInput.baseModel_isICM` →
`CoverModelPresentation` (dependent parameter) → `correctedPreabelianTransferData`
→ `CorrectedPreabelianTransferData.baseModel_isICM`.  That field is consumed in
exactly five ways:

| use | what it actually needs | source-correct for the full object? |
| --- | --- | --- |
| `baseGenericIso = baseModel_isICM.choose`, `coverToBaseModelHom`, `targetGenericToBaseChange` | the generic identification only | **yes** — clause `genericIso_over` of the new predicate |
| `baseModel_surjective` | surjectivity | **yes** |
| `baseModel_extensionProperty` (→ `baseModelOverTargetPrime_extensionProperty`) | EP | **yes** — a theorem for `𝓜` |
| quasi-compactness of the ambient (Va3 6.2.3's `hqcBase`) | quasi-compactness | **yes** — a theorem for `𝓜` |
| `baseModel_smooth` (→ `baseModelOverTargetPrime_smooth`) | Mathlib `Smooth` | **no** — this is the whole residue |

`baseModel_smooth` is consumed at exactly four live places plus two structural
probes:

1. `Va3ComponentNormalization.baseIntegralAction` / `…_generic`
   (lines 1297, 1318) — through `ICMGeometry.extendGenericAction`;
2. `Va3ComponentNormalization.ambientModel_isICM` (line 1940) — the `smooth`
   field of Remark 3.2.15's ambient ICM;
3. `Va3ComponentNormalization.ambientModelOverStrict_isLocallyNoetherian`
   (line 2879) — via `LocallyOfFiniteType`, feeding local connectedness;
4. `StandardModularVa3DeckQuotientDerived.deckQuotientDerived_smooth`
   (line 224) — Va3 6.2.3's smoothness clause for `𝒞_p/𝒽₀`, load-bearing for
   `correctedHeckeInputsDerived.deckSmooth` and hence for the honest M1 witness;
5. (not live) `CorrectedPreabelianTransferData.actual_content`,
   `RepresentedPreabelianTransferModel.endpoint_holds` — structural probes;
6. (not live) `StandardModularGenericBoundary.isIso_coverNormalizationMorphism`
   and `StandardModularActualCoverNormalization.identityPresentation`, both at the
   *index-blind* boundary `boundaryOfGeneric`, which the actual objects refute
   anyway.

### Verdicts per site (the question the round asks)

1. **Action extension — does not need smoothness.**  `extendGenericAction` uses
   `hsm` exactly once, as `T.healthy_of_smooth f hsm`, i.e. only to certify that
   the model is an admissible *test* scheme.  The source's certification for the
   full object is "regular formally smooth, hence healthy" [Va3, 6.2.3,
   3.2.2 1)].  **Repaired this round**:
   `ICMGeometry.extendGenericActionOfHealthyRegular` performs the same
   construction from `T.IsHealthyRegular f`, and
   `extendGenericAction_eq_ofHealthyRegular` shows the existing smooth version is
   definitionally the special case, so nothing downstream is invalidated.
   *Residual*: the modular boundary's test class is
   `HealthyRegularTestClass.smoothTestClass`, for which `IsHealthyRegular = Smooth`;
   so on the modular index the repaired statement still consumes smoothness until
   the boundary's test class is enlarged to contain regular formally smooth
   schemes.  That enlargement is a separate, identified next step.
2. **`ambientModel_isICM`** — needs `Smooth` only as the `smooth` field of the
   finite-type predicate; its consumers (Remark 3.2.15) need normality/regularity,
   EP and flatness.  Classified as an interface artifact, not repaired this round
   because the restatement changes a frozen 6.2.3 statement.
3. **`ambientModelOverStrict_isLocallyNoetherian` / `…_locallyConnectedSpace`** —
   genuinely needs a *finite-type* object; source-correctly this is `𝒞_p/ℋ₀`, not
   `𝒞_p`.  This is a **genuine remaining source theorem** (route the component
   analysis through the compact-open quotient), not a mere artifact.
4. **`deckQuotientDerived_smooth`** — Va3 6.2.3 asserts smoothness and
   quasi-compactness of `𝒞_p/ℋ₀` where `ℋ₀` is a **compact open** subgroup.  The
   repository currently realises that quotient as the *full* ambient model, so it
   demands smoothness of a pro-object.  Also a **genuine remaining source
   theorem**: the deck quotient has to be taken to a finite compact-open level.

### What was and was not migrated

Migrated: the *clause* the production demands of the full ambient object is now
available in source-faithful form, and the endpoint states it separately from the
residue —

* `baseModel_isICM_iff_isFullICM_and_smooth`: for Va3's full object, the present
  production clause is **equivalent** to (source-faithful full-object predicate)
  ∧ (`Smooth 𝓜`).  Quasi-compactness is supplied internally, so the equivalence
  costs no new hypothesis;
* `targetMConclusion_ofFullObject`: the public Target-M endpoint with those two
  hypotheses displayed separately, proved from the existing
  `targetMConclusion_ofPrimeToPFull` with no weakening of the conclusion.

Not migrated: the field types of `ActualModularProductionInput` and
`CorrectedPreabelianTransferData` still read `IsIntegralCanonicalModel`.  Changing
them is blocked by sites 3 and 4 above, which need a *finite-type* ambient and
therefore require the 6.2.3 assembly's ambient interface to be split into the
pair (`𝓜`: EP, flat, quasi-compact; `𝓜/H₀`: smooth of finite type, locally
noetherian, deck quotient).  That split changes frozen 6.2.3 statements and was
not attempted blind; it is the identified next round.  `IsIntegralCanonicalModel`
was **not** globally redefined, and no parallel production stack was created.

---

## Part E — Classification of the Hodge-cover assumptions

| assumption | classification | evidence |
| --- | --- | --- |
| `coverPresentation` (existence of `𝓜₁` with an integral `ν₁ : 𝓜₁ ⟶ 𝓜` over `O_(v)` whose generic fibre is the Hodge-cover object) | **(2) genuine remaining source theorem** — [Va3, 6.1.2]; nothing in the repository constructs `𝓜₁` | — |
| `toBase_etale` | **(2) genuine remaining source theorem** at the *finite-level* reading; at the full-object reading [Va3, 6.1.2] gives a **pro-étale** cover, not an étale one, so the present étale form is partly (3) | `ProEtale.isVasiuProEtaleCover_of_etale_surjective` is the one-stage case |
| `toBase_surjective` | **(2)**, same clause of [Va3, 6.1.2] | — |
| `coverModel_isICM` | **(3) artifact of the finite-type interface**, on the same grounds as the base side: `𝓜₁` is a pro-étale cover, hence again a full prime-to-`p` object | **eliminated this round in its positive form**: `coverModel_isFullICM_of_genericIso` supplies the source-faithful clause from a carrier plus the generic identification, and `not_coverModel_isICM_full_of_action_nondiscrete` refutes the finite-type form for a non-discrete action |
| `coverModel_connected` | **(2) genuine remaining source theorem** — Va3 selects a connected component (`𝒞⁰`, `𝒞₂`); connectedness is a property of that selection | — |

Category (3) was eliminated on the cover side in the same sense as on the base
side: the source-faithful replacement clause exists, is derivable from a carrier
plus the generic identification, and the finite-type clause is provably
unavailable for a non-discrete action.  What remains on the cover side is the
construction of `𝓜₁` itself, which is category (2).

---

## Part F — Public endpoint and anti-vacuity audit

The strongest endpoint produced this round is

```text
ActualModularProductionInput.targetMConclusion_ofFullObject
```

whose ambient hypotheses are `hfull` (source-faithful, and derivable from a
carrier plus the generic identification) and `hsm : Smooth 𝓜`, displayed as a
separate, explicitly labelled Prop.  This is **not yet** an endpoint satisfying
the round's Part F requirement: it still carries `hsm`.  The honest statement of
the state of affairs is:

* the endpoint does **not** assume that a finite-level model is an integral
  canonical model in the full extension-property sense — the finite-level route
  is not used;
* the endpoint **does** still carry Mathlib smoothness of the full pro-object,
  now as one isolated named hypothesis rather than as a hidden field of a
  conflated predicate, and the repository simultaneously proves that hypothesis
  refutable for a non-discrete Hecke action;
* therefore the round does **not** claim Part F as achieved, and nothing in the
  repository asserts that it is.

### Non-vacuity audit of the remaining hypotheses

| hypothesis | vacuous? | note |
| --- | --- | --- |
| `X : ModularPrimeToPICM p hp` | unconstructed, not refuted | the carrier remains the K-CERT frontier; its clauses are individually inhabited (`trivialFullPrimeToPICM` inhabits `FullPrimeToPICM`, including the derived EP) |
| `hfull` (or the generic identification `e`, `he`) | not vacuous | supplied by `baseModel_isFullICM_of_genericIso` from `X` plus `e`, `he` alone |
| `hsm : Smooth 𝓜` | **refutable** | `not_baseModel_isICM_full_of_action_nondiscrete`; a carrier satisfying it must have a compact open level acting trivially, i.e. a discrete prime-to-`p` action |
| `coverPresentation`, `toBase_etale`, `toBase_surjective` | not vacuous, unconstructed | [Va3, 6.1.2] |
| `coverModel_isICM` | **refutable** if the cover is a full object with non-discrete action | `not_coverModel_isICM_full_of_action_nondiscrete`; source-faithful replacement available |
| `coverModel_connected` | not vacuous | [Va3, 6.2.3]'s component selection |
| anti-vacuity clauses of `HonestM1Witness` (nonconstancy of the tower, nontriviality of the transfer, quasi-compactness of the ambient) | discharged internally | unchanged from the previous round |

---

## Part G — Compatibility and migration

* The migration is additive: three new modules, no existing file modified, so no
  theorem body was rewritten and no conclusion weakened.
* Compatibility bridges for the old finite-type interface are provided in both
  the scheme-level and boundary-level namespaces
  (`IsIntegralCanonicalModel.toFullPrimeToP`, and the converse
  `…toIsIntegralCanonicalModel_of_smooth`).
* `ICMGeometry.IsIntegralCanonicalModel` is unchanged and remains the right
  predicate for ordinary finite-type models.
* The negative results are guards only; no production path assumes them.
* There is no parallel production stack: `targetMConclusion_ofFullObject` is the
  existing live endpoint `targetMConclusion_ofPrimeToPFull` with its ambient
  hypothesis decomposed.

---

## Verification

* Focused builds of each new module during development; full `lake build`
  completes with no errors.
* `rg` finds no `sorry`, `admit`, added `axiom` or `unsafe` in the new modules.
* `#print axioms` at the end of each new module reports exactly
  `[propext, Classical.choice, Quot.sound]` for: the full-object predicate
  bridges (`IsIntegralCanonicalModel.toFullPrimeToP`,
  `FullPrimeToPICM.isFullPrimeToPCanonicalModel`,
  `ModelGeometryBoundary.IsIntegralCanonicalModel.toFullPrimeToP`,
  `baseModel_isFullICM_of_genericIso`), the guards
  (`baseModel_isFullICM_and_not_isICM_of_action_nondiscrete`,
  `not_exists_productionInput_baseModel_eq_of_action_nondiscrete`,
  `not_coverModel_isICM_full_of_action_nondiscrete`), the decomposition
  (`baseModel_isICM_iff_isFullICM_and_smooth`), the healthy-regular action
  extension (`extendGenericActionOfHealthyRegular`,
  `extendGenericAction_eq_ofHealthyRegular`) and the public endpoint
  (`targetMConclusion_ofFullObject`).
* `Classical.choose` on the live path: `baseGenericIso = baseModel_isICM.choose`
  and `Classical.choose D.baseModel_isICM` (the unpinned generic identification —
  a non-canonicity, not a hidden assumption; the pinned alternatives
  `model_isICM_of_exists`, `coverNormalizationModel_isICM_of_presentation`
  already exist), `normalizationIso` (pinned by
  `normalizationIso_toBase`, from uniqueness of relative normalizations),
  `Classical.choice (descendedToAmbient_isVasiuProEtaleCover …)` (choice from a
  proved statement), and the EP extraction inside `extendedActionMap`
  (`ExistsUnique`, hence canonical).  No hidden compatibility assumption was
  found.

## Fixed four-milestone status (taxonomy unchanged)

| target | state | note after this round |
| --- | --- | --- |
| **K-IMP** | complete | unchanged |
| **K-CERT** | open | the carrier is still unconstructed; its ambient clause is now source-faithful |
| **M0-T** | open | unchanged |
| **M1** | open | the ambient clause splits as (source-faithful predicate) ∧ (`Smooth 𝓜`), the second refutable; the remaining program is the ambient-pair split of the 6.2.3 assembly |
