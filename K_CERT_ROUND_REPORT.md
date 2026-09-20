# K-CERT round report — the actual modular prime-to-`p` carrier

New modules (no existing module was modified):

* `RequestProject/Vasiu/StandardModularPrimeToPCompactOpenLevels.lean`
* `RequestProject/Vasiu/StandardModularActualPrimeToPCarrier.lean`
* `RequestProject/Vasiu/StandardModularActualPrimeToPProduction.lean`

Part A's field-by-field audit is `K_CERT_PART_A_FIELD_AUDIT.md`.

## Part A — audit

See `K_CERT_PART_A_FIELD_AUDIT.md` for the `field | existing producer | exact
gap | source item` table over all fields of
`StandardModularHeckePrimeToPModel.ModularPrimeToPICM`, written after inspecting
`StandardModularHeckePrimeToPModel`, `FullHeckeICM`,
`StandardModularPrimeToPGenericWiring`, the finite-level quotient layer
(`FiniteLevelIntegralModels`), the pro-étale layer
(`ProEtaleExtensionPropertyDescent`), the concrete modular level layer
(`StandardModularAdjointPrimeToPLevel`, `StandardModularGL2PrimeToPPrincipalLevel`)
and the FLT donor ledger.  Summary: eight of the twenty fields are closed by
actual modular data in this round; twelve remain, and they are exactly the
geometric clauses of [Va3, 3.2.3 1), 2), 3)] about the pro-object `𝓜`.

## What is now actual, not chosen

* **[Va3, §2.1] for `G^ad(𝔸_f^p)`**, three theorems rather than three instance
  fields: `primeToPGroup_isTopologicalGroup`, `primeToPGroup_locallyCompact`
  (from the compact open principal level `K(3)^p`), and
  `primeToPGroup_totallyDisconnected` (through
  `rationalAwayFromPAdeleRing_totallyDisconnected`, proved here for the
  away-from-`p` restricted product exactly as
  `totallyDisconnectedSpace_finiteAdeleRing` is for the full adele ring).
* **The three production levels.**  `modularPrimeToPPrincipalLevel p hp c`
  repackages the existing `standardModularAdjointPrimeToPAwayFromPLevel` as a
  `CompactOpenSubgroup (primeToPGroup p hp)`; no new level system is introduced.
  `actualBaseLevel = actualLevelThree = K(3)^p`, `actualFineLevel = K(N)^p`.
* **The two inclusion clauses.**  `modularPrimeToPPrincipalLevel_antitone`
  (`K(M)^p ⊆ K(N)^p` for `N ∣ M`, via `awayFromPIntegralMultiple_of_dvd`) gives
  `fineLevel_le`; `levelThree_le` is `le_rfl`.

## Part B — generic identification

The generic semantics of the actual carrier are those of the exact production
package: `ActualModularPrimeToPSource.levelThreeQuotientGenericIso`,
`fullToCoverGenericHom`, `fullToAdjointGenericHom` are
`StandardModularPrimeToPGenericWiring` at the actual carrier, and the ambient
pair's full-object clause
`actual_full_isFullPrimeToPCanonicalModel` is stated over
`actualModularBoundary (exactModularGenericPackage p hp five_le_p)` at the
adjoint prime-to-`p` finite adelic level of index three.
`ModularPrimeToPICM.heckeBoundary` is not used anywhere in the new chain; it
survives only as the retained level-blind regression.

## Part C — full extension property

Not postulated.  `ActualModularPrimeToPSource.model_extensionProperty` is
`ModularPrimeToPICM.model_extensionProperty`, i.e.
`FullPrimeToPICM.model_extensionProperty`, i.e.
`ProEtaleEP.hasExtensionProperty_of_levelwise` applied to the projective-limit
clause and the level-wise clause.  Those two clauses are stored in the source
datum in exactly the already-formalized shape (the `isLimitOfLevels` and
`levelwiseExtension` fields have the same types as the corresponding fields of
`ModularPrimeToPICM`), so no compatibility layer is needed.  There is no
redundant EP field in the actual structure to remove.

## Part D — finite-level geometry

For every compact open level below `K(3)^p`, at the actual carrier:
`finiteLevelGeometry` (smooth, locally of finite type, quasi-compact,
surjective), `isQuotient` (the quotient universal property),
`transition_finiteEtale` (finite étale surjective transitions) and
`level_isHealthyRegular`.  None of these is used to infer anything about the
full object: `Smooth 𝓜` appears nowhere in the new modules.

## Part E — anti-vacuity

At the actual carrier: `fineLevel_lt_levelThree` (`K(N)^p ⊊ K(3)^p`),
`witness_moves'` (an element moves the finer quotient),
`transition_fineLevel_not_isIso` (the transition `𝓜/K(N)^p → 𝓜/K(3)^p` is not an
isomorphism), `action_witness_ne_one` (the full action is nontrivial) and
`baseTower_isNonconstant`.  All are the existing theorems of
`ModularPrimeToPICM`, instantiated; no new artificial tower is created.

## Part F — endpoint

* `actualModularPrimeToPICM` — the carrier with the residual source clauses as
  **individual** arguments (twelve clauses, listed below);
* `actualModularAmbientPair`, `actualHonestM1Witness`,
  `targetMConclusion_ofActualModularSource` — the live M1 path with **no**
  `X : ModularPrimeToPICM` caller input.

### The individually exposed residual arguments

1. `model` — the pro-object `𝓜` over `Spec O_(v)` [Va3, 3.2.3 1)];
2. `action` — the `G^ad(𝔸_f^p)`-action on `𝓜` [Va3, 3.2.3 1)];
3. `levels` — the compact-open quotients with their universal property
   [Va3, 3.2.3 2)];
4. `isSmoothTower` — smooth finite-type quotients, finite étale transitions
   below `K(3)^p` [Va3, 3.2.3 2)];
5. `model_surjective`, 6. `model_flat` — faithful flatness [Va3, 3.2.3 1)];
7. `isProEtaleAtBaseLevel` — `𝓜` is a pro-étale cover of `𝓜/K(3)^p`
   [Va3, 3.2.3 2)];
8. `isLimitOfLevels` — `𝓜 = lim 𝓜/H^p` [Va3, 3.2.3 2)];
9. `levelwiseExtension` — the classical level-wise extension clause
   [Va3, 3.2.3 3)];
10. `levelThreeIso` (+ `levelThreeIso_over`) — `𝓜/K(3)^p` is the actual integral
    fine level-three model;
11. `witness`, `witness_mem` — an element of `K(3)^p`;
12. `witness_moves` — it moves the projection to `𝓜/K(N)^p`.

Downstream of the carrier the endpoint still takes the residual clauses of the
previous rounds — the generic identification of the full object
(`fullGenericIso`), the generic identification and the **finite-level**
extension property of the ambient finite member (`e`, `he`, `hep`), and the
Hodge-cover presentation data.  Those were already the residual of the
ambient-pair round and are unchanged here.

## The obstruction: no finite-level truncation can be the carrier

`levelThree_proj_not_isIso`: for **any** `ModularPrimeToPICM p hp` with `p ≥ 5`,
the compact-open projection `𝓜 ⟶ 𝓜/H^p(3)` is not an isomorphism.  Otherwise
`ICMGeometry.hasExtensionProperty_of_iso` would transport the extension property
of `𝓜` (a theorem of the structure) to the integral fine level-three model,
contradicting
`StandardModularLevelThreeNoExtensionProperty.not_hasExtensionProperty_modularIntegralLevelThreeModel`.

This is why the twelve residual clauses cannot be discharged by any object
already in the repository: every integral modular model formalized here is a
finite-level one.

## Hostile audit

The new carrier and endpoint do **not** depend on:

* *finite-level EP* — the carrier's extension clause is the level-wise clause
  for morphisms coming from the **full** generic fibre; the finite-level EP
  `hep` enters only downstream, as the retained residual of the ambient-pair
  round, and is not used to build the carrier;
* *the level-three model being an ICM* — only `levelThreeIso` is used, never
  `Va3LevelThreeExtensionProperty` (which is refuted);
* *an index-blind boundary* — `heckeBoundary` is unused; the generic semantics
  are `actualModularBoundary (exactModularGenericPackage …)`;
* *a trivial full model* — `trivialFullPrimeToPICM` is unused, and
  `levelThree_proj_not_isIso` forbids truncated models;
* *an arbitrary generic identification* — `fullGenericIso` targets the exact
  adjoint generic object of the production index;
* *an arbitrary compact-open tower* — the base, level-three and finer levels are
  the actual principal prime-to-`p` levels `K(3)^p ⊇ K(N)^p` of `G^ad(𝔸_f^p)`,
  with the actual inclusion between them;
* *an arbitrary Hecke action* — the action is an action of the actual
  prime-to-`p` point group; it remains a source clause (residual 2 above), with
  its nontriviality pinned at the actual levels by residuals 11–12.

`#print axioms` on the new carrier, its full EP theorem, its nonconstant-tower
theorem and the endpoint reports only `propext`, `Classical.choice`,
`Quot.sound`.

## Exit criterion: not yet met

The live M1 path no longer takes `X : ModularPrimeToPICM` as a caller input, and
the carrier's group, topology, levels, inclusions, generic wiring, extension
property, finite-level geometry and anti-vacuity are actual.  But the carrier is
**not** yet constructed from concrete modular data: the twelve clauses above are
still hypotheses, and by `levelThree_proj_not_isIso` they genuinely require the
pro-étale modular tower (all prime-to-`p` levels) together with
Néron–Ogg–Šafarevič at full prime-to-`p` level.  K-CERT therefore remains open,
with its residual reduced to that list and no longer hidden behind an opaque
carrier argument.
