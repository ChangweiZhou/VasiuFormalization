# K-CERT, Part A — field-by-field audit of `ModularPrimeToPICM`

Scope: `VasiuICM.StandardModularHeckePrimeToPModel.ModularPrimeToPICM p hp`
(`RequestProject/Vasiu/StandardModularHeckePrimeToPModel.lean`), the
source-faithful carrier of the **full** prime-to-`p` object `𝓜` of
[Va3, 3.2.3 1), 2), 3)].

Inspected before writing anything new, as required:

* `StandardModularHeckePrimeToPModel` (the structure and its derived layer:
  `toFull`, `model_extensionProperty`, `baseTower`, `heckeBoundary`);
* `FullHeckeICM` (`RequestProject/Conditional/FullPrimeToPHeckeICM.lean`:
  `FullPrimeToPICM`, `model_extensionProperty`, `trivialFullPrimeToPICM` —
  **not used**);
* `StandardModularPrimeToPGenericWiring` (`levelThreeQuotientGenericIso`,
  `fullToCoverGenericHom`, `fullToAdjointGenericHom`, `fullToTargetGenericHom`,
  `productionPackage`);
* the exact finite-level quotient layer
  (`RequestProject/Conditional/FiniteLevelIntegralModels.lean`:
  `CompactOpenSubgroup`, `IsFiniteLevelQuotient`, `FiniteLevelQuotient`,
  `FiniteLevelSystem`, `IsSmoothLevelTower`);
* the pro-étale realization layer
  (`RequestProject/Conditional/ProEtaleExtensionPropertyDescent.lean`:
  `hasExtensionProperty_of_levelwise`; `ProEtale.IsVasiuProEtaleCover`);
* the concrete modular level layer (`StandardModularGL2PrimeToPPrincipalLevel`,
  `StandardModularAdjointPrimeToPLevel`: the actual principal prime-to-`p`
  levels `K(N)^p ⊂ G^ad(𝔸_f^p)` and their compact-openness);
* the FLT donor ledger (`FLT_REUSE_LEDGER.md`,
  `third_party/fermats-last-theorem`): the only adelic donor material is local
  compactness of the finite adele ring; **no modular-curve tower, no
  Néron–Ogg–Šafarevič, no pro-étale modular limit is available there**.

No finite-level system is duplicated below: the concrete levels constructed in
this round are exactly the existing `standardModularAdjointPrimeToPAwayFromPLevel`
principal levels, repackaged as `CompactOpenSubgroup (primeToPGroup p hp)`.

## The table

| field | existing producer | exact gap | source item |
| --- | --- | --- | --- |
| `topGroup` | `AffineGroupHopf.Points.isTopologicalGroup_evaluationTopology` at `G^ad`, `𝔸_f^p` | none — **internally constructed** this round (`primeToPGroup_isTopologicalGroup`) | [Va3, §2.1] |
| `locallyCompact` | `StandardModularAdelicLocalCompactness.locallyCompactSpace_of_compactOpen` + compact-openness of `K(3)^p` | none — **internally constructed** (`primeToPGroup_locallyCompact`) | [Va3, §2.1] |
| `totallyDisconnected` | `AffineGroupHopf.Points.totallyDisconnectedSpace_evaluationTopology` + total disconnectedness of `𝔸_f^p` (proved this round, mirroring `totallyDisconnectedSpace_finiteAdeleRing`) | none — **internally constructed** (`primeToPGroup_totallyDisconnected`) | [Va3, §2.1] |
| `model` | none | **genuine remaining theorem/object**: the pro-object `𝓜 = lim_{H^p} 𝓜/H^p`. The only integral modular models in the repository are the *finite-level* ones (`modularIntegralLevelThreeModel`), and `levelThree_proj_not_isIso` (this round) proves that no such finite-level model can be `𝓜` | [Va3, 3.2.3 1)] |
| `action` | none | **genuine**: the `G^ad(𝔸_f^p)`-action on `𝓜` by `O_(v)`-automorphisms | [Va3, 3.2.3 1)] |
| `levels` | none | **genuine**: the compact-open quotients `𝓜/H^p` *with their universal property*, for every compact open level | [Va3, 3.2.3 2)] |
| `baseLevel` | `standardModularAdjointPrimeToPAwayFromPLevel p hp (index 3)` | none — **internally constructed** (`modularPrimeToPPrincipalLevel p hp 3`) | [Va3, 3.2.3 2)] |
| `isSmoothTower` | smoothness of the level-three member only (`StandardModularIntegralLevelThreeSmooth`) | **genuine**: smoothness/finite type of *every* quotient below `K(3)^p` and finite étaleness of every transition | [Va3, 3.2.3 2)] |
| `model_surjective` | none | **genuine** (clause of faithful flatness of the pro-object) | [Va3, 3.2.3 1)] |
| `model_flat` | none | **genuine** | [Va3, 3.2.3 1)] |
| `isProEtaleAtBaseLevelData` | `ProEtale.IsVasiuProEtaleCover` exists as a predicate; `ModularAmbientPair.proEtaleCoverOfSmoothQuasiCompact` consumes it | **genuine**: that `𝓜 → 𝓜/K(3)^p` is a Vasiu pro-étale cover | [Va3, 3.2.3 2)] |
| `isLimitOfLevels` | none | **genuine**: the projective-limit universal property of `𝓜` | [Va3, 3.2.3 2)] |
| `levelwiseExtension` | none | **genuine**: the classical input (Néron–Ogg–Šafarevič at full prime-to-`p` level). Refutable one level down: `not_hasExtensionProperty_modularIntegralLevelThreeModel` | [Va3, 3.2.3 3)] |
| `levelThree` | `standardModularAdjointPrimeToPAwayFromPLevel p hp (index 3)` | none — **internally constructed** | production index |
| `levelThree_le` | `le_refl` for the production choice `baseLevel = levelThree` | none — **small compatibility proof** | [Va3, 3.2.3 2)] |
| `levelThreeIso`, `levelThreeIso_over` | `modularIntegralLevelThreeModel` exists; `StandardModularPrimeToPGenericWiring` consumes the identification | **genuine, but small**: identification of the quotient `𝓜/K(3)^p` with the actual integral level-three model | [Va3, 3.2.3 2)] at the production index |
| `fineLevel` | `modularPrimeToPPrincipalLevel p hp (3·m)` | none — **internally constructed** | production index |
| `fineLevel_le` | monotonicity of principal levels in the level index (`modularPrimeToPPrincipalLevel_antitone`, this round) | none — **small compatibility proof** | [Va3, 3.2.3 2)] |
| `witness`, `witness_mem` | none (an element of `K(3)^p`) | **genuine, small**: an element of the level-three level not acting trivially at the finer level | anti-vacuity of [Va3, 3.2.3 1)] |
| `witness_moves` | none | **genuine**: nontriviality of the prime-to-`p` action on `𝓜/K(3m)^p` | anti-vacuity of [Va3, 3.2.3 1)] |

### Derived, therefore *not* fields (checked, Part C)

* the **extension property of the full object** is *not* a field: it is the
  theorem `ModularPrimeToPICM.model_extensionProperty`, obtained from
  `FullPrimeToPICM.model_extensionProperty`, i.e. from
  `ProEtaleEP.hasExtensionProperty_of_levelwise` applied to `isLimitOfLevels`
  and `levelwiseExtension`. There is therefore **no redundant EP field to
  remove** from the actual modular carrier; the levelwise clauses consumed by
  the descent theorem are exactly the ones already formalized;
* finite-level smoothness / finite type / quasi-compactness / surjectivity
  below the base level (`finiteLevelGeometry`) — Part D;
* the finite-étale transitions (`transition_etale`) — Part D;
* quasi-compactness of the **full** model (`quasiCompact_model`);
* `fineLevel < levelThree`, `witness_action_ne_one`,
  `transition_fineLevel_not_isIso`, `baseTower_isNonconstant` — Part E.

## Consequence for K-CERT

Eight of the structure's fields are closed by concrete modular data in this
round (the three topological clauses of [Va3, §2.1], the three production
levels, and the two inclusion clauses). The remaining twelve are the geometric
content of [Va3, 3.2.3 1), 2), 3)] for the pro-object itself; they are exposed
**individually** by `actualModularPrimeToPICM`, never as an opaque
`ModularPrimeToPICM` argument.

The audit also records a hard obstruction discovered while classifying the
`model` field: `levelThree_proj_not_isIso` proves that in *any*
`ModularPrimeToPICM` the projection `𝓜 → 𝓜/H^p(3)` is **not** an isomorphism —
so the carrier can never be produced by truncating the tower at a finite level,
and in particular not from `modularIntegralLevelThreeModel`. Together with the
ban on `trivialFullPrimeToPICM` this pins the residual gap to the construction
of the genuine pro-étale modular tower and its Néron–Ogg–Šafarevič extension
clause.
