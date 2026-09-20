# Round report: deleting `Va3WiringInputs` and exposing the precise residual clause

This round continues `VA3_PRIMETOP_PRODUCTION_ROUND_REPORT.md`, which had
already eliminated the caller inputs `hqc`, `baseAction`, `hbaseLevel`,
`hequiv` and `tower_nonconstant` over the source-faithful prime-to-`p` Hecke
carrier `StandardModularHeckePrimeToPModel.ModularPrimeToPICM`, while keeping
the exact generic objects of `StandardModularActualGenericBoundary` and
`StandardModularActualExactPresentation`.  Two items from that programme were
still open; both are closed here.

Everything below builds with no `sorry`, and every endpoint prints axioms
`[propext, Classical.choice, Quot.sound]`.

## 1. `Va3WiringInputs` is deleted

The auxiliary caller bundle had shrunk to a single field, `hqcBase`,
quasi-compactness of Va3 6.2.3's ambient integral model.  Quasi-compactness is
a property of that model, so it is now the field

```
ActualModularProductionInput.baseModel_quasiCompact :
  QuasiCompact baseModel.structureMorphism
```

of the production datum itself ([Va3, 3.2.3 2)]), and the structure
`Va3WiringInputs` — together with its namespace — has been removed from
`RequestProject/Vasiu/StandardModularActualProductionIndex.lean`.  The wired
fields `va3K`, `hqc`, `va3Q`, `va3R`, `va3P`, `va3R_proj_isIso`, `va3T`,
`va3F` are now plain members of `ActualModularProductionInput`, and the
downstream bundles `Va3CorrectedHeckeInputs` and `Va3FullHeckeInputs` are
indexed by the production datum directly.

No caller supplies the new field on the live path:

* finite-level route — `productionBaseModel_quasiCompact` (the compact-open
  quotient `𝓜/H^p_fine` is of finite type over `O_(v)` by [Va3, 3.2.3 2)]);
* full-object route — `ModularPrimeToPICM.quasiCompact_model` (the projective
  limit of the finite-type levels along affine transitions).

Both are recorded as `ofPrimeToP_baseModel_quasiCompact` and
`ofPrimeToPFull_baseModel_quasiCompact`, replacing the former
`va3WiringInputsDerived` / `va3WiringInputsFull`.

## 2. The retained ambient clause is reduced to its two residual ingredients

New module
`RequestProject/Vasiu/StandardModularVa3PrimeToPResidualClause.lean`.

`ofPrimeToP` retained one clause about the ambient model, the whole predicate
`ICMGeometry.IsIntegralCanonicalModel` for the finite level `𝓜/H^p_fine`.
Three of its four conditions are theorems of the carrier:

* `smooth` — `productionBaseModel_smooth` ([Va3, 3.2.3 2)]);
* `surjective` — `productionBaseModel_surjective`, **proved this round**: the
  projection `𝓜 ⟶ 𝓜/H^p_fine` composed with the structure morphism of the
  level is the structure morphism of `𝓜`, which is surjective by the carrier's
  clause `model_surjective`;
* quasi-compactness (needed by Va3 6.2.3, not by the predicate) —
  `productionBaseModel_quasiCompact`.

What remains is exactly two source items, and they are now the only ambient
arguments exposed:

* the generic identification `e`, `he` of [Va3, 3.2.3 1)];
* the extension property `hep` of [Va3, 3.2.3 3)] for that finite level.

`baseModel_isICM_of_genericIso_of_extensionProperty` reassembles the retained
clause from them, and `honestM1WitnessCorrectedResidual`,
`targetMConclusion_ofPrimeToPResidual` are the honest M1 witness and the public
Target-M endpoint over that boundary.

## 3. What the final boundary is, exactly

`honestM1WitnessCorrectedResidual` depends on:

1. `X : ModularPrimeToPICM p hp` — the source-faithful prime-to-`p` carrier
   (integral model, actual Hecke action, finite-level quotients and their
   universal properties, smooth level tower, limit clause, level-wise
   extension, level-three identification, nonconstancy witness);
2. `e`, `he` — [Va3, 3.2.3 1)] at the exact adjoint generic object;
3. `hep` — [Va3, 3.2.3 3)] for the production's finite level;
4. `coverPresentation`, `toBase_etale`, `toBase_surjective`,
   `coverModel_isICM`, `coverModel_connected` — [Va3, 6.1.2] for the Hodge
   cover `𝓜₁ ⟶ 𝓜/H^p_fine`.

An **argument-free** production input, and hence a witness depending only on
`p`, primality and `5 ≤ p`, remains out of reach and is not claimed: the
carrier `ModularPrimeToPICM` is itself source content and is nowhere
constructed in the repository, and items 2–4 are source clauses of
[Va3, 3.2.3] and [Va3, 6.1.2], not consequences of the carrier.  The price of
the finite-level choice is unchanged and still recorded in
`StandardModularVa3PrimeToPLevelAudit`: at the level-three level `hep` is
refutable, so it is a statement about a strictly finer prime-to-`p` level; on
the full object `hep` is a theorem
(`ModularPrimeToPICM.model_extensionProperty`) and Mathlib smoothness becomes
the unavailable item instead
(`not_baseModel_isICM_full_of_action_nondiscrete`).

## 4. Hostile audit

| item | finding |
| --- | --- |
| `Va3WiringInputs` | no declaration; the name survives only in prose explaining its removal |
| `Va3CorrectedHeckeCore` | no declaration; prose only |
| caller `tower_nonconstant` | absent from `honestM1WitnessCorrected`, `honestM1WitnessCorrectedFull`, `honestM1WitnessCorrectedResidual`; it survives only in the generic/regression entry points `honestM1WitnessFull`, `honestM1WitnessCorrectedFinal`, `honestM1WitnessCorrectedDerived` and in the generic `M1Production` interface |
| arbitrary `ActualModularProductionInput` | not an argument of any live endpoint; the datum is built by `ofPrimeToP` / `ofPrimeToPFull` from the carrier |
| arbitrary generic iso | none introduced; the only generic identification on the live path is the source clause [Va3, 3.2.3 1)], exposed explicitly as `e`, `he` |
| `Classical.choose`-dependent production identification | `Classical.choose` occurs only to extract the generic-fibre witness from the existential shape of the boundary predicate `IsIntegralCanonicalModel` (in `StandardModularActualProductionProjection`, `StandardModularVa3DescendedCoverIdentification`) and, as `Classical.choice`, to pick a pro-étale-cover structure from a *proved* `Nonempty`; no identification is assumed into existence |
| old level-blind Hecke boundary | `ModularPrimeToPICM.heckeBoundary` is used only by the recorded regressions `StandardModularHeckeVa3Component` / `StandardModularHeckeProduction`; the live path uses `actualModularBoundary (exactModularGenericPackage p hp five_le_p)` |
| principal-level trivial quotient regressions | `va3R_proj_isIso` and `not_hasNontrivialTransfer` remain confined to the rejected toric-only specialization; the corrected path uses `va3RCorrected_proj_not_isIso` and proves `hasNontrivialTransfer_va3SourceDataProducerCorrectedFinal` |

`#print axioms` for `ofPrimeToP`, `honestM1WitnessCorrected`,
`honestM1WitnessCorrectedResidual`, `targetMConclusion_ofPrimeToP` and
`targetMConclusion_ofPrimeToPResidual` reports
`[propext, Classical.choice, Quot.sound]` only.  No new axioms, no `sorry`, and
no conclusion-shaped source assumption was introduced.
