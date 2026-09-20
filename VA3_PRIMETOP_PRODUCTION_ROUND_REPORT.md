# Round report: eliminating the remaining caller inputs of the corrected Va3 6.2.3 wiring

This round continues the work recorded in `ARISTOTLE_SUMMARY.md`, picking up
after `hproj` had become the theorem `va3WiringInputs_hproj`.  The target was
the remaining caller data — `hqc`, `baseAction`, `hbaseLevel`, `hequiv`,
`tower_nonconstant`, and the omnibus `ActualModularProductionInput` — using the
source-faithful prime-to-`p` Hecke carrier
`StandardModularHeckePrimeToPModel.ModularPrimeToPICM` as the source of
integral-model / action / tower structure, while keeping the *exact* generic
objects of `StandardModularActualGenericBoundary` and
`StandardModularActualExactPresentation`.

Everything below builds with no `sorry`, and every new endpoint prints axioms
`[propext, Classical.choice, Quot.sound]`.

## Part A — the bridge (constructed, not assumed)

`RequestProject/Vasiu/StandardModularVa3PrimeToPProduction.lean`

* `productionBaseModel X` — the base integral model of the production **is**
  the actual compact-open quotient `𝓜/H^p_fine` of the strong carrier.
* `coarserLevelTower X` — the production's tower **is** the actual tower of
  coarser compact-open levels `H^p_fine ⊆ H^p ⊆ H₀` of [Va3, 3.2.3 2)], with
  the carrier's own transition morphisms.
* The identification is definitional, so the four bridge clauses are proved,
  not assumed:
  * `ofPrimeToP_baseModel_carrier` (integral carriers agree),
  * `ofPrimeToP_genericFibre` (generic identifications agree),
  * `ofPrimeToP_baseModel_structureMorphism` (structure morphisms agree),
  * `ofPrimeToP_action_invariant` and `ofPrimeToP_baseTower_projection`
    (compatibility with the carrier's actual Hecke action and with its
    transition maps).

## Part B — `baseAction` eliminated

`RequestProject/Vasiu/StandardModularVa3CorrectedHeckeEquivariance.lean`

The corrected field `P` of Va3 6.2.3 is now produced by `va3PCorrectedDerived`
with **no** caller-supplied `FiniteLevel.HeckeAction`.  The regression path
(`Va3FullHeckeInputs`) still carries a `baseAction` field, and is kept only as
a recorded regression.

## Part C — `hqc` eliminated

`productionBaseModel_quasiCompact` is the former `Va3WiringInputs.hqcBase`: the
finite level `𝓜/H^p_fine` is of finite type — in particular quasi-compact —
over `O_(v)` by the carrier's smooth-level-tower clause.  On the corrected path
the whole wiring bundle is constructed (`va3WiringInputsDerived`); it is no
longer supplied by any caller.

## Parts D and E — `hbaseLevel` and `hequiv` eliminated

`hbaseLevelCorrectedDerived` and `hequivCorrectedDerived` are theorems, proved
from the finite-level quotient universal property and the exact generic
comparison (with the new invariance results in
`RequestProject/Vasiu/StandardModularBoundaryDeckInvariance.lean`).
`Va3CorrectedHeckeCore` has been deleted.

## Part F — `tower_nonconstant` eliminated

`coarserLevelTower_isNonconstant` transports the strong carrier's own
anti-vacuity witness (the transition `𝓜/H^p_fine ⟶ 𝓜/H^p(3)` is not an
isomorphism).  No second nonconstancy theorem was proved.  The honest witness
`honestM1WitnessCorrected` no longer takes a nonconstancy argument.

## Part G — what remains of `ActualModularProductionInput`

Two of the eight fields (`baseModel`, `baseTower`) are now produced from the
strong carrier.  The remaining six are the genuine source clauses which the
carrier does not contain:

* `baseModel_isICM` — [Va3, 3.2.3]'s integral-canonical-model clause for the
  finite level, at the exact adjoint generic object;
* `coverPresentation`, `toBase_etale`, `toBase_surjective`, `coverModel_isICM`,
  `coverModel_connected` — [Va3, 6.1.2] for the Hodge cover `𝓜₁ ⟶ 𝓜/H^p_fine`.

An argument-free production input is therefore **not** honestly reachable in
the present development, and neither is a witness depending only on `p`,
primality and `5 ≤ p`: `ModularPrimeToPICM` is itself a source carrier (it is
nowhere constructed in the repository), and the clauses above are source
content, not consequences of it.  What the round achieves is a genuine
reduction of the boundary: from `(M, W, corrected-Hecke bundle,
tower_nonconstant, arbitrary production package)` to `(X : ModularPrimeToPICM)`
plus the six [Va3, 3.2.3] / [Va3, 6.1.2] clauses.

## The level of the retained ICM clause (new this round)

`RequestProject/Vasiu/StandardModularVa3PrimeToPLevelAudit.lean`

Choosing a *finite* level as the production's base model is what makes
quasi-compactness a theorem, but it is not free, and the price is now recorded
formally:

* `not_isIntegralCanonicalModel_levelThreeQuotient` — the carrier's level-three
  quotient `𝓜/H^p(3)` is **not** an integral canonical model, for any test
  class and any generic identification (the carrier identifies it with the
  fixed integral fine level-three model over `Spec O_(v)`, and
  `StandardModularLevelThreeNoExtensionProperty` refutes the extension property
  for that model);
* `not_isIntegralCanonicalModel_productionBaseModel_of_fineLevel_eq_levelThree`
  — consequently, if the carrier's production level were the level-three level,
  the retained argument `baseModel_isICM` would be unsatisfiable.

So `baseModel_isICM` is a statement about a *strictly finer* prime-to-`p`
level, and by [Va3, 3.2.3 3), 6)] no repair internal to a single finite level
is available: the extension property belongs to the pro-étale limit.  This is
also why the clause is not derived from the carrier, whose own extension clause
`levelwiseExtension` is deliberately restricted to `K`-morphisms coming from
the full object `𝓜`.

## Endpoint and hostile audit

* `honestM1WitnessCorrected` — the honest M1 witness at the corrected compact
  open subgroup, with no wiring input, no corrected-Hecke bundle and no tower
  nonconstancy input.
* `targetMConclusion_ofPrimeToP` — the public M1 theorem
  `VasiuICM.actualTargetMSpine` invoked at that witness.

Audit findings: `Va3CorrectedHeckeCore` no longer exists; `Va3WiringInputs`
retains a single field and is constructed on the corrected path; caller
`tower_nonconstant` survives only in the legacy/regression entry points; the
new modules use no arbitrary generic isomorphism, no `Classical.choose`-based
production identification, and no index-blind (level-blind) Hecke boundary
(`ModularPrimeToPICM.heckeBoundary` remains only as a recorded regression).
No `sorry`, no new axioms.
