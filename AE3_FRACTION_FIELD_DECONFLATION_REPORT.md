# AE.3 fraction-field deconflation report

Date: 2026-08-14

Scope: Target-O architecture inversion, Prompt 4

## Outcome

The corrected-AE.3 §4.3.6 source package and the general §4.3.7(3)
fraction-field closure library are now separated in Lean.

`VasiuAE3ActualSourceData` no longer contains:

- `domainR : IsDomain R`;
- `K`, `Field K`, `Algebra R K`, or `IsFractionRing R K`;
- `genericIdeal` or `genericIdealRadicality`;
- `closureInput`, `schematicClosureIdeal`, or its contraction theorems.

It instead carries `reducedR : IsReduced R`, matching the source's reduced,
possibly reducible strict-henselian descent base.  This removes the mechanism
that previously re-derived `IsDomain R` and collapsed the component geometry.

## Preserved §4.3.7(3) mathematics

No fraction-field theorem was deleted or weakened.
`RequestProject/Conditional/IntegralFractionFieldClosure.lean` provides the
scope-accurate namespace
`VasiuICM.IntegralFractionFieldClosure` over
`GenericFibreSubgroupData`:

- `schematicClosureIdeal`;
- `map_schematicClosureIdeal`;
- counit and antipode stability;
- `GenericIdealRadicalityHypothesis` and its reduced-quotient consequence.

The implementation remains the proved extension–contraction and saturation
library in `GenericFibreLocalization.lean` and
`FlatSchematicClosureTarget.lean`.  Their module documentation now states
explicitly that the integral base and its fraction field model Vasiu
§4.3.7(3), not the π-localized generic objects of §4.3.6(3).

## Compatibility and endpoint status

The protected signatures
`vasiu_corrected_AE3_reductive_closure` and
`moonen_claim_5_9_2_from_actual_corrected_source` are unchanged and still
compile.  Their `VasiuAE3ActualSourceData` argument is now deconflated, but the
separate `VasiuAE3ActualStandardDescentTheorems.embeddingClosure` argument
still supplies `AmalgamatedEmbeddingClosureData`, including its genuine
integral-domain §4.3.7(3) auxiliary.

Accordingly those endpoints are now documented and ledgered as **legacy mixed
AE.3 / §4.3.7 interfaces**, not as the final source-faithful reduced-base
endpoint.  Prompt 8 remains responsible for splitting the auxiliary closure
package from the public §4.3.6 conclusion.  This staged status is intentional:
Prompt 4 removes the source-package conflation without prematurely performing
Prompt 8's global endpoint redesign.

## Regression protection

`RequestProject/Audit/GateTests.lean` fails if:

- the public source package reacquires `IsDomain R`, a fraction field, a
  generic Hopf ideal, contraction, or field-level radicality;
- `reducedR : IsReduced R` disappears;
- any retired source-package closure declaration returns;
- the namespaced §4.3.7 contraction or radicality declarations disappear.

The trivial corrected-AE.3 model was updated to inhabit the reduced source
package; its separate §4.3.7 closure auxiliary remains unchanged.
