# Residual deck action and the actual generic comparison

The concrete localization and generic-fibre comparison now respect the actual residual order-two action. The fixed-ring projection is invariant under that action.

The checked results are:
- coordMap_deck_smul: the actual coordinate localization map intertwines the residual Z/2 actions.
- quotientProjection_residual_invariant: the actual fixed-ring projection coequalizes that action.
- residualSpecAction_localization: the corresponding square of scheme automorphisms and localization maps commutes.
- coverGenericFibreIso_residual_equivariant: the already constructed generic-fibre isomorphism identifies the base-changed integral action with the generic action.

These are actions of the finite residual group. They do not assert a Hecke action of the entire adelic group on one fixed finite level. Hecke elements outside the appropriate normalizer still require changing levels.

## Extraction and verification

The existing order-two action declarations were copied unchanged, under their existing names, from StandardModularIntegralDeckQuotient to StandardModularIntegralDeckAction. At that intermediate stage, the original broad module adds one import and removes exactly that block. This combined tranche subsequently extracts the finite torsor proofs as documented in the quotient report. The new leaf supplies the canonical affine-ring self-action locally to avoid recursive instance search. Exact hashes and the copied block are recorded in verification/residual-deck-action-20261003/exact-extraction.json.

Both narrow leaves passed focused Lean checks with matching current source, recursive imports and output artifact hashes. The five printed axiom closures contain only propext, Classical.choice and Quot.sound; there are no warnings. The mechanically edited broad IntegralDeckQuotient module was not recompiled. No whole-project build or GitHub CI is claimed.

## Remaining source-level bridge

The rank-two/free-deck torsor theorem and fpqc quotient descent for this same projection now pass in the accompanying quotient tranche; see docs/RESIDUAL_DECK_QUOTIENT_2026-10-03.md. The actual H₀⁺/K(3) identification, the enlarged-level generic object and its production-base comparison remain separate. The existing production target is at the original principal level, while actualModularBoundary currently erases the level argument. The new quotient cannot be inserted into that old unquotiented carrier by relabeling it.

The sourceComponent_smooth premise, fixed-finite P/J actions, legacy T, source-field count, S2, K-CERT, final O, M1 and Target M boundaries remain open.
