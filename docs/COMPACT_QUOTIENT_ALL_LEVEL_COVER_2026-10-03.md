# Actual compact quotients with all-level extension property

Checked 2026-10-02 23:59:05 UTC against Lean 4.28.0 and the pinned Mathlib revision.

## Proved

`RequestProject/Conditional/Va3CompactQuotientAllLevelCover.lean` constructs the actual single-component and component-induced compact-quotient covers with the extension property on their all-level source. This is the placement required by Va3 sections 3.2.3(2)-(3) and 6.2.3.

- The retained finite etale stage-to-base maps imply finite transitions by finite-morphism cancellation over the separated finite target.
- The component-coproduct cover retains this actual presentation through base change and its existing explicit pullback isomorphism.
- The extension property comes from the descended component and its component-induced all-level coproduct. Neither construction uses the finite-quotient EP descent input `T`.
- The intermediate theorem `componentInducedCompactQuotientModel_isFiniteLevelOfICM` concludes the existing source-faithful predicate on the genuine compact quotient, conditional on an actual over-base generic-fibre isomorphism with the specified finite-level Shimura variety. It does not convert an old finite-level ICM conclusion.

## Exact remaining boundary

The generic-fibre isomorphism in that last theorem is still an explicit input. Constructing it for the actual finite generic quotient is the next proof. The existing `targetNormalizationComponentInducedIso` identifies `D.targetNormalizationModel` with the all-level coproduct, not with this smooth finite quotient. Reusing that carrier as a finite model would leave the level mismatch unresolved.

The surrounding legacy records and production spine are unchanged: `sourceComponent_smooth`, the full fixed-finite-level actions `P.baseGenericAction` and `J.action`, and the production field `T` remain. The new theorem bypasses `T` locally; it does not yet remove it from the final source interface. Actual continuous adelic maps, level-indexed quotients, and the generic comparison remain integration work. No S2, K-CERT, output O, M1, Target M, source-field count, or roadmap gate is closed. Counters remain 12/14 anti-vacuity clauses and 0/17 source inputs removed.

## Verification

The focused check passed with unchanged source and captured imports. All three printed axiom closures contain only `propext`, `Classical.choice`, and `Quot.sound`; there were no warnings or errors. See the [sanitized receipt](../verification/compact-quotient-all-level-20261003/receipt.json) and [axiom log](../verification/compact-quotient-all-level-20261003/Va3CompactQuotientAllLevelCover.log). No whole-project build or GitHub CI run is claimed. Unchecked local Noetherianity drafts are excluded from this tranche.
