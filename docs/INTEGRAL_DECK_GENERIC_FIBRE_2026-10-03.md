# Actual generic fibre of the integral deck-invariant quotient

The actual localization of the concrete cover and fixed-ring quotient now gives cartesian squares of schemes. The resulting isomorphisms identify the base change of the integral quotient projection with the quotient projection on the generic coordinate rings.

## Checked mathematical statements

- cover_isPullback and quotient_isPullback prove cartesian Spec squares for the existing coordinate map and its restriction to the fixed algebra.
- quotientGenericFibreIso constructs the actual base-change isomorphism; its compatibility with the generic structure map is proved.
- genericFibre_projection_square proves that the cover and quotient isomorphisms carry the base-changed integral projection to the actual generic quotient projection.
- modularQuotientGenericFibreIso specializes the quotient comparison to ℤ_(p) → ℚ for p ≥ 5.
- modularQuotient_canonical_isPullback and modularQuotientCanonicalGenericFibreIso prove the comparison over the canonical FractionRing(ℤ_(p)) base. rationalQuotientCanonicalStructure uses the compatible fraction-field algebra equivalence; the over-base equation is proved.

The construction uses the checked localization of the actual invariant rings. No desired generic isomorphism or finite-quotient extension property is a premise. The general localization theorem requires 2 to be a unit; the arithmetic theorem derives this from primality and p ≥ 5.

## Verification and scope

StandardModularIntegralAdjointGenericFibre passed its focused Lean check at 2026-10-03 03:28:37 UTC, with exact current source, recursive project imports, and output artifact hashes. All five printed axiom closures contain only propext, Classical.choice and Quot.sound. There are no warnings. The sanitized receipt and exact log are in verification/integral-deck-generic-fibre-20261003/.

The motivating finite-quotient setting is Va3 §3.4.5; the explicit deck formulas are the repository's concrete model. The result concerns the actual fixed coordinate algebras and maps. Identification with the required adelic subgroup/image level, compatibility with the production reflex-prime presentation, and the correctly carried final finite-level output still require integration proofs. The broad outer adjoint module's exact extraction remains mechanically checked but not recompiled, as documented in the algebra report.

No whole-project build or GitHub CI is claimed. The sourceComponent_smooth, fixed-finite P/J actions, legacy T, source-field count, S2, K-CERT, final O, M1 and Target M boundaries remain open.
