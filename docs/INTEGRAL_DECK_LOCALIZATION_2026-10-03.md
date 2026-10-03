# Actual localization of the integral deck-invariant algebra

The concrete integral deck quotient now has a checked generic-algebra comparison. For a localization R → K, the actual coordinate map restricts to a ring homomorphism between the actual fixed subalgebras. When 2 is a unit in R, the fixed algebra over K is the localization of the fixed algebra over R. Consequently the actual tensor product of the integral fixed algebra with K is isomorphic to the fixed algebra over K.

The arithmetic specialization uses R = ℤ_(p), K = ℚ and p ≥ 5. The proof derives invertibility of 2 from primality and p ≥ 5 and uses the existing fraction-field instance. No generic-identification isomorphism is supplied as an input.

## The actual declarations

- adjointCoordMap restricts the existing coordMap using its proved compatibility with the integral deck involution.
- isLocalization_adjointSubalgebra applies the checked averaging argument to the actual rings and maps.
- adjointTensorEquiv constructs the resulting algebra equivalence, with adjointTensorEquiv_includeLeft identifying its integral leg.
- isUnit_two_intLocalizedAt proves the arithmetic averaging denominator is a unit.
- modularAdjointTensorEquiv specializes the construction to ℤ_(p) → ℚ.

The motivating finite-quotient construction is Va3 §3.4.5. The explicit polynomial coordinate model and its order-two deck formulas are repository constructions; Va3 §3.2.7(2), which concerns changing hyperspecial subgroups, is not a source for those formulas.

## Exact dependency split and its verification boundary

StandardModularFineLevelThreeScheme replaces an unused heavy import and spells RationalScheme by its exact established Over(Spec ℚ) type. Its ring definitions and proof bodies remain unchanged.

The four existing integral adjoint algebra declarations were copied byte-for-byte into StandardModularIntegralAdjointAlgebra under their existing names. StandardModularIntegralAdjointQuotient changes only its import and removes exactly that duplicated block. The exact transformation, old/new hashes and complete copied block appear in verification/integral-deck-localization-20261003/exact-extraction.json.

Six focused modules passed with current source/import/artifact matches: FineLevelThreeScheme, IntegralLevelThreeAlgebra, DeckInvolution, IntegralDeckInvolution, IntegralAdjointAlgebra, and IntegralAdjointLocalization (all under StandardModular). The new localization module prints three axiom closures containing only propext, Classical.choice and Quot.sound. The rational DeckInvolution prerequisite retains one existing unused-simp warning; the other five logs have no warnings.

The mechanically edited broad IntegralAdjointQuotient module was not recompiled: its unchanged production import cone still had 209 missing local project prerequisites. Its remaining bytes were checked against the pre-extraction source. This is scoped verification, not a whole-repository build or GitHub CI result.

## Remaining mathematical work

The scheme-level cartesian generic-base-change comparison and quotient projection square subsequently passed, including the compatible canonical FractionRing base comparison. Their separate source, focused receipt and report are included with this combined tranche; see docs/INTEGRAL_DECK_GENERIC_FIBRE_2026-10-03.md. The adelic level/carrier identification remains separate from this concrete fixed-ring calculation.

The live sourceComponent_smooth premise, fixed-finite-level action fields P/J, the legacy finite-quotient EP interface T, and the final output integration remain unresolved. No S2, K-CERT, output O, M1, Target M or source-field-count closure is claimed.
