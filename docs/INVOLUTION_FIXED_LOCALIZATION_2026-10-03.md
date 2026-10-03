# Involution invariants commute with actual localization

Checked 2026-10-03 00:34:15 UTC.

`RequestProject/Foundations/InvolutionFixedLocalization.lean` proves `isLocalization_fixed`: if an algebra and its localization at base-ring denominators carry compatible algebra endomorphisms, the source endomorphism is an involution, and 2 is a unit in the base ring, then localizing the actual fixed subalgebra gives the actual fixed subalgebra of the localization.

The proof represents an invariant fraction and averages its numerator. Fixed ambient units have fixed inverses, and equality of fractions is checked using the original localization universal property. It does not assume a domain or injectivity of the localization map.

This is the algebraic prerequisite for the integral order-two modular deck quotient at primes at least 5. An isomorphism obtained by evaluating the quotient construction over the rational numbers is not by itself a generic-base-change theorem. The concrete integral-ring substitution, resulting generic-fibre scheme isomorphism, and quotient projection square are the next steps; this module does not claim those identifications or close final output O, K-CERT, M1, or Target M.

The focused check has unchanged source/import hashes, no warnings/errors, and one printed closure using only `propext`, `Classical.choice`, and `Quot.sound`. See the [sanitized receipt](../verification/involution-localization-20261003/receipt.json) and [axiom log](../verification/involution-localization-20261003/InvolutionFixedLocalization.log). No full-project build or GitHub CI run is claimed. Other pending local edits are excluded.
