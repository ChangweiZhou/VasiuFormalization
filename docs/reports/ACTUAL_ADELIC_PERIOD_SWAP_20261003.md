# Actual adelic swap and principal-level descent

An actual integral finite-adelic lift of S = [[0,1],[1,0]] now satisfies
`adelicPeriodClassifyingMap J (g * adelicSwapLift.val) =
(adelicPeriodClassifyingMap J g).comp sigmaAlg`.
The lift is constructed from the integer matrix through the integral-product
inclusion; its residue is proved to be the existing residualSwapMatrix.
The proof uses the established factorization-independent adelic classifier and
the checked residual period-swap law. No desired equivariance equation is an
assumption.

The residue-kernel theorem proves that this actual integral point normalizes
principal level three. Right translation therefore descends to the actual
principal-level double quotient. `principalThreePeriodSwap_mk` proves the
projection square and `principalThreePeriodClassifyingMap_swap` proves the
classifier square. These are concrete point-valued maps on the actual level
quotient, not a full finite-adelic-group action at a fixed level.

The consumer passed at 2026-10-03 09:17:05 UTC with no warnings. Its three printed
axiom closures are exactly propext, Classical.choice, and Quot.sound. The exact
20 existing prerequisites passed under focused checks. One existing consumer,
FineLevelThreeUniversalProperty, needed a direct import of the already checked
CanonicalShimuraModelComplexPoints module for its RationalScheme abbreviation.
Every declaration and proof body was retained unchanged; the approved source
closure did not expand. It then passed, as did PeriodClassifierEquivariance.
Together with the preceding round's Torsion/FieldClassification checks, all
four extraction consumers now have successful focused validations. The failed
attempt logs remain separate from the accepted evidence. No full build or
GitHub CI run was run.

The existing legacy D = [[1,1],[0,-1]] level has not been relabeled as S. Its
actual change-of-marking transport remains to be proved. This result also does
not supply a canonical scheme isomorphism from complex-point compatibility,
or replace the production boundary that erases its level and uses the old
unquotiented carrier. A genuine level-indexed enlarged-level carrier, generic
identification, production reflex-prime comparison and final O remain open.
Live sourceComponent_smooth, legacy fixed-level P/J actions, finite-quotient
extension-property interface T, and earlier broad-module verification limits
remain explicit. No source-input count, S2, K-CERT, M1 or Target M gate closes.
