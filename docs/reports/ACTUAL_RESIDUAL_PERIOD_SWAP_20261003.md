# Actual residual period-swap comparison

The actual residual period classifier now obeys
`residualPeriodClassifyingMap J (g * residualSwapMatrix) =
(residualPeriodClassifyingMap J g).comp sigmaAlg`.
The matrix is S = [[0,1],[1,0]], acting on the two columns of the actual marking.
The proof uses the existing normalization specification, the proved change of
marked coordinates, and normalization uniqueness. The desired equality is not
an input assumption.

The actual universal variable change (-1,C,1,B+C) realizes sigma(B,C)=(B+C,-C)
and exchanges the two marked sections. A separate checked leaf derives algebra
finite presentation from the established rank-two deck basis, proving that the
actual arithmetic fixed-quotient projection is finite, etale, and surjective
for p >= 5 without a caller-supplied finite-presentation hypothesis.
These are formulas for the repository's concrete modular model; no claim is
made that Vasiu's paper states this explicit matrix or coordinate formula.

Ten original declaration blocks were moved unchanged into the narrow
FieldClassifierUniqueness leaf. Their full declaration/proof text is present
verbatim in that leaf; the four consumers only lose those blocks and gain its
import. The extraction comparison uses exact original blobs from published
182a807. FineLevelThreeTorsion and FineLevelThreeFieldClassification have passed
focused checks after the move. FineLevelThreeUniversalProperty and
PeriodClassifierEquivariance are mechanical edits that remain uncompiled.

All 53 existing prerequisites for this specific period consumer have matched
passing source/import/artifact receipts. The compact ledger records their
source, input, artifact, receipt and log hashes; full receipts remain preserved
locally. The final consumer passed at 2026-10-03 08:51:44 UTC. Across the five new
leaves, twelve printed axiom closures use only propext, Classical.choice, and
Quot.sound. MarkedSwap has one style warning; PeriodSwap has four unused or
unreachable tactic warnings. No full project build or GitHub CI run was run.

This is residual, point-valued compatibility. The actual adelic right-translation
law, transport from the legacy D = [[1,1],[0,-1]] marking to S, and the assignment
to the correct enlarged level remain open. The production generic boundary
still erases its level parameter and retains the unquotiented principal-level
carrier. General-base moduli representability, comparison with the production
reflex-prime base, live sourceComponent_smooth, old fixed-level P/J actions, and
the false legacy finite-quotient extension-property interface T remain open.
Legacy IsReductive is still the repository's weighted-root-generation API;
these prerequisite checks do not promote it to genuine reductivity. The earlier
broad IntegralAdjoint/DeckQuotient extraction checks remain separately scoped.
No source-input count, S2, K-CERT, final O, M1, or Target M gate is closed.
