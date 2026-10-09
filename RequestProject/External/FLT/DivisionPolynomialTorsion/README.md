# Division-polynomial torsion port

This is a narrow port of actual proofs from
`anthropics/fermats-last-theorem`, pinned to commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, for Lean/Mathlib 4.28.
All fourteen mathematical source modules compile with Lean 4.28, including the
actual n-torsion cardinality, odd-n torsion criterion, n=3 corollaries, and
arbitrary-ring separability result. The final four-module batch passed on
2026-10-09. Successful log tags are recorded in the root provenance manifest.
The prepared separate audit files were not run and are not part of this checked
tranche.

The original Apache-2.0 license and the donor's complete NOTICE and ATTRIBUTION.md
are retained beside the port. Each adapted Lean file records the source path,
source line range, commit, modification date, and changes. Original pinned source
copies remain under `reuse/anthropic-6e837e7`; the root-level
`DivisionPolynomialTorsionPortSources.json` records source and port hashes.

The port uses Mathlib's existing 4.28 elliptic-sequence predicates through
definitionally equal aliases. It does not import the donor's unrelated
representation-theory compatibility or P2M build utilities. Its EDS helper
extensions preserve the donor's mathematical namespaces. Torsion-cardinality
helpers and public conclusions use `VasiuFLT.DivisionPolynomialTorsion`.

Build in dependency order:

1. Compat, EDSRelations, EDSComplements, EDSCore
2. UniversalCurve, DivisionPolynomials, SmulFormula, EDSEngine
3. TorsionCriterion
4. TorsionFormula, TorsionFibers, TorsionCardinality
5. ThreeTorsion; optionally SeparablePrePsi

Each module uses only the preceding local proof modules and named Mathlib
imports. The split bounds compiler work without changing mathematical statements.

The checked public results are the cardinality of the actual Mathlib affine
point n-torsion over an algebraically closed field, when n is nonzero in that
field, and the odd-n division-polynomial criterion. The n=3 corollaries give
cardinality 9 and detection by preΨ' 3. For odd n, the port also proves that
preΨ' n is separable over an arbitrary commutative ring when n times the
Weierstrass discriminant is a unit.

These are field-point results. They neither assume nor prove an identification
between an arbitrary-base kernel scheme and a supplied split algebra. Such an
identification, finite-flat rank, and the geometric bridge to the project's
global Weierstrass group scheme remain separate proof obligations.
